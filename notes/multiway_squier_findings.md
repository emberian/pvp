# Oriented Multiway Rewriting, Confluence vs. Squier Homology, & Ruliological Interference

## Executive Answer to the Central Conjecture

**Does global confluence (causal invariance on states / Newman's Lemma) collapse quantum multiway interference back into classical deterministic normal-form evaluation?**

**No**, on every tested finite slice.

Global confluence controls the 1-dimensional homology $H_1(D(w); \mathbb{F}_2) = 0$ of the multiway derivation 2-complex $D(w)$. It does not control which diamond sign assignments can be realized by edge phases, and it has nothing to do with the operator-entanglement growth of unitary rewrite circuits. Concretely:

1. **What confluence *does* collapse (0-curvature / $H^1 = 0$ regime)**: When every elementary 2-cell diamond carries trivial curvature $\varepsilon(d) = +1$, confluence gives $H^1(D(w); \mathbb{F}_2) = 0$, forcing every curvature-free edge phase $\phi : E \to \{\pm 1\}$ to be a pure vertex coboundary $\phi = \delta^0 \psi$. In Model A, all reduction paths interfere constructively ($I_\varepsilon(w) = +|P(w)|$); in Model B1, the exact `DyadicMat` coined multiway quantum walk satisfies exact unitary gauge equivalence $U_\phi = D_\psi U_{+1} D_\psi$.
2. **Realizable 2-cell curvature inside globally confluent systems ($\varepsilon = \delta^1 \phi \not\equiv +1$)**: In globally confluent, 2-coherent systems (`Sort2`, `Sort3`, `Sort4`, `R_par`, `Idemp`, `Z2_KB`), non-trivial sign assignments that *are* edge gauges act like discrete Aharonov–Bohm fluxes through confluence diamonds. They produce complete destructive interference in Model A (e.g., `0/42` on `Sort2(bbbaaa)`, `0/16` on `Sort4(dcba)`, `0/(n-1)!` on `Idemp(a^n)` for all $n \ge 3$, and on all $2^n$ words of length $n \ge 3$ in `Z2_KB`), exponential Hankel rank for the chosen alternating-position signs ($2^{n/2}$ on `Sort2`, $2^{n/2 - 1}$ on `R_par`) despite $O(1)$ or $O(n)$ normal-form classes, and exact `DyadicMat` quantum-walk interference shifts (including breaking dark-state caging on `Idemp(aaaa)`). The signs are chosen by the user; they are not determined by the rewrite system.
3. **Sign assignments with no edge gauge ($\varepsilon \notin \operatorname{im} \delta^1$ on the 2-complex)**: In small globally confluent systems whose normal forms are computable in $O(|w|)$ time (`Idemp {aa->a}`, `CommIdemp {aa->a, bb->b, ba->ab}`, `Z2_KB`, `LP_R0_KB`), critical triples produce $\mathbb{F}_2$ 2-cycles $S \in \ker \partial_2$ of $D(w)$ with $\prod_{d \in S} \varepsilon(d) = -1$, so no edge gauge realizes $\varepsilon$. $D(w)$ has no 3-cells: in Squier's full complex for $\{aa \to a\}$, the critical triple at $aaaa$ contributes a 3-cell whose boundary $\partial_3$ is exactly the idempotent 4-sphere, so these cycles are boundaries there and do not give nonzero classes of Squier's $H^2$ unless $\partial_3$ is added. Results:
   - **No-Go (with an integral lift)**: If such a 2-cycle $S$ lifts to an integral (orientable) cycle, no finite-dimensional unitary edge connection $\rho : E \to U(d)$ can realize scalar diamond curvature $\rho(p) = \varepsilon(d)\rho(q)$. Over $\mathbb{F}_2$ alone this fails: $U(1)$ phases such as $\pm i$ can realize the cochain. The tested examples have matching $\mathbb{Q}$ and $\mathbb{F}_2$ ranks.
   - **Spectral frustration**: On the path-flip graph $\mathcal{P}(w)$, the signed Laplacian $L_\varepsilon(\mathcal{P}(w))$ has $\lambda_{\min}(L_\varepsilon) = 0$ whenever $\varepsilon$ is an edge gauge (proved). The converse, a positive gap $\lambda_{\min}(L_\varepsilon) > 0$ when no gauge exists, is observed on every tested slice but not proved. Whether a gauge exists is decided by Gaussian elimination over $\mathbb{F}_2$; Z3 minimized UNSAT cores supply witness 2-cycles. On `CommIdemp(bbbbaa)` and `LP_R0_KB(bbbbb)`, *all three* non-trivial uniform orientations $(\varepsilon_{\mathrm{crit}}, \varepsilon_{\mathrm{peif}}) \neq (+1,+1)$ admit no edge gauge.
4. **Local Unitary Rewrite Circuits & Knuth-Bendix Completion (Model B2)**: The entanglement growth here comes from the local gate, not from confluence.
   - On the confluent rules `Sort2 {ba->ab}` and `R_par {bb->aa, ba->ab}` over $(\mathbb{C}^2)^{\otimes n}$, switching the local gate from $\det = +1$ (planar matchgate $R_{\pi/4}$) to $\det = -1$ (Hadamard $H$) takes the midpoint operator Schmidt rank of the branchial echo $E_n = (U^T)^n Z_0 U^n$ from $4$ to the maximal $4^{n/2}$ (`16, 64, 256` for $n=4,6,8$). Any generic non-matchgate local gate produces the same jump.
   - The same $\det = +1$ matchgate on the confluent 2D rules `R_par2D` ($2 \times m$, exhaustively verified confluent on all $2^{2m}$ states) breaks 1D Jordan–Wigner locality and takes `Echo(Z0)` Schmidt rank from $4$ to `240/256` ($S = 7.243$ bits at $2 \times 4$).
   - **Knuth-Bendix completion ($R_0 \to R_{\mathrm{KB}}$)** kills $H_1$ ($\beta_1 \to 0$) and increases $\beta_2$ of the 2-complex. On `LP_R0 -> LP_R0_KB` it collapses classical evaluation to the constant function $w \mapsto a^n$ (Myhill–Nerode rank `1`) while the signed Hankel rank rises (linear `5`/`9` $\to$ `15` $= 2^{n/2}-1$) and the boundary-echo operator Schmidt rank rises (`4` $\to$ `64` $= 4^{n/2}$ at $n=6$). The echo-rank rise is due to the added 3-site gate being a generic non-matchgate, not to confluence.

---

## 1. Exact Mathematical Formalism

### 1.1 Squier Multiway 2-Complex $D(R)$

Given a finite terminating string rewriting system $R = (\Sigma, \mathcal{R})$ and a set of initial words $W_0 \subset \Sigma^*$, the multiway derivation 2-complex $D(W_0)$ has cellular $\mathbb{F}_2$-chain complex
$$C_2(D) \xrightarrow{\;\partial_2\;} C_1(D) \xrightarrow{\;\partial_1\;} C_0(D)$$
where:
- **$C_0$ (0-cells)**: all words $u \in \Sigma^*$ reachable from $W_0$.
- **$C_1$ (1-cells)**: all distinct elementary rewrite steps $e = (u, i, r, v)$ applying rule $r = (\ell_r \to \rho_r)$ at substring position $i$ of $u$. Parallel edges at distinct positions (e.g., $(aaa, 0, r, aa)$ vs. $(aaa, 1, r, aa)$ in $aa \to a$) are strictly preserved as distinct 1-cells.
- **$C_2$ (2-cells)**: elementary confluence diamonds $d : p_1 \Leftrightarrow p_2$ filling every local branching:
  1. **Peiffer squares (`peiffer`, type $(r_1, r_2)$)**: pairs of non-overlapping redexes at positions $i_1 + |\ell_{r_1}| \le i_2$, closing into a 4-edge commutation square.
  2. **Critical-pair diamonds (`critical`, type $(c)$)**: whiskered occurrences $x \cdot d_c \cdot y$ of canonical shortest-join closures for every joinable minimal overlapping critical pair $c$.
- **Boundary maps over $\mathbb{F}_2$**: $\partial_1(u \to v) = u + v$, $\partial_2(p_1 \Leftrightarrow p_2) = \sum_{e \in p_1} e + \sum_{e \in p_2} e$, satisfying $\partial_1 \circ \partial_2 = 0$.
- **Betti numbers**: $\beta_0 = |V| - \mathrm{rk}(\partial_1)$, $\beta_1 = |E| - \mathrm{rk}(\partial_1) - \mathrm{rk}(\partial_2)$, $\beta_2 = |C_2| - \mathrm{rk}(\partial_2) = \dim_{\mathbb{F}_2} \ker(\partial_2)$. Every nonzero cycle $S \in \ker(\partial_2) = H_2(D, \mathbb{Z}_2)$ is called a **Squier 2-sphere** below. $D$ is a 2-complex: Squier's 3-cells (one per critical triple) are not included, so a cycle here may be a boundary $\partial_3$ in Squier's full complex (see `Idemp` in §2.1).

### 1.2 Edge Gauges, $H^2$ of the 2-Complex, Z3 UNSAT-Core Witnesses, and No-Go

Identify multiplicative signs $\{\pm 1\}$ with $(\mathbb{F}_2, \oplus)$ via $+1 \mapsto 0$, $-1 \mapsto 1$. A **2-cell orientation** is a 2-cochain $\varepsilon \in C^2(D, \mathbb{Z}_2)$ assigning $\varepsilon(d) \in \{\pm 1\}$ to each diamond $d$.

**Theorem 1 (Flatness Criterion).** For a confluent slice $D(w)$ (all cohomology is of the 2-complex, with $\mathbb{F}_2$ coefficients), (1), (2), (3) are equivalent and imply (4):
1. $[\varepsilon] = 0 \in H^2(D(w), \mathbb{Z}_2)$ (i.e., $\mathrm{Hol}_\varepsilon(S) = \prod_{d \in S} \varepsilon(d) = +1$ for every Squier 2-sphere $S \in \ker(\partial_2)$).
2. There exists an edge-phase 1-cochain $\phi : E \to \{\pm 1\}$ satisfying $\delta^1(\phi) = \varepsilon$, i.e. $\phi(p_1)\phi(p_2) = \varepsilon(d)$ for every 2-cell $d : p_1 \Leftrightarrow p_2$.
3. Path-holonomy $\mathrm{sgn}(p, p_0) = \prod_{d \in \Phi} \varepsilon(d)$ (for any flip chain $\partial_2 \Phi = p + p_0$) is well-defined (independent of $\Phi$), and satisfies $\mathrm{sgn}(p, p_0) = \phi(p)\phi(p_0)$.
4. The signed path-flip Laplacian on maximal reduction paths $\mathcal{P}(w)$,
   $$L_\varepsilon(\mathcal{P}(w)) \;=\; \sum_{d : p \leftrightarrow p'} \bigl(|p\rangle - \varepsilon(d)|p'\rangle\bigr)\bigl(\langle p| - \varepsilon(d)\langle p'|\bigr) \;\succeq\; 0,$$
   has zero minimum eigenvalue $\lambda_{\min}(L_\varepsilon) = 0$.

   (1) $\iff$ (2) is linear algebra over $\mathbb{F}_2$ ($\operatorname{im}\delta^1 = (\ker \partial_2)^\perp$), and (2) $\implies$ (4) because $\phi$ gives a zero vector of $L_\varepsilon$. (4) $\implies$ (2) is not proved; it holds on every tested slice.

**Theorem 2 (Z3 Minimized UNSAT Core = Irreducible Frustrated 2-Cycle).** Existence of $\phi$ is decided by Gaussian elimination over $\mathbb{F}_2$; Z3 is used to extract witnesses. When the $\mathbb{F}_2$-linear system $\delta^1(\phi) = \bar\varepsilon$ is UNSAT in Z3 with `core.minimize = True`, any subset-minimal unsatisfiable core $S \subseteq C_2$ satisfies $\partial_2(S) = 0 \pmod 2$ and $\prod_{d \in S} \varepsilon(d) = -1$.

**Theorem 3 (No-Go for Scalar-Curvature Unitary Connections, integral version).** Let $S$ be a 2-cycle with $\prod_{d \in S} \varepsilon(d) = -1$ that lifts to an integral (oriented) 2-cycle, i.e. its faces can be oriented so that every edge is traversed once in each direction. Then no finite-dimensional unitary (or invertible) edge connection $\rho : E \to \mathrm{GL}_d(\mathbb{C})$ of any dimension $d \ge 1$ satisfies $\rho(p_1) = \varepsilon(d)\rho(p_2)$ across all 2-cells $d$: composing the scalar identities around the oriented sphere forces $\rho(p_0) = \bigl(\prod_{d \in S} \varepsilon(d)\bigr)\rho(p_0) = -\rho(p_0)$, contradicting invertibility. Without an integral lift the argument fails, and $U(1)$ phases such as $\pm i$ can realize the cochain; the correct general statement uses $\mathbb{Z}$ coefficients. For the tested systems the $\mathbb{Q}$ and $\mathbb{F}_2$ ranks agree, so the $\mathbb{F}_2$ computations decide the integral question there.

### 1.3 Model B1 (Exact `DyadicMat` Coined Multiway Walk) & Model B2 (Local Unitary Rewrite Circuits)

- **Model B1**: On the $2|E|$-dimensional directed-dart space $\mathcal{H}_{\mathrm{dart}} = \bigoplus_{e \in E} \mathrm{span}\{|e^+\rangle, |e^-\rangle\}$, define exact orthogonal operators in $O(2|E|, \mathbb{Z}[1/\sqrt{2}])$:
  - Signed flip-flop shift $S_\phi : |e^+\rangle \leftrightarrow \phi(e)|e^-\rangle$.
  - Local vertex coin $C = \bigoplus_{v \in V} C_v$, where $C_v = H^{\otimes m}$ if $\deg(v) = 2^m$ and the adjacent-pair Hadamard cascade $\prod_{i=0}^{d-2} H_{(i, i+1)}$ otherwise.
  - One step $U_\phi = S_\phi C \in O(2|E|, \mathbb{Z}[1/\sqrt{2}])$.
  - **Vertex-Gauge Covariance**: If $\phi' = \phi \cdot \delta^0\psi$, then the diagonal matrix $D_\psi$ (scaling every dart at vertex $v$ by $\psi(v)$) commutes with $C$ and satisfies $U_{\phi'} = D_\psi U_\phi D_\psi$. Hence on any confluent slice ($\beta_1 = 0$), all observables $P_t(v)$ and echoes $\mathcal{E}_t = \langle \psi_0 | (U_\phi^T)^t (I - 2\Pi_{\mathrm{nf}}) U_\phi^t | \psi_0 \rangle = 1 - 2 P_t(\mathrm{nf})$ depend **exclusively** on the 2-cell curvature $\varepsilon = \delta^1\phi$.
- **Model B2**: For any equal-length binary rule $\ell \to \rho$ of length $k$ on $\mathcal{H}_n = (\mathbb{C}^2)^{\otimes n}$ (`a` $\mapsto |0\rangle$, `b` $\mapsto |1\rangle$), define the exact orthogonal `DyadicMat` gate acting on $\mathrm{span}\{|\ell\rangle, |\rho\rangle\}$ as
  $$G_{\ell \leftrightarrow \rho}(+1) = \frac{1}{\sqrt{2}}\begin{pmatrix} 1 & -1 \\ 1 & 1 \end{pmatrix} \;(\det = +1,\;\text{matchgate}), \qquad G_{\ell \leftrightarrow \rho}(-1) = \frac{1}{\sqrt{2}}\begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix} \;(\det = -1,\;\text{Hadamard}),$$
  and identity on all other $k$-bit patterns. We compose separated-rule brickwork sweeps $U_1 \in O(2^n, \mathbb{Z}[1/\sqrt{2}])$, evolve $t = n$ sweeps $U = U_1^n$, and compute exact operator Schmidt rank and von Neumann operator entropy $S_{\mathrm{op}}$ (in bits) of $U$ and the branchial echo $E_q = U^T Z_q U$ across the spatial bipartition cut.

---

## 2. Exact Squier Homology, Z3 Cohomology, & Model A Path-Flip Tables

All results below are computed by `src/pvp_core/multiway_squier.py` and verified in `tests/test_multiway_squier.py`. In every case, Z3 flatness (`SAT` vs. `UNSAT` with minimized MUS 2-sphere), $\mathbb{F}_2$ obstruction equations, signed path-flip Laplacian $\lambda_{\min}(L_\varepsilon)$, and exact DAG dynamic programming agree identically.

### 2.1 Cellular Betti Numbers & 2-Parameter Cohomology Obstructions

| System | Word $w$ | Confluent? | $\|V\|$ | $\|E\|$ | $\|C_2\|$ | $(\beta_0, \beta_1, \beta_2)$ | Uniform $(\mathrm{CRIT}, \mathrm{PEIF})$ Obstructions | Z3 Flat / 4 | Z3 MUS Sphere Sizes |
| :--- | :--- | :---: | ---: | ---: | ---: | :---: | :--- | :---: | :--- |
| `Sort2` $\{ba \to ab\}$ | `bbbaaa` | Yes | 20 | 30 | 12 | $(1, 0, 1)$ | None | **4 / 4** | — |
| `Sort3` $\{ba,ca,cb\}$ | `cba` | Yes | 6 | 6 | 1 | $(1, 0, 0)$ | None | **4 / 4** | — |
| `Sort3` $\{ba,ca,cb\}$ | `cbba` | Yes | 12 | 15 | 4 | $(1, 0, 0)$ | None | **4 / 4** | — |
| `Sort4` (3-permutohedron) | `dcba` | Yes | 24 | 36 | 14 | $(1, 0, 1)$ | None (uniform); 1 per-rule Peiffer eq | **4 / 4** | 14 (if 1 Peiffer type flipped) |
| `R_par` $\{bb \to aa, ba \to ab\}$ | `bbbb` | Yes | 8 | 12 | 6 | $(1, 0, 1)$ | None | **4 / 4** | — |
| `Idemp` $\{aa \to a\}$ | `aaaa` | Yes | 4 | 6 | 4 | $(1, 0, 1)$ | `CRIT XOR PEIF == 0` | **2 / 4** | $(-1,+1): 4,\; (+1,-1): 4$ |
| `Idemp` $\{aa \to a\}$ | `aaaaa` | Yes | 5 | 10 | 10 | $(1, 0, 4)$ | `CRIT XOR PEIF == 0` | **2 / 4** | $(-1,+1): 4,\; (+1,-1): 4$ |
| `Idemp` $\{aa \to a\}$ | `aaaaaa` | Yes | 6 | 15 | 20 | $(1, 0, 10)$ | `CRIT XOR PEIF == 0` | **2 / 4** | $(-1,+1): 4,\; (+1,-1): 4$ |
| `CommIdemp` $\{aa,bb,ba\}$ | `bbaa` | Yes | 14 | 21 | 9 | $(1, 0, 1)$ | `PEIF == 0` | **2 / 4** | $(+1,-1): 9,\; (-1,-1): 9$ |
| `CommIdemp` $\{aa,bb,ba\}$ | `bbbaa` | Yes | 28 | 58 | 42 | $(1, 0, 11)$ | `PEIF == 0` | **2 / 4** | $(+1,-1): 7,\; (-1,-1): 7$ |
| `CommIdemp` $\{aa,bb,ba\}$ | `bbbbaa` | Yes | 48 | 129 | 136 | $(1, 0, 54)$ | **`CRIT == 0`, `PEIF == 0`** (rigid!) | **1 / 4** | $(-1,+1): 4,\; (+1,-1): 4,\; (-1,-1): 9$ |
| `Z2_R0` $\{aa \to b, ab \to a\}$ | `aaaa` | **No** | 7 | 8 | 1 | $(1, \mathbf{1}, 0)$ | None ($\beta_1 = 1$ hole!) | 4 / 4 | — |
| `Z2_R0_KB` (KB completed) | `aaaa` | Yes | 7 | 11 | 6 | $(1, \mathbf{0}, \mathbf{1})$ | `CRIT XOR PEIF == 0` | **2 / 4** | $(-1,+1): 6,\; (+1,-1): 6$ |
| `Z2_R0_KB` (KB completed) | `aabba` | Yes | 8 | 16 | 14 | $(1, 0, 5)$ | `CRIT XOR PEIF == 0` | **2 / 4** | $(-1,+1): 4,\; (+1,-1): 4$ |
| `LP_R0` $\{bb \to ba, ba \to aa\}$ | `bbbb` | **No** | 12 | 18 | 7 | $(1, 0, \mathbf{0})$ | None (2 distinct NFs: `aaaa`, `aaab`) | 4 / 4 | — |
| `LP_R0_KB` $\{ba,bb \to aa, aab \to aaa\}$ | `bbbb` | Yes | 7 | 11 | 6 | $(1, 0, \mathbf{1})$ | `CRIT XOR PEIF == 0` | **2 / 4** | $(-1,+1): 6,\; (+1,-1): 6$ |
| `LP_R0_KB` $\{ba,bb \to aa, aab \to aaa\}$ | `bbbbb` | Yes | 12 | 26 | 22 | $(1, 0, \mathbf{7})$ | **`CRIT == 0`, `PEIF == 0`** (rigid!) | **1 / 4** | $(-1,+1): 6,\; (+1,-1): 6,\; (-1,-1): 5$ |

Key topological observations:
- For `Idemp {aa -> a}` on $a^n$, the multiway 2-complex has exact Betti numbers $\beta_0 = 1$, $\beta_1 = 0$, $\beta_2(a^n) = \binom{n-1}{3}$ over $\mathbb{F}_2$. The minimal frustrated 2-cycle at $a^4$ consists of **3 critical-pair digons + 1 Peiffer square**, forcing $\varepsilon_{\mathrm{crit}}^3 \varepsilon_{\mathrm{peif}} = +1$ for an edge gauge to exist. This 4-sphere is exactly $\partial_3$ of the 3-cell that the critical triple at $aaaa$ contributes to Squier's full complex, so in that complex it is a boundary; the `Idemp` obstruction is "no edge gauge realizes $\varepsilon$", not a nonzero class of Squier's $H^2$.
- On `Sort4(dcba)` (the exact 3-permutohedron: 8 Yang-Baxter hexagons + 6 Peiffer squares, $\chi = 24 - 36 + 14 = 2$), uniform signs satisfy $\varepsilon_{\mathrm{crit}}^8 \varepsilon_{\mathrm{peif}}^6 = +1$ identically, so all 4 uniform orientations are flat. However, the 6 Peiffer squares belong to 6 distinct rule pairs `(0,5), (1,4), (2,3), (3,2), (4,1), (5,0)`, yielding a single translation-invariant Zamolodchikov obstruction; flipping a single Peiffer pair triggers a 14-face Z3 MUS sphere with frustration gap $\lambda_{\min} = 0.0505$.
- On `CommIdemp(bbbbaa)` and `LP_R0_KB(bbbbb)`, distinct 2-cycles combine so that **no non-trivial uniform diamond orientation admits an edge gauge**.

### 2.2 Model A Signed Path-Flip Laplacian $L_\varepsilon(\mathcal{P}(w))$ & Interference Sums

| System | Word $w$ | $\|P(w)\|$ | Flips | $\varepsilon=(+1,+1)$ | $\varepsilon=(-1,+1)$ | $\varepsilon=(+1,-1)$ | $\varepsilon=(-1,-1)$ |
| :--- | :--- | ---: | ---: | :--- | :--- | :--- | :--- |
| `Sort2` | `bbbaaa` | 42 | 84 | FLAT (`+42`, 1.000) | FLAT (`+42`, 1.000) | FLAT (**`0`**, 0.000) | FLAT (**`0`**, 0.000) |
| `Sort3` | `cba` | 2 | 1 | FLAT (`+2`, 1.000) | FLAT (**`0`**, 0.000) | FLAT (`+2`, 1.000) | FLAT (**`0`**, 0.000) |
| `Sort3` | `cbba` | 6 | 6 | FLAT (`+6`, 1.000) | FLAT (`-2`, 0.333) | FLAT (`+2`, 0.333) | FLAT (`+2`, 0.333) |
| `Sort4` | `dcba` | 16 | 18 | FLAT (`+16`, 1.000) | FLAT (**`+8`**, 0.500) | FLAT (**`0`**, 0.000) | FLAT (**`0`**, 0.000) |
| `R_par` | `bbbb` | 6 | 6 | FLAT (`+6`, 1.000) | FLAT (`+2`, 0.333) | FLAT (**`0`**, 0.000) | FLAT (**`0`**, 0.000) |
| `Idemp` | `aaaa` | 6 | 8 | FLAT (`+6`, 1.000) | **FRUST** ($\lambda_{\min}=0.4384$) | **FRUST** ($\lambda_{\min}=0.4384$) | FLAT (**`0`**, 0.000) |
| `Idemp` | `aaaaa` | 24 | 56 | FLAT (`+24`, 1.000) | **FRUST** ($\lambda_{\min}=0.9717$) | **FRUST** ($\lambda_{\min}=0.9717$) | FLAT (**`0`**, 0.000) |
| `CommIdemp` | `bbaa` | 10 | 11 | FLAT (`+10`, 1.000) | FLAT (`+2`, 0.200) | **FRUST** ($\lambda_{\min}=0.0997$) | **FRUST** ($\lambda_{\min}=0.0997$) |
| `CommIdemp` | `bbbaa` | 111 | 234 | FLAT (`+111`, 1.000) | FLAT (`-11`, 0.099) | **FRUST** ($\lambda_{\min}=0.0899$) | **FRUST** ($\lambda_{\min}=0.0899$) |
| `CommIdemp` | `bbbbaa` | 2278 | 7793 | FLAT (`+2278`, 1.000) | **FRUST** ($\lambda_{\min}=0.0630$) | **FRUST** ($\lambda_{\min}=0.1790$) | **FRUST** ($\lambda_{\min}=0.1054$) |
| `Z2_R0_KB` | `aaaa` | 6 | 6 | FLAT (`+6`, 1.000) | **FRUST** ($\lambda_{\min}=0.2679$) | **FRUST** ($\lambda_{\min}=0.2679$) | FLAT (**`0`**, 0.000) |
| `LP_R0_KB` | `bbbb` | 6 | 6 | FLAT (`+6`, 1.000) | **FRUST** ($\lambda_{\min}=0.2679$) | **FRUST** ($\lambda_{\min}=0.2679$) | FLAT (**`0`**, 0.000) |
| `LP_R0_KB` | `bbbbb` | 20 | 30 | FLAT (`+20`, 1.000) | **FRUST** ($\lambda_{\min}=0.1435$) | **FRUST** ($\lambda_{\min}=0.2131$) | **FRUST** ($\lambda_{\min}=0.3895$) |

Notice on `Idemp`: under the flat orientation $\varepsilon = (-1,-1)$, Z3 synthesizes the simplicial face-map edge gauge $\phi(a^k, i) = (-1)^i$, giving exact cancellation
$$I_{(-1,-1)}(a^n) \;=\; \prod_{k=2}^{n} \sum_{i=0}^{k-2} (-1)^i \;=\; 0 \quad \forall\, n \ge 3$$
out of $(n-1)!$ reduction paths (literally the simplicial identity $\partial \circ \partial = 0$).

---

## 3. Model B1: Exact `DyadicMat` Coined Multiway Quantum Walks

Every walk $U_\phi = S_\phi C$ is verified exactly orthogonal ($U_\phi^T U_\phi = I$) in $\mathbb{Z}[1/\sqrt{2}]$.

1. **Exact Gauge Invariance vs. Yang-Baxter Aharonov-Bohm Flux on `Sort3(cba)`**:
   - Trivial $\varepsilon(Y) = +1$ and vertex-gauge-transformed $\phi' = \delta^0 \psi$ satisfy exact matrix identity $U_{\phi'} = D_\psi U_{+1} D_\psi$ and identical `Dyadic` normal-form probabilities:
     - $P_{1..8}(\text{abc}) = [0,\; 0,\; \tfrac{1}{4},\; 0,\; \tfrac{9}{16},\; 0,\; \tfrac{29}{64},\; 0]$, Echo $\mathcal{E}_5 = -\tfrac{1}{8}$.
   - Threading flat $\pi$-flux $\varepsilon(Y) = -1$ through the Yang-Baxter hexagon (via Z3 edge gauge) changes exact interference:
     - $P_{1..8}(\text{abc}) = [0,\; 0,\; \tfrac{1}{4},\; 0,\; \tfrac{13}{16},\; 0,\; \tfrac{49}{64},\; 0]$, Echo $\mathcal{E}_5 = -\tfrac{5}{8}$.
2. **Breaking Aharonov-Bohm Dark-State Caging on `Idemp(aaaa)`**:
   - Under trivial $\varepsilon = (+1,+1)$, the two interfering branches of the critical-pair digon `aaa => aa` cancel identically at the coupling dart to `a`, producing **exact permanent dark-state caging**: $P_t(a) = 0$ for all $t \in [1, 50]$ (even from the uniform superposition over all 3 outgoing darts of `aaaa`).
   - Under the flat simplicial curvature $\varepsilon = (-1,-1)$ (realized by $\phi(a^k, i) = (-1)^i$), the digon sign flip turns destructive cancellation into constructive interference at `aa`, unlocking exact probability $P_5(a) = \tfrac{1}{8}$ (peak $0.1722$ over $t \le 50$).
3. **Knuth-Bendix $H^1 \to H^2$ Topological Surgery on `Z2_R0(aaaa)` vs. `Z2_R0_KB(aaaa)`**:
   - Before completion (`Z2_R0`, $\beta_1 = 1$, $\beta_2 = 0$, normal forms `['b', 'bb']`): Z3 synthesizes a curvature-free ($\delta^1\phi = +1$ on all closed diamonds) non-trivial 1-cocycle $[\phi] \neq 0 \in H^1(D, \mathbb{Z}_2)$ threading the unclosed critical-pair hole. It shifts $P_4(\mathrm{NFs})$ from `0.3748` to **`0.6873`** and $P_6(\mathrm{NFs})$ from `0.4227` to **`0.6579`**.
   - After automated Knuth-Bendix completion (`Z2_R0_KB`, $\beta_1 = 0$, $\beta_2 = 1$, unique normal form `['b']`): Z3 certifies $H^1 = 0$ (no curvature-free holonomy can survive), while $\beta_2$ jumps $0 \to 1$ and flat $(-1,-1)$ 2-cell curvature shifts $P_7(b)$ from `0.6589` to **`0.4350`**.

---

## 4. Model B2: Local Unitary Rewrite Circuits — 1D Matchgate Collapse vs. 1D Non-Matchgate & 2D Confluent Grid Explosion

### 4.1 1D vs. 2D Globally Confluent Systems (`Sort2` and `R_par` / `R_par2D`)

Both `Sort2 {ba -> ab}` and `R_par {bb -> aa, ba -> ab}` (1D) as well as `R_par2D` (2D $L_r \times L_c$ grid, exhaustively verified 100% globally confluent across all $2^{L_r L_c}$ states for $2 \times 2$, $2 \times 3$, and $2 \times 4$) compute $O(n)$ classical normal forms. Yet the midpoint operator Schmidt rank and entropy $S_{\mathrm{op}}$ (bits) of the branchial echo $E = (U^T)^n Z_0 U^n$ split dramatically:

| System & Geometry | Local Gate Orientation | Confluent? | Size ($n$) | Cut (max rank) | `Echo(Z0)` Rank | `Echo(Z0)` $S_{\mathrm{op}}$ | $U^n$ Rank | $U^n$ $S_{\mathrm{op}}$ |
| :--- | :--- | :---: | :---: | :---: | ---: | ---: | ---: | ---: |
| 1D `Sort2` $\{ba \to ab\}$ | `det = +1` (matchgate $R_{\pi/4}$) | Yes | $n=4$ | 2\|2 (16) | **4** | 0.299 | 16 | 3.938 |
| 1D `Sort2` $\{ba \to ab\}$ | `det = +1` (matchgate $R_{\pi/4}$) | Yes | $n=6$ | 3\|3 (64) | **4** | 0.537 | 64 | 5.568 |
| 1D `Sort2` $\{ba \to ab\}$ | `det = +1` (matchgate $R_{\pi/4}$) | Yes | $n=8$ | 4\|4 (256) | **4** | 0.387 | 256 | 6.936 |
| 1D `Sort2` $\{ba \to ab\}$ | `det = -1` (Hadamard $H$) | Yes | $n=4$ | 2\|2 (16) | **16** | 2.686 | 16 | 3.260 |
| 1D `Sort2` $\{ba \to ab\}$ | `det = -1` (Hadamard $H$) | Yes | $n=6$ | 3\|3 (64) | **64** | 3.437 | 64 | 4.431 |
| 1D `Sort2` $\{ba \to ab\}$ | `det = -1` (Hadamard $H$) | Yes | $n=8$ | 4\|4 (256) | **256** | 3.911 | 256 | 5.947 |
| 1D `R_par` $\{bb \to aa, ba \to ab\}$ | `det = +1` (matchgate $R_{\pi/4}$) | Yes | $n=4$ | 2\|2 (16) | **4** | 1.363 | 16 | 1.675 |
| 1D `R_par` $\{bb \to aa, ba \to ab\}$ | `det = +1` (matchgate $R_{\pi/4}$) | Yes | $n=6$ | 3\|3 (64) | **4** | 1.772 | 32 | 2.987 |
| 1D `R_par` $\{bb \to aa, ba \to ab\}$ | `det = +1` (matchgate $R_{\pi/4}$) | Yes | $n=8$ | 4\|4 (256) | **4** | 1.688 | 256 | 4.698 |
| 1D `R_par` $\{bb \to aa, ba \to ab\}$ | `det = -1` (Hadamard $H$) | Yes | $n=4$ | 2\|2 (16) | **12** | 2.425 | 16 | 3.344 |
| 1D `R_par` $\{bb \to aa, ba \to ab\}$ | `det = -1` (Hadamard $H$) | Yes | $n=6$ | 3\|3 (64) | **64** | 5.233 | 64 | 5.221 |
| 1D `R_par` $\{bb \to aa, ba \to ab\}$ | `det = -1` (Hadamard $H$) | Yes | $n=8$ | 4\|4 (256) | **256** | 7.257 | 256 | 7.257 |
| **2D `R_par2D` ($2 \times 2$)** | **`det = +1` (same matchgate!)** | **Yes** | $n=4$ | 2\|2 (16) | **10** | 2.588 | 14 | 2.965 |
| **2D `R_par2D` ($2 \times 3$)** | **`det = +1` (same matchgate!)** | **Yes** | $n=6$ | 2\|4 (16) | **16** | 3.952 | 16 | 3.891 |
| **2D `R_par2D` ($2 \times 4$)** | **`det = +1` (same matchgate!)** | **Yes** | $n=8$ | 4\|4 (256) | **240** | 7.243 | 256 | 7.243 |
| 2D `R_par2D` ($2 \times 4$) | `det = -1` (Hadamard $H$) | Yes | $n=8$ | 4\|4 (256) | **256** | 7.266 | 256 | 7.281 |

**Mechanism**: In 1D, both $G_{ba \leftrightarrow ab}(+1)$ (odd-parity block) and $G_{bb \leftrightarrow aa}(+1)$ (even-parity block) preserve the matchgate determinant equality $\det(\text{even}) = \det(\text{odd}) = +1$. Thus $U$ is a free-fermion (Gaussian) circuit keeping $U^T Z_0 U$ quadratic in Majorana operators, bounding its operator Schmidt rank across any cut by $O(1)$ (`4` for $Z_0$). Flipping the local block sign to $\det = -1$ introduces a $\mathrm{CZ}$-class 4-fermion interaction, while moving the *same* $\det = +1$ matchgate onto a 2D confluent grid introduces non-local Jordan-Wigner $Z$-strings along vertical bonds — in both cases taking operator Schmidt rank to $4^{n/2}$. Neither effect depends on confluence: replacing the rewrite gates by any generic non-matchgate (or the same matchgate on a non-planar layout) gives the same jump, whether or not the underlying rules are confluent.

### 4.2 System 3: Knuth-Bendix Completion Before vs. After (`LP_R0` $\to$ `LP_R0_KB`)

Automated interreduced shortlex Knuth-Bendix completion transforms non-confluent `LP_R0 = {bb -> ba, ba -> aa}` into globally confluent `LP_R0_KB = {ba -> aa, bb -> aa, aab -> aaa}`.

| System ($n=6$, `det = -1`, mid-cut max = 64) | Confluent? | $U^6$ $S_{\mathrm{op}}$ | `Echo(Z_0)` | `Echo(Z_1)` | `Echo(Z_2)` | `Echo(Z_3)` | `Echo(Z_4)` | `Echo(Z_5)` |
| :--- | :---: | ---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `LP_R0` $\{bb \to ba, ba \to aa\}$ | **No** | 3.718 | **4** (1.65) | 16 (2.91) | 64 (3.11) | 64 (2.73) | 16 (2.21) | **4** (1.59) |
| `LP_R0_KB` $\{ba \to aa, bb \to aa, aab \to aaa\}$ | **Yes** | **5.267** | **64** (5.25) | **64** (5.27) | **64** (5.24) | **64** (5.26) | **64** (5.29) | **64** (5.27) |

For `det = +1` at $n=6$, $U^6$ entropy likewise rises from `3.722` to **`5.047`** bits and every single-site echo entropy rises from `3.48..4.45` to **`5.23..5.31`** bits. In `LP_R0`, `bb -> ba` commutes with $Z_{\text{left}}$ and `ba -> aa` commutes with $Z_{\text{right}}$, throttling boundary echo spread; adding the 3-site Knuth-Bendix completion rule `aab -> aaa` makes the system confluent and also adds a 3-site gate that is a generic non-matchgate without the boundary commutation; the latter, not confluence, is what saturates operator entanglement across all sites.

---

## 5. Hankel / Transfer-Matrix Ranks Across Midpoint Split $w = w_L w_R$

For every string $w = w_L w_R \in \Sigma^{2m}$ ($N = |\Sigma|^m$), we compare the classical normal-form Myhill-Nerode classes against the exact matrix rank of the unsigned path-count Hankel matrix $M_+[w_L, w_R] = |P(w)|$ and the alternating-position signed path-integral Hankel matrix $M_{\mathrm{alt}}[w_L, w_R] = \sum_p \prod_{e \in p} (-1)^{\mathrm{pos}(e)}$.

| System | Confluent? | $n$ ($N$) | Multi-NF Words | Classical NF Classes | $\mathrm{rk}(M_+)$ | $\mathrm{rk}(M_{\mathrm{alt}})$ | Exact Zeros in $M_{\mathrm{alt}}$ |
| :--- | :---: | :---: | ---: | ---: | ---: | ---: | ---: |
| `Sort2` | Yes | 4 / 6 / 8 (4 / 8 / 16) | 0 / 0 / 0 | 3 / 4 / 5 ($O(n)$) | 3 / 8 / **16** | **4 / 8 / 16** ($2^{n/2}$) | 0 / 0 / 0 |
| `R_par` | Yes | 4 / 6 / 8 (4 / 8 / 16) | 0 / 0 / 0 | **2 / 2 / 2** ($O(1)$) | 2 / 4 / **8** | **2 / 4 / 8** ($2^{n/2-1}$) | 0 / 0 / 0 |
| `CommIdemp` | Yes | 4 / 6 / 8 (4 / 8 / 16) | 0 / 0 / 0 | **3 / 3 / 3** ($O(1)$) | 4 / 8 / **16** | 3 / 4 / 4 | 10/16, 53/64, **238/256** |
| `Z2_R0` | **No** | 4 / 6 / 8 (4 / 8 / 16) | 8 / 52 / 240 | 4 / 8 / 14 | 2 / 4 / 7 | 2 / 4 / 8 | 0/16, 4/64, 10/256 |
| `Z2_R0_KB` | Yes | 4 / 6 / 8 (4 / 8 / 16) | 0 / 0 / 0 | **2 / 2 / 2** ($O(1)$) | **1 / 1 / 1** | **0 / 0 / 0** | **16/16, 64/64, 256/256** |
| `LP_R0` | **No** | 4 / 6 / 8 (4 / 8 / 16) | 2 / 8 / 32 | 2 / 1 / 1 | 3 / 4 / 5 | 3 / 6 / 9 | 3/16, 22/64, 120/256 |
| `LP_R0_KB` | Yes | 4 / 6 / 8 (4 / 8 / 16) | 0 / 0 / 0 | **1 / 1 / 1** (const!) | 3 / 8 / **15** | 3 / 8 / **15** ($2^{n/2}-1$) | 3/16, 5/64, 8/256 |

**Synthesis**: Classical normal-form complexity ($O(1)$ Myhill-Nerode classes on `R_par`, `CommIdemp`, `LP_R0_KB`) does not bound the rank of the signed path-sum Hankel matrix for the chosen alternating-position signs (which are a convention, not part of the rewrite system). Even in 1D confluent systems, path-sum Hankel rank can saturate $2^{n/2}$ (`Sort2`), $2^{n/2-1}$ (`R_par`), or jump from linear to $2^{n/2}-1$ upon Knuth-Bendix completion (`LP_R0 -> LP_R0_KB`), while flat simplicial edge phases can annihilate up to 100% of strings (`Z2_R0_KB`: 256/256 exact zeros) or 93% of strings (`CommIdemp`: 238/256 exact zeros).
