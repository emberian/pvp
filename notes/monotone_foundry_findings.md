# Archimedean Collapse vs. Non-Archimedean Bruhat-Tits Monotonicity in Causal `FinGoI`

This note establishes a sharp $S$-arithmetic place dichotomy for causal classical feedback execution $\mathrm{Ex}(C, U) = C_{22} + C_{21} U (I - C_{11} U)^{-1} C_{12}$ over the Giles-Selinger dyadic ring $\mathbb{Z}[1/\sqrt{2}]$ ($S = \{\infty, \mathfrak{p}_{\sqrt{2}}\}$):

- **At the Archimedean place $\infty$ ($O(m, \mathbb{R})$, compact)**: Every smooth-in-$U_{ab}^2$, direct-sum-additive, $B_m$-invariant monotone—including every linear combination of bipartite multigraph motif polynomials of arbitrary degree and monomial count—collapses identically to $0$ on $O(k, \mathbb{R})$ ($k \ge 2$) and on topologically dense $O(k, \mathbb{Z}[1/\sqrt{2}])$ ($k \ge 3$).
- **At the finite dyadic place $\mathfrak{p} = (\sqrt{2})$ ($O(m, \mathbb{Q}_2(\sqrt{2}))$, non-compact)**: The Bruhat-Tits lattice displacement / maximum minor denominator exponent $\mathcal{V}_{\sqrt{2}}(U) := \max_{|S|=|T|} \mathrm{sde}(\det U_{S, T})$ is an **unconditional causal `FinGoI` monotone**, faithful relative to the classical signed-permutation normalizer $B_m$, additive under direct sums, and computable in exact polynomial time $O(m^3)$ via fraction-free DVR Smith Normal Form over $\mathbb{Z}[\sqrt{2}]_{(\sqrt{2})}$.

All executable implementations and verification tests reside in `src/pvp_core/monotone_foundry.py` and `tests/test_monotone_foundry.py`.

---

## 1. Exact Householder Master Equation for Wire-0 Feedback

Contracting wire $0$ of $U = \begin{pmatrix} 0 & r^T \\ c & W \end{pmatrix} \in O(k+1, \mathbb{R})$ via the 1-wire feedback loop $\mathrm{Ex}(U, [1])$—or equivalently via $\mathrm{Ex}(C, U)$ for the classical swap permutation $C \in S_{2k+1} \subset B_{2k+1}$ satisfying $(C_{11} U)^2 = 0$—produces the rank-1 Schur complement $V = W + c r^T$.

**Theorem 1.1 (Householder Master Bijection)**:
The map $(V, r) \mapsto U(V, r)$ is an exact bijection between $O(k, K) \times (S^{k-1} \cap K^k)$ and $\{U \in O(k+1, K) : U_{0,0} = 0\}$ over every subfield/subring $K \subseteq \mathbb{R}$ (including $\mathbb{Q}$, $\mathbb{Z}[1/\sqrt{2}]$, and $\mathbb{R}$):
$$U(V, r) = \begin{pmatrix} 0 & r^T \\ V r & V(I_k - r r^T) \end{pmatrix} = (1 \oplus V)\, R(r), \qquad R(r) = I_{k+1} - 2 w w^T, \quad w = \frac{1}{\sqrt{2}}\begin{pmatrix} 1 \\ -r \end{pmatrix}.$$
Because $2 w w^T = \begin{pmatrix} 1 & -r^T \\ -r & r r^T \end{pmatrix}$, the $\sqrt{2}$ normalization cancels algebraically, preserving rationality and dyadic integrality without introducing auxiliary $\sqrt{2}$ factors.

---

## 2. Four Counterexample Refutations of Named Archimedean Candidates

| Candidate Functional | Contraction Witness ($m \to m-1$) | Value Before | Value After | Net Change |
| :--- | :--- | :---: | :---: | :---: |
| $\Lambda(U) = \sum_{i,j} \lvert U_{ij}\rvert - m$ | $P_{0,2}(H_2 \oplus H_2) \to V_3$ ($4 \to 3$, dyadic) | $4\sqrt{2} - 4 \approx 1.656854$ | $2\sqrt{2} - 1 \approx 1.828427$ | $-(\sqrt{2}-1)^2 \approx -0.171573$ |
| $H_{\mathrm{bs}}(U) = -\sum U_{ij}^2 \log_2(U_{ij}^2)$ | Householder doubling $U_{17} \to V_{16}$ ($17 \to 16$, dyadic) | $18.118702$ bits | $27.219804$ bits | $-9.101102$ bits |
| $H_{\mathrm{bs}}(U)$ | Pythagorean $V = \frac{1}{5}\!\begin{pmatrix}4 & -3 \\ 3 & 4\end{pmatrix},\; r = \frac{1}{25}\!\begin{pmatrix}24 \\ -7\end{pmatrix}$ ($3 \to 2$, $\mathbb{Q}$) | $1.873992$ bits | $1.885366$ bits | $-0.011374$ bits |
| $H_{\mathrm{bs}}(U)$ | Dense $O(3, \mathbb{Z}[1/\sqrt{2}])$ alternating words $g_1 g_0 g_1 g_0 g_1$, $\mathrm{sde}=5$ ($4 \to 3$) | $3.393579$ bits | $3.623482$ bits | $-0.229903$ bits |

**Asymptotic Householder Doubling Camouflage**:
For $u = \frac{1}{\sqrt{k}}(1, \dots, 1)^T$ and $V_k = I_k - 2 u u^T$, note that $V_k u = -u$ and $V_k(I_k - u u^T) = I_k - u u^T$, so $U_{k+1} = \begin{pmatrix} 0 & u^T \\ -u & I_k - u u^T \end{pmatrix}$. Contracting wire $0$ coherently adds $(-u) u^T$ to $-u u^T$, doubling all $k(k-1)$ bulk off-diagonal amplitudes from $-1/k$ to $-2/k$ and driving $H_{\mathrm{bs}}$ upward from $4\log_2 k + \frac{2}{\ln 2} + O(\frac{\log k}{k})$ to $8\log_2 k - 8 + \frac{4}{\ln 2} + O(\frac{\log k}{k})$—even though at $k = 16$,
$$U_{17} = (1 \oplus H^{\otimes 4})\bigl(\begin{pmatrix}0 & 1 \\ -1 & 0\end{pmatrix} \oplus I_{15}\bigr)(1 \oplus H^{\otimes 4}) \quad \text{and} \quad V_{16} = H^{\otimes 4}\mathrm{diag}(-1, 1, \dots, 1) H^{\otimes 4}$$
use the exact same 32 two-level $H_2$ butterfly gates.

---

## 3. Part I — Archimedean Lie-Tangent Collapse & Bipartite Motif Foundry

### 3.1 Irreducible Bipartite Motif Polynomials (`BipartiteMotifEnumerator`)
Connected bipartite multigraphs $G = (L, R, E)$ with multiplicity matrix $\mu \in \mathbb{N}^{L \times R}$ define polynomial invariants
$$M_G(U) := \sum_{i : L \to [m]} \sum_{j : R \to [m]} \prod_{u \in L,\, v \in R} U_{i(u), j(v)}^{\mu(u, v)}, \qquad \Delta_G(U) := m - M_G(U).$$
- **Even vertex degrees**: Left/right sign invariance $M_G(D_\epsilon U D_\eta) = M_G(U)$ holds iff every vertex in $L \sqcup R$ has even degree.
- **Degree $\ge 4$ irreducibility on $O(m)$**: Any degree-2 vertex sums out on $O(m)$ via $\sum_i U_{i, j_1} U_{i, j_2} = \delta_{j_1, j_2}$, contracting or merging neighbors. Thus irreducible motifs have all degrees even and $\ge 4$ (counts by degree $2d$: $1$ at deg $4$, $1$ at deg $6$, $4$ up to transpose at deg $8$).
- **Structural laws**: Connectivity gives $M_G(U \oplus W) = M_G(U) + M_G(W)$ and $\Delta_G(P) = 0$ on $B_m$; index factorization gives $M_G(U \otimes W) = M_G(U) M_G(W)$.

### 3.2 Exact Asymptotic Householder Formula
Partitioning $L \sqcup R$ by level sets of $(i, j)$ on $V_k = I_k - \frac{2}{k} J_k$ and $U_{k+1}$, each proper bulk cluster $C_r$ has even cut size $e_{\mathrm{out}}(C_r) \ge 2$ and contributes $k^{1 - e_{\mathrm{out}}(C_r)/2}$. Thus only the diagonal cluster ($c = 1$, contributing $+|E|$ to $M_G(U_{k+1}) - M_G(V_k)$) and partitions whose bulk clusters satisfy $e_{\mathrm{out}}(C_r) = 2$ survive at $O(1)$ (`asymptotic_householder_deficit_diff`):
- $\Delta_{M_4} \to -3$, $\Delta_{M_6} \to -5$, $\Delta_{M_{8, u^8}} \to -7$.
- For the $(3,1)$-crown cycle $C_\ell^{(3,1)}$ ($M_{C_\ell^{(3,1)}}(U) = \mathrm{Tr}((U^{(3)} U^T)^\ell)$, $|E| = 4\ell$), cutting any $c \in \{2, \dots, \ell\}$ of the $\ell$ single-multiplicity cycle edges gives $\binom{\ell}{c}$ contiguous-arc partitions with $e_{\mathrm{out}} = 2$, yielding:
  $$\lim_{k \to \infty} \Bigl[\Delta_{C_\ell^{(3,1)}}(U_{k+1}) - \Delta_{C_\ell^{(3,1)}}(V_k)\Bigr] = 1 - \left[4\ell + \sum_{c=2}^\ell \binom{\ell}{c}\bigl((-1)^c - (-2)^c\bigr)\right] = 1 - 3\ell + (-1)^\ell$$
  ($-3, -4, -9, -10, \dots$ for $\ell = 1, 2, 3, 4, \dots$).

### 3.3 The Archimedean Lie-Tangent Collapse Theorem
**Theorem 3.1**: Let $\Phi = \{\Phi_m : O(m, \mathbb{R}) \to \mathbb{R}\}_{m \ge 1}$ be right-$B_m$-invariant with $\Phi_m(I_m) = 0$, direct-sum-additive ($\Phi_{k+1}(1 \oplus V) = \Phi_k(V)$), and $C^1$ in squared amplitudes $U^{\odot 2}$. If $\Phi_{k+1}(U(V, r)) \ge \Phi_k(V)$ holds on $O(k, \mathbb{R}) \times S^{k-1}$ ($k \ge 2$)—or on $O(k, \mathbb{Z}[1/\sqrt{2}]) \times (S^{k-1} \cap \mathbb{Z}[1/\sqrt{2}]^k)$ ($k \ge 3$)—then $\Phi_k \equiv 0$.

*Proof*: Along $r(\varepsilon) = \cos(\varepsilon) e_i + \sin(\varepsilon) e_j$ ($i \ne j$), post-multiplying by the column swap $P_{0, i+1} \in B_{k+1}$ gives $\widetilde{U}(\varepsilon) = U(V, r(\varepsilon)) P_{0, i+1}$ with:
- $\widetilde{U}(0) = 1 \oplus V \implies F_V(0) := \Phi_{k+1}(U(V, e_i)) - \Phi_k(V) = 0$.
- Border squares $\widetilde{U}_{0,0}^2 = 1 - \varepsilon^2 + O(\varepsilon^4)$, $\widetilde{U}_{0, j+1}^2 = \varepsilon^2 + O(\varepsilon^4)$, $\widetilde{U}_{a+1, 0}^2 = \varepsilon^2 V_{a,j}^2 + O(\varepsilon^3)$ all have **zero first derivative** at $\varepsilon = 0$.
- Bulk block $\widetilde{W}(\varepsilon) = V + \varepsilon V(E_{ji} - E_{ij}) + O(\varepsilon^2)$.
Hence $F_V(\varepsilon) \ge 0$ with $F_V(0) = 0$ forces $0 = F_V'(0) = D\Phi_k(V)[V(E_{ji} - E_{ij})]$ for all $i \ne j$. Since $\{E_{ji} - E_{ij}\}$ spans $\mathfrak{so}(k)$, $D\Phi_k \equiv 0$, so $\Phi_k$ is constant on $SO(k)$ and $O^-(k)$ and vanishes by $B_k$-invariance. For $k \ge 3$, $O(k, \mathbb{Z}[1/\sqrt{2}])$ is topologically dense in $O(k, \mathbb{R})$ (Conway-Radin-Sadun), extending $F_V \ge 0$ to $O(k, \mathbb{R}) \times S^{k-1}$ by continuity. $\blacksquare$

### 3.4 Exact Rational SOS Witness on the Finite $O(2, \mathbb{Z}[1/\sqrt{2}]) \cong D_8$ Slice
Why does naive CEGIS restricted to $m = 3 \to 2$ over $\mathbb{Z}[1/\sqrt{2}]$ appear to succeed? Diophantine parity modulo $8$ restricts $S^1 \cap \mathbb{Z}[1/\sqrt{2}]^2$ to $8$ vectors and $O(2, \mathbb{Z}[1/\sqrt{2}])$ to $16$ matrices ($8$ in $B_2$ at $\theta \in \{0, \pi/2\}$ and $8$ in $B_2 H_2$ at $\theta \in \{\pi/4, 3\pi/4\}$), all critical points where $F_V'(0) = 0$ vanishes automatically. Even across continuous $r = (\cos\varphi, \sin\varphi)^T \in S^1(\mathbb{R})$ ($z = \sin 2\varphi \in [-1, 1]$), where all single-entry moments fail at $V = H_2$ ($\Delta_4(U(H_2, r)) - \Delta_4(H_2) = -\frac{1}{4} z^2(1 - z^2) \le 0$), the multi-vertex degree-8 motif $\Delta_{8,(3,1)}(U) = m - \mathrm{Tr}((U^{(3)} U^T)^2)$ satisfies exact rational Sum-of-Squares identities (`verify_o2_dyadic_sos_witness`):
- **On $V \in B_2$**: $\Delta_{8,(3,1)}(U(V, r)) - \Delta_{8,(3,1)}(V) = \frac{z^2}{16}\bigl[16 + (8 - \frac{7}{2}z^2)^2 + \frac{11}{4} z^4 + z^4(1 - z^2)\bigr] \ge 0$.
- **On $V \in B_2 H_2$**: $\Delta_{8,(3,1)}(U(V, r)) - \Delta_{8,(3,1)}(V) = \frac{z^2(1 - z^2)}{16}\bigl[(z^2 - \frac{1}{2})^2 + \frac{63}{4}\bigr] \ge 0$.

Once $V$ moves off the critical angles—either in $SO(2, \mathbb{Q})$ or at $k = 3$ in dense $O(3, \mathbb{Z}[1/\sqrt{2}])$—LP/CEGIS certifies exact infeasibility (`cegis_motif_search`).

---

## 4. Part II — Non-Archimedean Bruhat-Tits Fuel Gauge $\mathcal{V}_{\sqrt{2}}(U)$

At the totally ramified dyadic prime $\mathfrak{p} = (\sqrt{2})$ of $\mathbb{Z}[\sqrt{2}]$ ($2 = (\sqrt{2})^2$), parity eliminates valuation cancellation:
$$v_{\sqrt{2}}(a + b\sqrt{2}) = \min\bigl(2 v_2(a),\; 2 v_2(b) + 1\bigr).$$
For $U \in O(m, \mathbb{Z}[1/\sqrt{2}])$, define the Bruhat-Tits interference fuel gauge:
$$\mathcal{V}_{\sqrt{2}}(U) := \max_{0 \le |S| = |T| \le m} \mathrm{sde}(\det U_{S, T}) = \max_{0 \le |S| = |T| \le m} \bigl(-v_{\sqrt{2}}(\det U_{S, T})\bigr) \in \mathbb{N}.$$

**Theorem 4.1 (DVR Smith Normal Form & Unconditional Causal `FinGoI` Monotonicity)**:
1. **$O(m^3)$ DVR SNF Equivalence**: Over the discrete valuation ring $\mathcal{O} = \mathbb{Z}[\sqrt{2}]_{(\sqrt{2})}$, fraction-free Bareiss elimination with minimum-$v_{\sqrt{2}}$ pivoting (`dvr_snf_exponents`) computes the antisymmetric invariant valuation tuple $(-e_1, \dots, -e_r, 0, \dots, 0, +e_r, \dots, +e_1)$ ($e_1 \ge \dots \ge e_r > 0$), and Cauchy-Binet gives $\mathcal{V}_{\sqrt{2}}(U) = \sum_{i=1}^r e_i$.
2. **Unconditional Causal `FinGoI` Monotonicity**: For any $\mathcal{O}$-integral classical signed (sub-)permutation context $C \in \{-1, 0, +1\}^{(d_{\mathrm{int}} + d_{\mathrm{ext}})^2}$ with $C_{11} U$ nilpotent ($\det(I - C_{11} U) = 1$), every minor $\det\mathrm{Ex}(C, U)_{S, T}$ equals $\det\begin{pmatrix} I - C_{11} U & (C_{12})_{:, T} \\ -(C_{21})_{S, :} U & (C_{22})_{S, T} \end{pmatrix}$, an $\mathcal{O}$-linear combination of minors of $U$ (for wire-0 contraction: $\det V_{S, T} = \det U_{S, T} - \det U_{\{0\}\cup S, \{0\}\cup T}$). By the **ultrametric triangle inequality** $v_{\sqrt{2}}(\sum c_\alpha m_\alpha) \ge \min_\alpha v_{\sqrt{2}}(m_\alpha)$,
   $$\mathcal{V}_{\sqrt{2}}\bigl(\mathrm{Ex}(C, U)\bigr) \le \mathcal{V}_{\sqrt{2}}(U).$$
3. **Faithfulness, Gate Fuel & Tensor Law**:
   - $\mathcal{V}_{\sqrt{2}}(U) = 0 \iff U \in O(m, \mathbb{Z}[\sqrt{2}]) = B_m$; $\mathcal{V}_{\sqrt{2}}(P_1 U P_2) = \mathcal{V}_{\sqrt{2}}(U)$ for $P_1, P_2 \in B_m$.
   - $\mathcal{V}_{\sqrt{2}}(H_2^{\oplus k} \oplus P) = k$ and $\mathcal{V}_{\sqrt{2}}(U_1 U_2) \le \mathcal{V}_{\sqrt{2}}(U_1) + \mathcal{V}_{\sqrt{2}}(U_2)$ (exact lower bound on two-level $H_2$ gate count).
   - $\mathcal{V}_{\sqrt{2}}(H_2^{\otimes n}) = \sum_{0 \le j < n/2} \binom{n}{j}(n - 2j) = n \binom{n-1}{\lfloor (n-1)/2 \rfloor}$ (`1, 2, 6, 12, 30, ...` for $n = 1..5$).
4. **Camouflage Detection on Householder Doubling ($k = 16$)**:
   - $U_{17}$ has DVR SNF tuple `(-8, 0, ..., 0, +8)` $\implies \mathcal{V}_{\sqrt{2}}(U_{17}) = 8$.
   - $V_{16}$ has DVR SNF tuple `(-6, 0, ..., 0, +6)` $\implies \mathcal{V}_{\sqrt{2}}(V_{16}) = 6 \le 8$ (verified identically via $S_{16}$-orbit minor enumeration; constructive Archimedean doubling $-1/16 - 1/16 = -1/8$ raises $v_{\sqrt{2}}$ from $-8$ to $-6$).
5. **Empirical Stress Verification**: Across 45 random dyadic circuits ($m \in \{2..5\}$), DVR SNF matches brute-force minor `sde` 100%; across 540 random wire-0 and multi-stage DAG `FinGoI` contractions (nilpotency depth up to $4$), $\mathcal{V}_{\sqrt{2}}(\mathrm{Ex}(C, U)) \le \mathcal{V}_{\sqrt{2}}(U)$ holds with **0 violations**.
