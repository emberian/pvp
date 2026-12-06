# Blue-Team Feng–Liao–Yang Annihilator Attack vs. Laurent Artin–Schreier Forrelation & Basis-Free / Orbit-Invariant $\Psi_{\mathsf{BQP}}^{\mathrm{inv}}(U)$

**Executable implementation**: `src/pvp_core/artin_schreier_otoc.py`
**Verification suite**: `tests/test_artin_schreier_otoc.py`

---

## Executive Summary

Two adversarial probes on the two halves of `kloosterman_triple.py`:

1. **Probe 1 (Algebraic Immunity & Higher-Genus Artin–Schreier Forrelation)**:
   - **Sub-optimal AI of bare Kloosterman**: Feng–Liao–Yang / Nawaz–Gong–Gupta prove the upper bound
     $$\mathrm{AI}\!\left(h_{\mathrm{Kloos}}\right) \;\le\; \min_{a \cdot b \ge n}(a + b - 2) \;=\; \lceil 2\sqrt{n} \rceil - 2$$
     for the trace-inverse $h_{\mathrm{Kloos}}(z) = \mathrm{Tr}_{\mathbb{F}_{2^n}/\mathbb{F}_2}(z^{2^n-2})$. Exact $\mathbb{F}_2$ Reed–Muller annihilator computation shows equality for every $n = 5 \dots 12$; nothing is claimed beyond $n = 12$.
     It drops strictly below the Carlet–Feng ceiling $\lceil n/2 \rceil$ at **$n = 9$** ($\mathrm{AI} = 4 < 5$, $\dim \operatorname{Ann}_4 = 3$), **$n = 11$ (prime!)** ($\mathrm{AI} = 5 < 6$, $\dim \operatorname{Ann}_5 = 33$), and **$n = 12$** ($\mathrm{AI} = 5 < 6$, $\dim \operatorname{Ann}_5 = 7$). Moreover, because $\mathrm{AI}$ and every $\dim \operatorname{Ann}_d$ are exact $GL(n, \mathbb{F}_2)$-affine invariants, dense affine obfuscation cannot hide this annihilator subspace, and bare $\mathrm{Tr}(a z^{-1})$ has $0$ bits of key entropy mod $GL(n, \mathbb{F}_2)$ (at most $n$ bits with a linear shift).
   - **Laurent Artin–Schreier curves: optimal AI, $\Theta(k n)$ key entropy, Gaussian-looking Forrelation** (a Boolean-function design observation):
     Upgrading to Laurent polynomials $L(z) = \sum_{j=1}^k a_j z^{-(2j-1)} + \sum_{j=1}^k c_j z^{2j-1}$ over $\mathbb{F}_{2^n}$ pairs $f(z) = (-1)^{\mathrm{Tr}(L(z))}$ with smooth projective Artin–Schreier curves $C_{L,b} : w^2 + w = L(z) + b z$ of Hasse–Arf genus $g = 2k - 1$ (symmetric $k=2 \Rightarrow g=3$, $k=3 \Rightarrow g=5$) or $g = 2$ (asymmetric $m_0=3, m_\infty=1$). Its Walsh transform satisfies the exact curve-counting identity
     $$W_L(b) \;=\; \#\widetilde{C}_{L, b}(\mathbb{F}_{2^n}) - 2^n$$
     (computable in deterministic $\widetilde{O}(g^5 n^3) = \mathrm{poly}(n)$ via Denef–Vercauteren / Lauder–Wan $2$-adic Monsky–Washnitzer cohomology). Across $n = 5 \dots 14$, Laurent Artin–Schreier pairs achieve:
     - **Optimal Algebraic Immunity $\mathrm{AI} = \lceil n/2 \rceil$** at every tested $n = 5, \dots, 12$ (no annihilators below $\lceil n/2 \rceil$, once balanced via a linear shift $c_1$ satisfying $\#\widetilde{C}_{L,c_1}(\mathbb{F}_{2^n}) = 2^n$ on odd $n$),
     - **Gaussian-looking Forrelation** $\Phi_{f, g} \approx \sqrt{2/\pi} \approx 0.797885$ with 4th moment $\mathbb{E}[X^4] \approx 3$ (vs. $g=1$ Sato–Tate $\frac{8}{3\pi} \approx 0.848826$ and $\mathbb{E}[X^4] \approx 2$; $g=2$ near the $\mathrm{USp}(4)$ value $\approx 0.790$, $g=3,5$ near $\mathrm{USp}(6)/\mathrm{USp}(10) \approx 0.798$). These are numerical observations; $\mathrm{USp}(2g)$ monodromy for these characteristic-2 families is a heuristic, not proved here. $\Phi \approx 0.80$ meets the Aaronson–Ambainis YES threshold $\Phi \ge 3/5$,
     - **Exhaustively zero flat 2-planes** ($0 / \binom{2^n-1}{2}$ at $n=6, 7, 8$) and $(2k - 1)n - \log_2 n = \Theta(k n)$ bits of key entropy. The fixed-shift NO instances in Table 3 do not in general meet the AA NO threshold $|\Phi| \le 1/100$; use `random_permutation_no_instance` from `kloosterman_triple.py` for valid NO instances.
     - **Classically estimable**: because $W_L(b)$ is a point count and Hasse–Weil gives $|W_L(b)| \le 2g \cdot 2^{n/2}$, the sampling estimator $\Phi = \mathbb{E}_y[W_L(y)\, g(y) / 2^{n/2}]$ decides the unmasked AA promise with $O(g^2/\varepsilon^2)$ point counts (Hoeffding), exactly as `estimate_forrelation_via_point_counting` does for $g = 1$. Optimal AI does not change this; any hardness would have to come from a hidden basis / wire isomorphism, which is not implemented.
   - **Carlet–Feng contrast**: The Carlet–Feng indicator achieves optimal $\mathrm{AI} = \lceil n/2 \rceil$, zero flat 2-planes, and $\Phi_{f, \mathrm{sgn}(\hat{f})} > 0.81$. Its natural $C_f$ needs discrete log in $\mathbb{F}_{2^n}^\times$, which is quasi-polynomial classically (in characteristic 2), and no efficient formula for $C_g = \mathrm{sgn}(\hat{f})$ (an incomplete character sum) is known. That it has no polynomial-size circuit is unproven.

2. **Probe 2 (Basis-Free / Orbit-Invariant $\Psi_{\mathsf{BQP}}^{\mathrm{inv}}(U)$ & OTOC / Voiculescu Cumulants)**:
   - **Spoofing counterexamples defeat naive $\Psi_{\mathsf{BQP}}$**:
     - `U_spoof_masa = H^{\otimes 3} @ Toffoli @ H^{\otimes 3}` (and mixed local-Clifford `(H \otimes S \otimes HS) Toffoli (...)`) achieves $\Psi_{\mathrm{raw}} = \mathbf{0.9629}$ despite being a classical $X$-basis MASA permutation.
     - `U_spoof_perm_match = P_{(0,2,1)} U_{\mathrm{match},1\mathrm{D}} P_{(0,2,1)}^\dagger` achieves $\Psi_{\mathrm{raw}} = \mathbf{1.0013}$ ($\mathbf{1.1263}$ on 4 qubits) despite being a wire-relabeled 1D matchgate.
   - **Orbit-minimized $\Psi_{\mathsf{BQP}}^{\mathrm{inv}}(U) = \mathrm{Br}_{\mathrm{inv}}(U) \cdot M_2(U) \cdot \mathrm{Mj}_{\mathrm{inv}}(U)$ removes these two disguises**:
     - Using $|\mathrm{Cl}_1 / \mathrm{Mon}_1| = 3$ (the three stabilizer eigenbases $\{Z, X, Y\}$ represented by $\{I, H, H S^\dagger\}$), exact minimization over all $24^{2n}$ bilateral local Cliffords $\mathrm{Cl}_1^{\otimes n} \times \mathrm{Cl}_1^{\otimes n}$ reduces to $3^n \times 3^n$ coset frames, collapsing `U_spoof_masa` and `U_spoof_masa_mixed` to exact `0.0000`.
     - Minimizing Majorana leakage over all $n!$ wire orderings $\pi \in S_n$ collapses permuted 1D matchgates (3q and 4q) to exact `0.0000`, while 2D matchgate triangles (3q: pure degree-3 4-fermion leakage $W_3 = 0.596$, $W_{\mathrm{even}} = 0$) and $2 \times 2$ matchgate grids (4q: pure degree-5 6-Majorana leakage $W_5 = 0.714$, $W_{\mathrm{even}} = 0$) stay strictly $> 0$.
     - **It is not sound on product circuits**: raw $\Psi$ is already positive on $T \otimes H$ (`0.043`) and $H \otimes H \otimes T$ (`0.346`), and the 3-factor $\Psi^{\mathrm{inv}}$ scores `2.5534` on $(T H T)^{\otimes 3}$ ($\mathrm{Br}_{\mathrm{inv}} = 1.2304$, $M_2 = 2.4902$, $\mathrm{Mj}_{\mathrm{inv}} = 0.8333$) and `0.3603` on the generic Euler product $(R_z(0.3) R_y(0.7) R_z(1.1))^{\otimes 3}$, all zero-entanglement circuits. ($(H T H)^{\otimes 3}$ scores `0`, since $HTH$ is diagonal in the $X$ basis.) A 4th factor, the least single-qubit-vs-rest operator Schmidt entropy, removes these (§2.3); the result is a necessary-condition filter, not a simulability witness.
     - **Cross-probe observation**: $\Psi_{\mathsf{BQP}}^{\mathrm{inv}}$ exposed a local-Clifford dequantization of the **composite $n=4$** Kloosterman Forrelation unitary ($(I \otimes I \otimes H \otimes H)\, U_{\mathrm{Forr}}^{(4)}\, (H \otimes H \otimes I \otimes I) \in \mathrm{Mon}_{16} \Rightarrow \mathrm{Br}_{\mathrm{inv}} = 0.0000$, due to the $\mathbb{F}_{2^2}$ subfield), while the **prime $n=5$** instance keeps $\mathrm{Br}_{\mathrm{inv}} = 1.5000 > 0$ over all $3^5 \times 3^5 = 59{,}049$ local Clifford frames.
   - **Exact OTOC & Voiculescu 4th-cumulant theorems**:
     - Uniform all-Pauli 4-point OTOC average is identically $\frac{1}{4^n}$ for **every** unitary $U$ (Pauli-twirl constant).
     - Its **second moment** (8-point OTOC) equals $2^{-M_2(U)}$ identically: $\Delta_{\mathrm{OTOC}}^{(4)}(U) = 1 - \mathbb{E}_{P,Q}[O_U(P,Q)^2] = 1 - 2^{-M_2(U)}$ (verified to $< 10^{-12}$).
     - Voiculescu's mixed 4th free cumulant $\kappa_4(U P U^\dagger, Q, U P U^\dagger, Q) = O_U(P, Q) - 2 T_{P, Q}(U)$ has zero deficit on Cliffords ($\Delta_{\kappa_4} = 0$), while the $U(2)^{\otimes n} \times U(2)^{\otimes n} \times S_n$-invariant local OTOC and bipartite operator entanglement are largest in this zoo on deep Cliffords (`loc = 1.333`, `opE = 0.750`) and high on 1D matchgates (`loc = 0.892`), so none of these OTOC scalars by itself separates the islands from the rest.

---

## Probe 1: Exact Algebraic Immunity, Feng–Liao–Yang Attack & Laurent Artin–Schreier Curves

### 1.1 Exact Algebraic Immunity & Analytic Feng–Liao–Yang Annihilators

For $h: \mathbb{F}_2^n \to \mathbb{F}_2$, the degree-$\le d$ annihilator subspace $\operatorname{Ann}_d(h) = \{q : \deg(q) \le d,\, q \cdot h \equiv 0\}$ is the $\mathbb{F}_2$-nullspace of the Reed–Muller evaluation matrix $E_d(\operatorname{supp}(h))$ of size $|\operatorname{supp}(h)| \times M(n, d)$, where $M(n, d) = \sum_{j=0}^{d} \binom{n}{j}$. Because every invertible affine change $x \mapsto Lx \oplus c$ ($L \in GL(n, \mathbb{F}_2)$) maps $\mathrm{RM}(d, n)$ bijectively onto itself, both $\mathrm{AI}(h)$ and every $\dim \operatorname{Ann}_d(h)$ are exact $GL(n, \mathbb{F}_2)$-affine invariants (verified explicitly against random dense $L \in GL(n, \mathbb{F}_2)$ in `test_gl_n_affine_invariance_of_algebraic_immunity`).

For bare Kloosterman $h_{\mathrm{Kloos}}(z) = \mathrm{Tr}(z^{2^n - 2}) = \sum_{j=0}^{n-1} z^{2^n - 1 - 2^j}$, the Feng–Liao–Yang construction of a low-degree annihilator (giving the upper bound) goes as follows. Pick positive integers $(a, b)$ with $ab \ge n$ minimizing $a + b - 2 = \lceil 2\sqrt{n} \rceil - 2$, and choose an exponent $e$ of binary weight $a$ whose $1$-bits on $\mathbb{Z}_n$ have all cyclic gaps $\le b$. Subtracting $2^j \pmod{2^n - 1}$ borrows across at most $b - 1$ zero bits, raising weight by at most $b - 2$. Hence
$$q_1(z) = \mathrm{Tr}(c z^e) \quad (\deg = a), \qquad q(z) = q_1(z) \cdot \big(1 \oplus h_{\mathrm{Kloos}}(z)\big) \quad (\deg \le a + b - 2)$$
satisfies $q \cdot h_{\mathrm{Kloos}} \equiv 0$ identically. At $n = 9$ ($a=3, b=3$, $e = 2^0 + 2^3 + 2^6 = 73$), $z^{73} \in \mathbb{F}_{2^3}$ yields the exact 3-dimensional annihilator space at degree $4 < 5$. At $n = 12$ ($a=3, b=4$ and $a=4, b=3$), the two cyclic patterns $\{0,4,8\}$ (period 4) and $\{0,3,6,9\}$ (period 3) yield $4 + 3 = 7$ exact degree-$5 < 6$ annihilators.

**Balance necessity on odd $n$**: On odd $n$, $M(n, \frac{n-1}{2}) = 2^{n-1}$ exactly. Any unbalanced Boolean function $h$ has either $|\operatorname{supp}(h)| < 2^{n-1}$ or $|\operatorname{supp}(1 \oplus h)| < 2^{n-1}$, forcing a trivial degree-$\frac{n-1}{2}$ annihilator by column-rank deficiency. For a Laurent polynomial $L(z)$, adding a linear shift $c_1 z$ at a zero of the Walsh transform ($W_L(c_1) = 0 \iff \#\widetilde{C}_{L, c_1}(\mathbb{F}_{2^n}) = 2^n$; such shifts were found by search at every tested $n$, and equidistribution heuristics predict $\Theta(2^{n/2})$ of them) balances $h_{L, c_1}(z) = \mathrm{Tr}(L(z) + c_1 z)$ without altering the Walsh spectrum or genus, giving optimal $\mathrm{AI} = \lceil n/2 \rceil$ at every tested $n = 5 \dots 12$.

### Table 1: Exact Algebraic Immunity $\mathrm{AI}(h)$ & Annihilator Dimensions ($n = 5 \dots 12$)

`AS_g3` uses $k=2$ symmetric $L(z) = z^{-1} + 3 z^{-3} + c_1 z + 5 z^3$ (genus $3$); `AS_g5` uses $k=3$ symmetric $L(z) = z^{-1} + 3 z^{-3} + 5 z^{-5} + c_1 z + 7 z^3 + 11 z^5$ (genus $5$). Annihilator dimensions are reported as $(\dim \operatorname{Ann}_d(h), \dim \operatorname{Ann}_d(1 \oplus h))$.

| $n$ | Opt $\lceil n/2 \rceil$ | FLY upper bound $\lceil 2\sqrt{n} \rceil - 2$ | Bare Kloosterman $\mathrm{AI}$ | Kloos $\dim \operatorname{Ann}_{\mathrm{opt}-1}$ | Kloos $\dim \operatorname{Ann}_{\mathrm{opt}}$ | FLY Witness $e$ ($\deg$) | Balanced `AS_g3` $\mathrm{AI}$ ($c_1$) | `AS_g3` $\dim \operatorname{Ann}_{\mathrm{opt}-1}$ | Balanced `AS_g5` $\mathrm{AI}$ ($c_1$) | `AS_g5` $\dim \operatorname{Ann}_{\mathrm{opt}-1}$ | Carlet–Feng $\mathrm{AI}$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 5 | 3 | 3 | 3 | (0, 0) | (10, 10) | 9 (3) | **3** ($c_1=0$) | (0, 0) | **3** ($c_1=0$) | (0, 0) | 3 |
| 6 | 3 | 3 | 3 | (0, 0) | (10, 10) | 9 (3) | **3** ($c_1=16$) | (0, 0) | **3** ($c_1=33$) | (0, 0) | 3 |
| 7 | 4 | 4 | 4 | (0, 0) | (35, 35) | 17 (4) | **4** ($c_1=11$) | (0, 0) | **4** ($c_1=8$) | (0, 0) | 4 |
| 8 | 4 | 4 | 4 | (0, 0) | (35, 35) | 17 (4) | **4** ($c_1=67$) | (0, 0) | **4** ($c_1=109$) | (0, 0) | 4 |
| **9** | **5** | **4** | **4 (DROP!)** | **(3, 3)** | (126, 126) | **73 (4)** | **5** ($c_1=420$) | **(0, 0)** | **5** ($c_1=411$) | **(0, 0)** | 5 |
| 10 | 5 | 5 | 5 | (0, 0) | (126, 126) | 33 (5) | **5** ($c_1=874$) | (0, 0) | **5** ($c_1=290$) | (0, 0) | 5 |
| **11** | **6** | **5** | **5 (DROP!)** | **(33, 33)** | (462, 462) | **273 (5)** | **6** ($c_1=1660$) | **(0, 0)** | **6** ($c_1=1625$) | **(0, 0)** | 6 (thm) |
| **12** | **6** | **5** | **5 (DROP!)** | **(7, 7)** | (469, 469) | **273 (5)** | **6** ($c_1=1945$) | **(0, 0)** | **6** ($c_1=130$) | **(0, 0)** | 6 (thm) |

---

### 1.2 Artin–Schreier Curve Point-Counting, Classical Estimability & Gaussian Moments vs. Sato–Tate

For $L(z) = \sum_{j=1}^k a_j z^{-(2j-1)} + \sum_{j=1}^m c_j z^{2j-1}$ with highest odd pole orders $m_0$ at $z=0$ and $m_\infty$ at $z=\infty$, the smooth projective normalization $\widetilde{C}_{L,b}$ of $w^2 + w = L(z) + b z$ over $\mathbb{F}_{2^n}$ has Hasse–Arf genus
$$g \;=\; \frac{(m_0 + 1)\mathbf{1}_{m_0 > 0} + (m_\infty + 1)\mathbf{1}_{m_\infty > 0}}{2} - 1,$$
and whenever $m_0 > 0$ and $m_\infty > 0$ (which holds for **all** $b \in \mathbb{F}_{2^n}$ whenever $m \ge 2$ with $c_m \neq 0$, and for all $b \neq c_1$ when $m = 1$), both $z = 0$ and $z = \infty$ are totally ramified ($1 + 1 = 2$ rational places). By Hilbert's Theorem 90,
$$\#\widetilde{C}_{L,b}(\mathbb{F}_{2^n}) \;=\; 2 + \sum_{z \in \mathbb{F}_{2^n}^\times} \left(1 + (-1)^{\mathrm{Tr}(L(z) + b z)}\right) \;=\; 2^n + W_L(b)$$
(exhaustively verified across all $b \in \mathbb{F}_{2^5}, \mathbb{F}_{2^6}$ for $g = 2, 3, 5$). Setting $g(y) = \mathrm{sgn}(\#\widetilde{C}_{L, T^{-1} y}(\mathbb{F}_{2^n}) - 2^n)$ yields a white-box poly-size circuit pair via Denef–Vercauteren / Lauder–Wan $2$-adic Monsky–Washnitzer cohomology in $\widetilde{O}(g^5 n^3)$ gates. The same point counter evaluates $W_L(y)$ at any sampled $y$, with $|W_L(y)| \le 2g\, 2^{n/2}$ (Hasse–Weil), so $\Phi_{f,g} = \mathbb{E}_y[W_L(y) g(y)/2^{n/2}]$ is estimated to $\pm\varepsilon$ from $O(g^2/\varepsilon^2)$ samples: the unmasked pair is in $\mathsf{BPP}$.

If, as $b$ varies in $\mathbb{F}_{2^n}$, these families have $\mathrm{USp}(2g)$ monodromy (a Katz–Sarnak-type heuristic, not proved for these characteristic-2 families), the normalized Walsh values $X_b = W_L(b)/\sqrt{2^n}$ follow the trace distribution of Haar-random matrices in $\mathrm{USp}(2g)$. The Table 3 moments are consistent with that:

### Table 2: Weyl-Measure $\mathrm{USp}(2g)$ Theoretical Reference Moments

| Monodromy Group | Genus $g$ | $\mathbb{E}[\lvert\mathrm{Tr}(A)\rvert]$ (Asymptotic $\Phi_{f,g}$) | $\mathbb{E}[\mathrm{Tr}(A)^2]$ | $\mathbb{E}[\mathrm{Tr}(A)^4]$ | Regime |
|---|---:|---:|---:|---:|---|
| $\mathrm{USp}(2) = \mathrm{SU}(2)$ | 1 | $8/(3\pi) = \mathbf{0.848826}$ | 1.0000 | **2.0000** | Sato–Tate semicircle (bare Kloosterman) |
| $\mathrm{USp}(4)$ | 2 | **0.7894 – 0.7906** | 1.0000 | **3.0000** | Asymmetric Laurent $k=2$ ($m_0=3, m_\infty=1$) |
| $\mathrm{USp}(6)$ | 3 | **0.7989** | 1.0000 | **3.0000** | Symmetric Laurent $k=2$ ($m_0=3, m_\infty=3$) |
| $\mathrm{USp}(10)$ | 5 | **0.7989** | 1.0000 | **3.0000** | Symmetric Laurent $k=3$ ($m_0=5, m_\infty=5$) |
| $\mathcal{N}(0, 1)$ limit | $g \to \infty$ | $\sqrt{2/\pi} = \mathbf{0.797885}$ | 1.0000 | **3.0000** | Gaussian limit |

### Table 3: Forrelation Convergence, 4th Moment, Flat 2-Planes & Gowers $U^3$ ($n = 6 \dots 14$)

$\Phi_{\mathrm{NO}}$ is the fixed shift $b \oplus 1$. It meets the Aaronson–Ambainis NO condition $|\Phi| \le 1/100$ only in some rows (e.g. not `Kloos` at $n = 7, 8, 10, 12$); valid NO instances come from `random_permutation_no_instance`.

| $n$ | Family | Genus $g$ | $\Phi_{\mathrm{YES}}$ | $\Phi_{\mathrm{NO}}$ ($\delta=1$) | $\mathbb{E}[X^4]$ | $\max \lvert X \rvert$ | Distinct $\lvert W \rvert$ | Flat 2-Planes | Gowers $U^3$ |
|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 6 | `Kloos` | 1 | 0.812500 | -0.156250 | 2.1250 | 2.000 | 5 | 0 / 1,953 | 0.7427 |
| 6 | `AS_g2` | 2 | 0.781250 | +0.000000 | 2.9688 | 2.500 | 6 | 0 / 1,953 | 0.7501 |
| 6 | `AS_g3` | 3 | 0.781250 | +0.125000 | 2.7812 | 2.500 | 6 | 0 / 1,953 | 0.7501 |
| 6 | `AS_g5` | 5 | 0.781250 | -0.031250 | 2.8750 | 2.500 | 6 | 0 / 1,953 | 0.7525 |
| 7 | `Kloos` | 1 | 0.839689 | +0.165728 | 2.0000 | 1.768 | 6 | 0 / 8,001 | 0.6824 |
| 7 | `AS_g2` | 2 | 0.784447 | -0.011049 | 2.9375 | 2.828 | 9 | 0 / 8,001 | 0.6960 |
| 7 | `AS_g3` | 3 | 0.834165 | +0.027621 | 2.3281 | 2.121 | 7 | 0 / 8,001 | 0.6960 |
| 7 | `AS_g5` | 5 | 0.784447 | +0.044194 | 3.1953 | 3.182 | 9 | 0 / 8,001 | 0.6952 |
| 8 | `Kloos` | 1 | 0.843750 | +0.125000 | 2.0312 | 2.000 | 9 | 0 / 32,385 | 0.6256 |
| 8 | `AS_g2` | 2 | 0.794922 | -0.025391 | 2.7402 | 3.000 | 11 | 0 / 32,385 | 0.6361 |
| 8 | `AS_g3` | 3 | 0.802734 | +0.025391 | 2.7168 | 2.750 | 11 | 0 / 32,385 | 0.6361 |
| 8 | `AS_g5` | 5 | 0.792969 | +0.003906 | 2.8516 | 3.000 | 12 | 0 / 32,385 | 0.6377 |
| 10 | `Kloos` | 1 | 0.845215 | +0.053223 | 2.0078 | 2.000 | 17 | — | 0.5141 |
| 10 | `AS_g2` | 2 | 0.792480 | +0.011230 | 3.0874 | 3.250 | 27 | — | 0.5268 |
| 10 | `AS_g3` | 3 | 0.797607 | +0.004639 | 2.9343 | 3.125 | 26 | — | 0.5268 |
| 10 | `AS_g5` | 5 | 0.800537 | +0.055420 | 2.8369 | 3.000 | 24 | — | 0.5249 |
| 12 | `Kloos` | 1 | **0.848999** | +0.012451 | **2.0020** | 2.000 | 33 | — | 0.4323 |
| 12 | `AS_g2` | 2 | **0.790100** | +0.000732 | **3.0175** | 3.188 | 52 | — | 0.4424 |
| 12 | `AS_g3` | 3 | **0.796814** | -0.004395 | **3.0814** | 4.125 | 57 | — | 0.4424 |
| 12 | `AS_g5` | 5 | **0.796234** | -0.006256 | **2.9564** | 3.938 | 55 | — | 0.4423 |
| 14 | `Kloos` | 1 | **0.848259** | -0.000092 | **2.0005** | 2.000 | — | — | — |
| 14 | `AS_g2` | 2 | **0.790825** | +0.010719 | **2.9774** | 3.438 | — | — | — |
| 14 | `AS_g3` | 3 | **0.798283** | -0.007664 | **3.0339** | 4.125 | — | — | — |
| 14 | `AS_g5` | 5 | **0.796059** | +0.006752 | **2.9859** | 3.750 | — | — | — |

### 1.3 Carlet–Feng Optimal-AI Benchmark

| $n$ | $\mathrm{AI}(h_{\mathrm{CF}})$ | $\Phi_{f, \mathrm{sgn}(\hat{f})}$ | $\mathbb{E}[X^4]$ | $\max \lvert X \rvert$ | Flat 2-Planes | Known Poly-Size $(C_f, C_g)$? |
|---:|---:|---:|---:|---:|---:|---|
| 5 | 3 (opt) | 0.839689 | 2.0000 | 2.121 | 0 / 465 | Not known |
| 6 | 3 (opt) | 0.843750 | 2.0312 | 2.000 | 0 / 1,953 | Not known |
| 7 | 4 (opt) | 0.883883 | 1.7891 | 1.768 | 0 / 8,001 | Not known |
| 8 | 4 (opt) | 0.876953 | 1.8145 | 2.000 | 0 / 32,385 | Not known |
| 9 | 5 (opt) | 0.881812 | 1.9121 | 2.121 | — | Not known |
| 10 | 5 (opt) | 0.810059 | 2.2455 | 2.125 | — | Not known |

**Cryptanalytic Comparison** (a poly-size $C_g$ also means the unmasked pair is classically estimable, last column):

| Family | $\mathrm{AI}(h)$ | Key Entropy mod $GL(n,\mathbb{F}_2)$ | $\Phi_{\mathrm{YES}}$ (numerical) | Poly-Size $C_f$? | Poly-Size $C_g = \mathrm{sgn}(\hat{f})$? | Unmasked $\Phi$ in `BPP`? |
|---|---|---|---|---|---|---|
| Bare Kloosterman ($g=1$) | $\lceil 2\sqrt{n}\rceil - 2$ (**sub-optimal**) | $0$ bits (or $\le n$ w/ linear shift) | $8/(3\pi) \approx 0.8488$ | Yes ($O(n^2)$) | Yes (Schoof / Satoh) | Yes (point-counting sampler) |
| Carlet–Feng | $\lceil n/2 \rceil$ (optimal) | $O(n)$ (choice of $\alpha$) | $> 0.81$ | Not known (DLOG in $\mathbb{F}_{2^n}^\times$, quasi-poly classically) | Not known (incomplete char sum) | — |
| **Laurent Artin–Schreier ($g \ge 3$)** | **$\lceil n/2 \rceil$ (optimal)** | **$(2k-1)n - \log_2 n = \Theta(kn)$** | **$\approx \sqrt{2/\pi} \approx 0.7979$** | **Yes ($O(k n^2)$)** | **Yes ($\widetilde{O}(g^5 n^3)$ Monsky–Washnitzer)** | Yes (point-counting sampler) |

---

## Probe 2: Basis-Free / Orbit-Invariant $\Psi_{\mathsf{BQP}}^{\mathrm{inv}}(U)$ & OTOC Cumulants

### 2.1 Construction of $\Psi_{\mathsf{BQP}}^{\mathrm{inv}}(U)$

Define the orbit-minimized triple-island functional:
$$\Psi_{\mathsf{BQP}}^{\mathrm{inv}}(U) \;=\; \mathrm{Br}_{\mathrm{inv}}(U) \cdot M_2(U) \cdot \mathrm{Mj}_{\mathrm{inv}}(U),$$
where:
1. **Exact Bilateral Local-Clifford Branching Infimum**:
   $$\mathrm{Br}_{\mathrm{inv}}(U) \;=\; \min_{C_L, C_R \in \mathrm{Cl}_1^{\otimes n}} \big(\|C_L U C_R\|_{\infty\to\infty} - 1\big) \;=\; \min_{B_L, B_R \in \{I, H, H S^\dagger\}^{\otimes n}} \big(\|B_L U B_R^\dagger\|_{\infty\to\infty} - 1\big).$$
   Because monomial Cliffords $\mathrm{Mon}_1 = \langle X, S \rangle$ ($|\mathrm{Mon}_1| = 8$) preserve $\|\cdot\|_{\infty\to\infty}$ identically on both left and right, $|\mathrm{Cl}_1 / \mathrm{Mon}_1| = 24/8 = 3$ reduces the exact minimum over all $24^{2n}$ bilateral local Clifford pairs to only $3^n \times 3^n$ stabilizer-basis pairs ($729$ for $n=3$, $6{,}561$ for $n=4$, $59{,}049$ for $n=5$), with multi-start coordinate descent matching the exact global minimum for larger $n$.
2. **Channel Stabilizer Magic $M_2(U)$**: Already **exact bilateral $\mathrm{Cl}_n \times \mathrm{Cl}_n$ and $S_n$ invariant** identically.
3. **Permutation-Minimized Majorana Leakage & Graded Interaction Spectrum**:
   $$\mathrm{Mj}_{\mathrm{inv}}(U) \;=\; \min_{\pi \in S_n} \mathrm{MajoranaLeakage}(P_\pi U P_\pi^\dagger) \;=\; \min_{\pi \in S_n} \frac{1}{2n}\sum_{a=1}^{2n}\big(1 - \sigma_a(R^{(\pi)})^2\big),$$
   complemented by the exact Majorana degree-$k$ weight decomposition $W_k^{(\pi)}(U)$ ($\sum_{k=0}^{2n} W_k^{(\pi)} = 1$): $W_1$ is free-fermion Gaussian retention, $W_3$ is 4-fermion interaction weight ($c_a \to c_i c_j c_l$), $W_{\mathrm{odd} \ge 3}$ is total parity-conserving interacting fermion weight, and $W_{\mathrm{even}}$ measures fermion-parity violation.

### 2.2 Exact 4-Point OTOC & Voiculescu 4th-Cumulant Identities

Let $O_U(P, Q) = \frac{1}{2^n}\mathrm{Tr}(U P U^\dagger Q U P^\dagger U^\dagger Q^\dagger)$ for $P, Q \in \mathcal{P}_n$, and $T_{P, Q}(U) = |\frac{1}{2^n}\mathrm{Tr}(Q U P U^\dagger)|^2$. Three exact theorems govern OTOCs across the gate zoo:

1. **Pauli-Twirl Triviality of Uniform First Moment**: Since $\frac{1}{2^n}\sum_{Q \in \mathcal{P}_n} Q A Q^\dagger = \mathrm{Tr}(A)\, I$,
   $$\frac{1}{4^{2n}}\sum_{P, Q \in \mathcal{P}_n} O_U(P, Q) \;=\; \frac{1}{4^n} \quad \text{identically for every } U \in U(2^n).$$
2. **Exact 8-Point OTOC / Magic Equivalence**: Writing $U P U^\dagger = \sum_R c_{P,R} R$ gives $O_U(P, Q) = \sum_R T_{R, P}(U)\,\chi(R, Q)$. By Parseval over the symplectic characters $\chi(R, Q) \in \{\pm 1\}$,
   $$\Delta_{\mathrm{OTOC}}^{(4)}(U) \;:=\; 1 - \frac{1}{4^{2n}}\sum_{P, Q \in \mathcal{P}_n} O_U(P, Q)^2 \;=\; 1 - \frac{1}{4^n}\sum_{P, R} T_{R, P}(U)^2 \;=\; 1 - 2^{-M_2(U)}.$$
3. **Voiculescu Mixed 4th Free Cumulant**: For traceless unit-variance observables $X = U P U^\dagger$ and $Y = Q$ ($P, Q \neq I$), summing over non-crossing partitions $NC(4)$ gives
   $$\kappa_4(X, Y, X, Y) \;=\; \tau(X Y X Y) - 2\,\tau(X Y)^2 \;=\; O_U(P, Q) - 2\,T_{P, Q}(U).$$
   On every Clifford unitary, $\kappa_4^2 \equiv 1$ identically ($\Delta_{\kappa_4} := 1 - \mathbb{E}_{P,Q \neq I}[\kappa_4^2] = 0$), whereas chaotic unitaries drive $\kappa_4 \to 0$ ($\Delta_{\kappa_4} \to 1$).
4. **Continuous $U(2)^{\otimes n} \times U(2)^{\otimes n} \times S_n$ Scrambling Invariants**: Restricting to single-qubit pairs (`loc`: $1 - \mathbb{E}_{i\neq j, \alpha, \beta}[O_U(\sigma_i^\alpha, \sigma_j^\beta)]$) or nontrivial bipartitions (`opE`: mean over cuts $A|B$ of $1 - \mathrm{OTOC}_{A|B}(U)$) is invariant under **all** bilateral single-qubit unitaries and qubit permutations (verified to $< 10^{-11}$).

### Table 4: 3-Qubit Spoofing Counterexamples, $\Psi_{\mathsf{BQP}}^{\mathrm{inv}}(U)$ Orbit Minimization & OTOC Profiles

| Circuit (3 Qubits) | $\mathrm{Br}_{\mathrm{raw}} \to \mathrm{Br}_{\mathrm{inv}}$ | $M_2$ | $\mathrm{Mj}_{\mathrm{raw}} \to \mathrm{Mj}_{\mathrm{inv}}$ | $(W_1, W_3, W_{\mathrm{even}})$ | $\Psi_{\mathrm{raw}} \to \Psi_{\mathrm{inv}}$ | $\Delta_{\mathrm{OTOC}}^{(4)}$ | $\Delta_{\kappa_4}$ | $\mathrm{locOTOC}$ | $\mathrm{opEnt}$ |
|---|---:|---:|---:|---|---:|---:|---:|---:|---:|
| Classical Toffoli+CNOT+X | $0.000 \to \mathbf{0.000}$ | 1.541 | $0.875 \to 0.708$ | $(0.292, 0.333, 0.333)$ | $0.0000 \to \mathbf{0.0000}$ | 0.656 | 0.720 | 0.593 | 0.500 |
| **SPOOF 1: $H^{\otimes 3}\,\mathrm{Toffoli}\,H^{\otimes 3}$** | $1.000 \to \mathbf{0.000}$ | 1.541 | $0.625 \to 0.625$ | $(0.375, 0.250, 0.333)$ | **0.9629** $\to \mathbf{0.0000}$ | 0.656 | 0.720 | 0.444 | 0.375 |
| **SPOOF 1b: Mixed-$\mathrm{Cl}_1$ Toffoli** | $1.000 \to \mathbf{0.000}$ | 1.541 | $0.625 \to 0.625$ | $(0.375, 0.250, 0.333)$ | **0.9629** $\to \mathbf{0.0000}$ | 0.656 | 0.720 | 0.444 | 0.375 |
| Clifford $H^{\otimes 3} + \mathrm{CNOT}_{02}$ | $1.828 \to 0.000$ | **0.000** | $1.000 \to 0.833$ | $(0.167, 0.000, 0.667)$ | $0.0000 \to \mathbf{0.0000}$ | **0.000** | **0.000** | 0.296 | 0.333 |
| Clifford Deep $\mathrm{CZ}_{K_3} H^{\otimes 3} \mathrm{CZ}_{K_3} H^{\otimes 3}$ | $1.000 \to 0.414$ | **0.000** | $1.000 \to 1.000$ | $(0.000, 0.667, 0.000)$ | $0.0000 \to \mathbf{0.0000}$ | **0.000** | **0.000** | **1.333** | **0.750** |
| 1D Matchgate $(0,1,2)$ | $0.987 \to 0.692$ | 1.189 | $0.000 \to \mathbf{0.000}$ | $(1.000, 0.000, 0.000)$ | $0.0000 \to \mathbf{0.0000}$ | 0.561 | 0.558 | **0.892** | 0.605 |
| **SPOOF 2: Perm Match $(0,2,1)$** | $0.987 \to 0.692$ | 1.189 | $0.854 \to \mathbf{0.000}$ | $(1.000, 0.000, 0.000)$ | **1.0013** $\to \mathbf{0.0000}$ | 0.561 | 0.558 | **0.892** | 0.605 |
| **2D/Triangle Matchgate** | $0.842 \to \mathbf{0.842}$ | 1.709 | $0.653 \to \mathbf{0.653}$ | $(0.347, \mathbf{0.596}, \mathbf{0.000})$ | $0.9399 \to \mathbf{0.9399}$ | 0.694 | 0.699 | 0.836 | 0.633 |
| **BQP: $H^{\otimes 3}\,\mathrm{Toff}\,H^{\otimes 3}\,\mathrm{Toff}$** | $1.000 \to \mathbf{0.414}$ | 3.081 | $0.844 \to \mathbf{0.844}$ | $(0.156, 0.354, 0.417)$ | $2.5997 \to \mathbf{1.0768}$ | 0.882 | 0.935 | 0.833 | 0.609 |
| **BQP: $H^{\otimes 3}\,\mathrm{Toff}\,H^{\otimes 3}\,\mathrm{CNOT}\,\mathrm{Toff}$** | $1.000 \to \mathbf{0.414}$ | 3.081 | $0.938 \to \mathbf{0.854}$ | $(0.146, 0.292, 0.500)$ | $2.8886 \to \mathbf{1.0901}$ | 0.882 | 0.935 | 0.889 | 0.651 |
| Haar Random $U(8)$ | $1.700 \to \mathbf{1.549}$ | 3.984 | $0.950 \to \mathbf{0.851}$ | $(0.149, 0.252, 0.465)$ | $6.4330 \to \mathbf{5.2545}$ | 0.937 | 0.961 | 1.029 | 0.721 |

### Table 5: 4-Qubit Benchmark Zoo & Cross-Probe Composite $n=4$ vs. Prime $n=5$ Kloosterman Forrelation

| Circuit ($n = 4, 5$) | $\mathrm{Br}_{\mathrm{raw}} \to \mathrm{Br}_{\mathrm{inv}}$ (Best $L, R$) | $M_2$ | $\mathrm{Mj}_{\mathrm{raw}} \to \mathrm{Mj}_{\mathrm{inv}}$ (Best $\pi$) | $(W_1, W_{\mathrm{odd}\ge 3}, W_{\mathrm{even}})$ | $\Psi_{\mathrm{raw}} \to \Psi_{\mathrm{inv}}$ | $\Delta_{\mathrm{OTOC}}^{(4)}$ | $\mathrm{locOTOC}$ | $\mathrm{opEnt}$ |
|---|---:|---:|---:|---|---:|---:|---:|---:|
| 4q 1D Matchgate $(0,1,2,3)$ | $1.578 \to 1.041$ | 1.219 | $0.000 \to \mathbf{0.000}$ $(0,1,2,3)$ | $(1.000, 0.000, 0.000)$ | $0.0000 \to \mathbf{0.0000}$ | 0.570 | 0.643 | 0.657 |
| **4q Perm Match $(0,2,1,3)$** | $1.578 \to 1.041$ | 1.219 | $0.586 \to \mathbf{0.000}$ $(0,2,1,3)$ | $(1.000, 0.000, 0.000)$ | **1.1263** $\to \mathbf{0.0000}$ | 0.570 | 0.643 | 0.657 |
| **4q $2 \times 2$ Matchgate Grid** | $1.517 \to \mathbf{1.442}$ | 1.591 | $0.832 \to \mathbf{0.714}$ $(3,0,1,2)$ | $(0.286, \mathbf{0.714}, \mathbf{0.000})$ | $2.0064 \to \mathbf{1.6367}$ | 0.668 | 0.884 | 0.769 |
| 4q Deep Clifford $\mathrm{CZ}_{C_4} H^{\otimes 4} \mathrm{CZ}_{K_4} H^{\otimes 4}$ | $3.000 \to 0.414$ | **0.000** | $1.000 \to 1.000$ | $(0.000, 0.500, 0.500)$ | $0.0000 \to \mathbf{0.0000}$ | **0.000** | **1.185** | **0.786** |
| **4q Kloosterman Forr (composite $n=4$)** | $1.500 \to \mathbf{0.000}$ (`ZZXX`,`XXZZ`) | 3.081 | $0.984 \to 0.742$ | $(0.258, 0.320, 0.422)$ | **4.5495** $\to \mathbf{0.0000}$ | 0.882 | 0.722 | 0.721 |
| **5q Kloosterman Forr (PRIME $n=5$)** | $3.950 \to \mathbf{1.500}$ (exact / 59,049 frames) | $> 0$ | $> 0$ | — | $> 0$ | $> 0$ | — | — |

### 2.3 Product-Circuit Failure of $\Psi^{\mathrm{inv}}$ and the Entanglement Factor

$\Psi^{\mathrm{inv}}$ only removes local-Clifford and wire-relabeling disguises of the three islands. Tensor products of generic single-qubit gates are trivially simulable yet score high: $(T H T)^{\otimes 3}$ gives `2.5534` ($\mathrm{Br}_{\mathrm{inv}} = 1.2304$, $M_2 = 2.4902$, $\mathrm{Mj}_{\mathrm{inv}} = 0.8333$), the generic Euler product $(R_z(0.3) R_y(0.7) R_z(1.1))^{\otimes 3}$ gives `0.3603`, and a generic $g \otimes g \otimes g$ scored `1.535`, above the $H^{\otimes 3}\,\mathrm{Toff}\,H^{\otimes 3}\,\mathrm{Toff}$ value `1.077`. Even raw $\Psi$ is positive on $T \otimes H$ (`0.043`) and $H \otimes H \otimes T$ (`0.346`). ($(H T H)^{\otimes 3}$ is not a counterexample: $HTH$ is diagonal in the $X$ basis and scores `0`.)

`psi_bqp_inv_entangled(U, cuts="single")` and `psi_bqp_4factor(U, n_qubits, cuts)` multiply $\Psi^{\mathrm{inv}}$ by $\min_q S_{\mathrm{op}}^{(q)}(U)$, the least single-qubit-vs-rest operator Schmidt entropy in bits (calibration: CNOT `1`, SWAP `2`):

| Circuit | $\Psi^{\mathrm{inv}}$ | $\min_q S_{\mathrm{op}}^{(q)}$ | 4-factor |
|---|---:|---:|---:|
| $(T H T)^{\otimes 3}$ | 2.5534 | 0 | **0** |
| $(R_z(0.3) R_y(0.7) R_z(1.1))^{\otimes 3}$ | 0.3603 | 0 | **0** |
| Every classical island in Table 4 | 0 | 0 – 2.0000 | **0** |
| $H^{\otimes 3}\,\mathrm{Toff}\,H^{\otimes 3}\,\mathrm{Toff}$ | 1.0768 | 1.6226 | **1.7472** |
| $H^{\otimes 3}\,\mathrm{Toff}\,H^{\otimes 3}\,\mathrm{CNOT}\,\mathrm{Toff}$ | 1.0901 | 1.6226 | **1.7688** |
| 2D triangle matchgate | 0.9399 | 1.4519 | **1.3646** |
| Haar $U(8)$ (Table 4 sample) | 5.2545 | 1.8752 | **9.8534** |

Limits: $G \otimes G$ on disjoint 2-qubit pairs (random $G$) scores `15.2` with `cuts="single"` and `0` with `cuts="all"`; shallow / low-treewidth simulable circuits are entangled across every cut and still score $> 0$; a circuit with one idle qubit scores `0` whatever it does on the others. The 4-factor is a filter of necessary conditions, not a simulability witness.

### Structural Synthesis Across Both Probes

1. **Each factor of $\Psi_{\mathsf{BQP}}^{\mathrm{inv}}$ is needed to zero out one island**: Deep entangling Cliffords (`CZ_K3 H3 CZ_K3 H3` and `CZ_C4 H4 CZ_K4 H4`) have $\mathrm{Br}_{\mathrm{inv}} = \sqrt{2} - 1 > 0$, $\mathrm{Mj}_{\mathrm{inv}} = 1.0$, and **maximal** local/bipartite OTOC scrambling (`loc = 1.333`, `opE = 0.750`), vanishing *only* via $M_2 = 0$ ($\Delta_{\mathrm{OTOC}}^{(4)} = \Delta_{\kappa_4} = 0$). Conversely, 1D matchgates saturate high OTOC scrambling (`loc = 0.892`) and non-zero magic ($M_2 = 1.189$), vanishing *only* via $\mathrm{Mj}_{\mathrm{inv}} = 0$; and $X$-basis Toffolis have high magic ($M_2 = 1.541$) and Majorana leakage ($0.625$), vanishing *only* via $\mathrm{Br}_{\mathrm{inv}} = 0$.
2. **Physics of 2D matchgate non-Gaussianity**: Both the 3q triangle and 4q $2 \times 2$ cycle strictly conserve fermion parity ($W_{\mathrm{even}} = 0.000$). The 3q closing edge $(0, 2)$ spans 1 intermediate wire ($Z_1 = -i c_2 c_3$), producing pure 4-fermion (degree-3) leakage ($W_3 = 0.596$); the 4q closing edge $(2, 3)$ in ordering $(3,0,1,2)$ spans 2 intermediate wires ($Z_0 Z_1$), producing pure 6-Majorana (degree-5) leakage ($W_5 = 0.714$).
3. **Two distinct weaknesses of bare Kloosterman**: Probe 1 found the Feng–Liao–Yang annihilator drop at $n = 9, 11, 12$ (including prime $n = 11$, so it is not a subfield effect), which balanced genus-$g \ge 3$ Laurent Artin–Schreier pairs avoid at the tested $n$. Probe 2 found that the composite $n = 4$ Forrelation unitary becomes an exact monomial matrix under $(I \otimes I \otimes H \otimes H) U (H \otimes H \otimes I \otimes I)$, consistent with the $\mathbb{F}_{2^2}$ subfield, whereas the prime $n = 5$ unitary keeps $\mathrm{Br}_{\mathrm{inv}} = 1.5000$ over all $59{,}049$ bilateral local Clifford frames. Neither affects the classical point-counting estimator, which decides the unmasked promise at every $n$.
