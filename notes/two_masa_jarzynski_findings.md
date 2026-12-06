# Global-Clifford Two-MASA Normalizer Defect, Real-Dyadic Synthetic-Flux Cooperon, Growing-Genus Artin–Schreier Curves, & Jarzynski–Crooks Query Duality

**Implementation & Verification**: `src/pvp_core/two_masa_jarzynski.py` and `tests/test_two_masa_jarzynski.py` (all 8 test groups PASS in `~4.1s` via `PYTHONPATH=src python3 tests/test_two_masa_jarzynski.py`).

---

## 1. Probe 1: Defeating Global-Clifford Spoofs via the $O(4^n)$-Scale Stabilizer-MASA Normalizer Defect $\Omega_{\mathrm{MASA}}(U)$

### 1.1 The Global-Clifford Spoof Obstruction
In `kloosterman_triple.py`, the Triple-Island functional $\Psi_{\mathsf{BQP}}(U) = \mathrm{Branching}(U) \cdot M_2(U) \cdot \mathrm{MajoranaLeakage}(U)$ vanishes on computational-basis reversible circuits, Cliffords, and 1D matchgates. However, an adversary can construct a **100% classically `P`-simulable** unitary of the single-MASA monomial form
$$U = C_1 \, D \, P \, C_2, \qquad C_1, C_2 \in \mathcal{C}_n,\quad D \in U(1)^{2^n} \text{ diagonal},\quad P \in S_{2^n},$$
which merely transports one rotated stabilizer Cartan MASA $\mathcal{A}_{C_2} = C_2^\dagger \mathcal{Z}_n C_2$ onto another $\mathcal{A}_{C_1} = C_1 \mathcal{Z}_n C_1^\dagger$ (trackable in $O(n^2)$ stabilizer-frame updates plus classical evaluation of $P$). When $C_1, C_2$ are global entangling $n$-qubit Cliffords (CNOT staircases + Hadamards + $S$ / cluster graph states), $U$ fools:
1. Naive computational branching ($\|U\|_{\infty\to\infty} - 1 > 0$),
2. **Exact exhaustive local 1-qubit Clifford minimization** $\min_{L_1, L_2 \in \mathrm{Cl}_1^{\otimes n}} (\|L_1 U L_2\|_{\infty\to\infty} - 1) > 0$ (computed exactly over all $24^{2n}$ local Clifford pairs via the $3^n \times 3^n$ coset reduction $\mathrm{Mon}_1 \backslash \mathrm{Cl}_1 = \{I, H, H S^\dagger\}$),
3. Stabilizer Rényi-2 magic ($M_2(U) = M_2(DP) > 0$) and Majorana non-Gaussianity ($\mathrm{MajoranaLeakage}(U) > 0$).

> **Proposition 1.1 (3-Qubit Stabilizer-Support Surprise).** For a *single* 3-qubit Toffoli gate conjugated symmetrically as $U = C \cdot \mathrm{Toffoli} \cdot C^\dagger$ ($C \in \mathcal{C}_3$), exhaustive local 1-qubit Clifford minimization always yields $\min_{L_1, L_2 \in \mathrm{Cl}_1^{\otimes 3}} (\|L_1 U L_2\|_{\infty\to\infty} - 1) = 0$.
> *Proof.* Since $\mathrm{Toffoli} = H_2(I - 2|111\rangle\langle 111|)H_2$, $U = I - 2|\psi\rangle\langle\psi|$ for the 3-qubit stabilizer state $|\psi\rangle = C H_2 |111\rangle$. Every 3-qubit stabilizer state is locally Clifford-equivalent to $|000\rangle$, $|0\rangle\otimes|\Phi^+\rangle$, or $|\mathrm{GHZ}\rangle = \frac{1}{\sqrt{2}}(|000\rangle + |111\rangle)$, each having computational-basis support size $\le 2$; hence $I - 2|\psi\rangle\langle\psi|$ reduces under $\mathrm{Cl}_1^{\otimes 3}$ to a signed permutation. $\square$

This LC escape disappears immediately for: (i) asymmetric $C_1 \cdot \mathrm{Toffoli} \cdot C_2^\dagger$ at $n = 3$, (ii) symmetric 2-Toffoli $C \cdot (\mathrm{Toffoli}_{012}\mathrm{Toffoli}_{120}) \cdot C^\dagger$ at $n = 3$, and (iii) even a *single* 4-qubit Toffoli $C_{\mathrm{cluster}} \cdot C^3X \cdot C_{\mathrm{cluster}}^\dagger$ at $n = 4$ (where the 4-qubit linear cluster state has LC-minimal computational support $4 > 2$).

### 1.2 Theorem 1 (Exact Two-MASA / Lagrangian Pauli-Support Characterization)
Let $\mathbb{F}_2^{2n}$ index the Hermitian Pauli group $\mathcal{P}_n$ with symplectic form $\omega((x_1, z_1), (x_2, z_2)) = x_1 \cdot z_2 + z_1 \cdot x_2 \pmod 2$. Let $R_U(P, Q) = 2^{-n}\mathrm{Tr}(P U Q U^\dagger)$ be the Pauli Transfer Matrix, $W_U(P, Q) = |R_U(P, Q)|^2$, and define the cross- and self-anticommutators
$$\kappa_U(Q_1, Q_2) = \sum_{\{P_1, P_2\} = 0} |R_U(P_1, Q_1)|^2 \, |R_U(P_2, Q_2)|^2, \qquad \kappa_U(Q) = \kappa_U(Q, Q).$$
Because $\mathbf{1}[\omega(u, v) = 1] = \frac{1}{2}(1 - (-1)^{\omega(u, v)})$, every column of $\Omega_{\mathrm{anti}} W_U$ is evaluated in $O(n \cdot 4^n)$ time via a single $2n$-bit symplectic Walsh–Hadamard transform $\mathcal{W}_{\mathrm{symp}}$. For any Lagrangian (maximal isotropic) subspace $\mathcal{L} \subset \mathbb{F}_2^{2n}$ ($\dim \mathcal{L} = n$), define the **Lagrangian Non-Commutativity Energy** and **Global-Clifford Two-MASA Normalizer Defect**:
$$E_U(\mathcal{L}) := \frac{1}{|\mathcal{L}|^2}\sum_{Q_1, Q_2 \in \mathcal{L}} \kappa_U(Q_1, Q_2) = \bar{p}_{\mathcal{L}}^T \, \Omega_{\mathrm{anti}} \, \bar{p}_{\mathcal{L}}, \qquad \bar{p}_{\mathcal{L}}(P) := \frac{1}{2^n}\sum_{Q \in \mathcal{L}} |R_U(P, Q)|^2,$$
$$\Omega_{\mathrm{MASA}}(U) := \min_{\substack{\mathcal{L} \subset \mathbb{F}_2^{2n} \\ \text{Lagrangian}}} E_U(\mathcal{L}).$$

> **Theorem 1.2 (Exact Characterization, Bi-Invariance, and Zero-Search Frame Recovery).**
> For every $U \in U(2^n)$:
> 1. **Exact Global-Clifford Bi-Invariance**: $\Omega_{\mathrm{MASA}}(C_L \, U \, C_R) = \Omega_{\mathrm{MASA}}(U)$ for all $C_L, C_R \in \mathcal{C}_n$.
> 2. **Exact Single-MASA Equivalence**: $\Omega_{\mathrm{MASA}}(U) = 0$ if and only if $U = C_1 D P C_2$ for some $C_1, C_2 \in \mathcal{C}_n$, diagonal unitary $D$, and permutation $P \in S_{2^n}$, which holds if and only if the zero-locus $Z_0(U) = \{Q \neq I : \kappa_U(Q) = 0\}$ contains $n$ linearly independent, pairwise commuting generators $g_1, \dots, g_n$ with $\kappa_U(g_i, g_j) = 0$ for all $1 \le i \le j \le n$.
> 3. **Constructive Symplectic Frame Recovery (Zero $|\mathcal{C}_n| \sim 2^{2n^2}$ Search)**: From any such basis $\{g_i\}$ of $\mathcal{L}_2$, the target Lagrangian $\mathcal{L}_1 = \mathrm{supp}(\bar{p}_{\mathcal{L}_2})$ is read directly from $W_U$, and symplectic Gaussian elimination over $\mathbb{F}_2^{2n}$ synthesizes concrete Clifford unitaries $\hat{C}_1, \hat{C}_2 \in \mathcal{C}_n$ over $\{H, S, \mathrm{CZ}\}$ (using only real orthogonal $\{H, \mathrm{CZ}\}$ whenever the Lagrangian is real symmetric) satisfying $\hat{C}_1^\dagger U \hat{C}_2^\dagger = D P$ with zero branching excess.
> 4. **Fast $O(n \cdot 4^n)$ Positive Lower-Bound Certificate**: Letting $\tau_{\mathrm{rank}}(U) = \inf\{t \ge 0 : \dim_{\mathbb{F}_2}\mathrm{span}\{Q \neq I : \kappa_U(Q) \le t\} \ge n\}$, whenever $\tau_{\mathrm{rank}}(U) > 0$ we unconditionally certify $\Omega_{\mathrm{MASA}}(U) \ge 4^{-n}\tau_{\mathrm{rank}}(U) > 0$ with zero Lagrangian enumeration.

*Proof Sketch.* $(\Rightarrow)$ If $U = C_1 D P C_2$, then $U \mathcal{A}(\mathcal{L}_2) U^\dagger = \mathcal{A}(\mathcal{L}_1)$ for $\mathcal{L}_2 = \Phi_{C_2}^{-1}(\mathcal{Z}_n)$ and $\mathcal{L}_1 = \Phi_{C_1}(\mathcal{Z}_n)$, so $\mathrm{supp}(\bar{p}_{\mathcal{L}_2}) \subseteq \mathcal{L}_1$ is isotropic and $E_U(\mathcal{L}_2) = 0$. $(\Leftarrow)$ If $\{g_1, \dots, g_n\}$ spans a Lagrangian $\mathcal{L}_2$ with $\kappa_U(g_i, g_j) = 0$, then $S_0 = \bigcup_i \mathrm{supp}(U g_i U^\dagger)$ is pairwise commuting, so $\mathcal{L}_1 := \mathrm{span}_{\mathbb{F}_2}(S_0)$ is isotropic ($\dim \mathcal{L}_1 \le n$). Because $\mathcal{A}(\mathcal{L}_1)$ is closed under multiplication, $U \mathcal{A}(\mathcal{L}_2) U^\dagger \subseteq \mathcal{A}(\mathcal{L}_1)$, forcing $\dim \mathcal{L}_1 = n$ and equality of MASAs; conjugating $\mathcal{L}_2 \to \mathcal{Z}_n$ by $\hat{C}_2$ and $\mathcal{L}_1 \to \mathcal{Z}_n$ by $\hat{C}_1^\dagger$ yields a unitary normalizing $\mathrm{Diag}_{2^n}(\mathbb{C})$, hence a monomial matrix $D P$. Bi-invariance follows because $\Phi_{C_R} \in \mathrm{Sp}(2n, \mathbb{F}_2)$ permutes Lagrangians and $\Phi_{C_L} \in \mathrm{Sp}(2n, \mathbb{F}_2)$ preserves $\omega$. $\square$

### 1.3 Empirical Benchmark Results ($n = 3, 4$, where $|\mathcal{C}_4| \approx 1.2 \times 10^{13}$)

| Unitary $U$ | $n$ | Naive Branching | Exact $\min_{\mathrm{Cl}_1^{\otimes n}}$ | Magic $M_2$ | Maj. Leak | $\Omega_{\mathrm{MASA}}(U)$ | $\tau_{\mathrm{rank}}$ | $|Z_0|$ | Single-MASA? | Recovered Monomial Residual |
|---|---:|---:|---:|---:|---:|---:|---:|---:|:---:|---:|
| $C_{\mathrm{graph}} \cdot \mathrm{Toff} \cdot C_{\mathrm{graph}}^\dagger$ (LC-reducible) | 3 | `1.0000` | `0.0000` | `1.5406` | `0.6250` | **`0.000000`** | `0.0000` | 63 | **True** | `1.11e-15` |
| $C_{\mathrm{graph}} \cdot \mathrm{Toff} \cdot C_{\mathrm{stair}}^\dagger$ (Asymm. Spoof) | 3 | `1.0000` | **`0.4142`** | `1.5406` | `1.0000` | **`0.000000`** | `0.0000` | 63 | **True** | `1.11e-15` |
| $C_{\mathrm{ent}} \cdot (\mathrm{Toff}_{012}\mathrm{Toff}_{120}) \cdot C_{\mathrm{ent}}^\dagger$ | 3 | `1.6180` | **`1.0000`** | `2.4764` | `0.8333` | **`0.000000`** | `0.0000` | 19 | **True** | `1.33e-15` |
| **Two-MASA $\mathrm{Toff} \cdot H^{\otimes 3} \cdot \mathrm{Toff}$** | **3** | `1.8284` | `0.4142` | `3.0811` | `0.9479` | **`0.187500`** ($3/16$) | `0.0000` | 7 | **False** | — |
| $C_{\mathrm{cl}} \cdot C^3X \cdot C_{\mathrm{cl}}^\dagger$ (Single 4q Toffoli Spoof) | 4 | `1.7500` | **`1.0000`** | `1.3779` | `0.4375` | **`0.000000`** | `0.0000` | 255 | **True** | `2.44e-15` |
| $C_{\mathrm{st}} \cdot P_{2\mathrm{Toff}} \cdot C_{\mathrm{st}}^\dagger$ | 4 | `2.5075` | **`1.0000`** | `2.4764` | `0.8437` | **`0.000000`** | `0.0000` | 95 | **True** | `2.00e-15` |
| $C_1 \cdot D_{\mathrm{rand}} \cdot P_{2\mathrm{Toff}} \cdot C_2$ (Full Spoof) | 4 | `2.9222` | **`1.3455`** | `3.2415` | `0.9205` | **`0.000000`** | `0.0000` | 15 | **True** | `1.55e-15` |
| **Two-MASA $P_{2\mathrm{Toff}} \cdot H^{\otimes 4} \cdot P_{2\mathrm{Toff}}$** | **4** | `3.0000` | `0.4142` | `4.5122` | `0.9893` | **`0.281250`** ($9/32$) | **`0.1875`** | 2 | **False** | — |

Global-Clifford bi-invariance $\Omega_{\mathrm{MASA}}(C_L U_{\mathsf{BQP}} C_R) = \Omega_{\mathrm{MASA}}(U_{\mathsf{BQP}})$ is verified to $< 10^{-11}$ on random depth-24 Cliffords at both $n=3$ and $n=4$, and real-Lagrangian recovery emits strictly zero $S$ gates (pure real orthogonal $\{H, \mathrm{CZ}\}$).

---

## 2. Probe 2: Pure Real $\mathbb{Z}[1/\sqrt{2}]$ Synthetic-Flux Fock-Space Cooperon ($J = XZ$, $J^T = -J$)

### 2.1 Real Symplectic Realification and Time-Reversal Conjugation
Under the exact realification $\rho(A + i B) = A \otimes I_2 + B \otimes J \in M_{2^{n+1}}(\mathbb{R})$ with skew-symmetric ancilla structure $J = X Z = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$ ($J^2 = -I_2$, $J^T = -J$, $Z J Z = -J$):
- Hermitian adjoint maps to real transpose: $\rho(U_{\mathbb{C}}^\dagger) = \rho(U_{\mathbb{C}})^T$, so unitarity $U_{\mathbb{C}}^\dagger U_{\mathbb{C}} = I_{2^n}$ is equivalent to $U^T U = I_{2^{n+1}}$ identically.
- Complex conjugation maps to ancilla $Z$-conjugation: $\rho(U_{\mathbb{C}}^*) = (I_{2^n} \otimes Z_{\mathrm{anc}}) U (I_{2^n} \otimes Z_{\mathrm{anc}})$.
- Therefore the **unconjugated complex transpose** (physical time-reversal keeping magnetic flux $+B \mapsto +B$) is realized purely over $\mathbb{R}$ by:
  $$\rho\big(U_{\mathbb{C}}(\theta)^T U_{\mathbb{C}}(\theta)\big) = (I_{2^n} \otimes Z_{\mathrm{anc}}) \, U(\theta)^T \, (I_{2^n} \otimes Z_{\mathrm{anc}}) \, U(\theta),$$
  yielding the **Synthetic-Flux Cooperon Return Amplitude**:
  $$C(\theta) := \frac{1}{2^{n+1}} \mathrm{Tr}\big((I \otimes Z_{\mathrm{anc}}) \, U(\theta)^T \, (I \otimes Z_{\mathrm{anc}}) \, U(\theta)\big) = \frac{1}{2^n} \operatorname{Re}\mathrm{Tr}\big(U_{\mathbb{C}}(\theta)^T U_{\mathbb{C}}(\theta)\big).$$
At $\theta = \pi / 4$, the synthetic-flux rotation $R_J(\pi/4) = \frac{1}{\sqrt{2}}(I_2 + J) = H Z$ lives **exactly inside $O(2, \mathbb{Z}[1/\sqrt{2}])$** (`DyadicMat`), and Pythagorean angles $(\cos\theta, \sin\theta) \in \{(12/13, 5/13), (3/5, 4/5)\}$ live in $O(2, \mathbb{Q})$.

### 2.2 Theorem 2 (Gauge Telescoping on Single-MASA vs. Exponential Cooperon Dephasing on Chaotic `{Toffoli, H}`)
Consider depth-$T$ circuits built from layers $W_t(\theta) = (P_t \otimes I_2) \cdot D(\theta)^T (H_t \otimes I_2) D(\theta)$, where $D(\theta) = \bigoplus_x (\cos(\theta\phi(x)) I_2 + \sin(\theta\phi(x)) J)$ with balanced parity gauge $\phi(x) = \mathrm{wt}(x) \bmod 2$:
1. **Pure Classical MASA** ($H_t = I$, arbitrary `{Toffoli, CNOT, X}`): $D(\theta)^T D(\theta) = I \implies C(\theta, T) \equiv 1$ for all $T, \theta$.
2. **Single-MASA Hadamard / Commuting-Flux Localized** ($P_t = I$ or $[P_t, D(\theta)] = 0$, e.g., diagonal non-Clifford `CCZ` + dressed `H`): all internal $D(\theta) D(\theta)^T = I$ telescope out, leaving only $O(1)$ boundary gauge phase:
   $$C(\theta, T) = \frac{1}{2^n}\sum_{x, y} |(O_{\mathrm{tot}})_{x, y}|^2 \cos\big(2\theta(\phi(y) - \phi(x))\big) \;\ge\; \cos^2(\theta) \quad \forall\, T \ge 1.$$
3. **Delocalized Chaotic `{Toffoli, H}`**: because `Toffoli` flips bit parity ($[P_t, D(\theta)] \neq 0$), closed Fock-space loops trap $O(T)$ net Peierls plaquette flux, suppressing time-reversed constructive interference exponentially as $C(\theta, T) \sim e^{-\gamma(\theta) T}$ with quadratic small-flux Cooperon mass $\gamma(\theta) \propto \sin^2(\theta)$.

### 2.3 Empirical Regime Separation ($n = 4$, realified dim $32$, 10-trial chaotic mean)

| Flux Angle $\theta$ | $\cos^2\theta$ | $\sin^2\theta$ | Class. MASA ($T=1\dots 16$) | 1-MASA $H$ ($T=1,4,8,12,16$) | Comm. `CCZ+H` ($T=1,4,8,12,16$) | Chaotic `{Toffoli, H}` ($T=1,4,8,12,16$) | Fit $\gamma(\theta)$ | $\gamma / \sin^2\theta$ |
|---|---:|---:|---|---|---|---|---:|---:|
| Small (`0.20`) | `0.9605` | `0.0395` | `1.0000` (all $T$) | `0.9605, 0.9605, 1.000, 0.9605, 1.000` | `0.9605, 0.9852, 0.9852, 1.000, 0.9852` | `0.9605, 0.9146, 0.8415, 0.7852, 0.7518` | `0.0188` | **`0.4775`** |
| Pythagorean `5-12-13` | `0.8521` | `0.1479` | `1.0000` (all $T$) | `0.8521, 0.8521, 1.000, 0.8521, 1.000` | `0.8521, 0.9445, 0.9445, 1.000, 0.9445` | `0.8521, 0.7120, 0.5298, 0.4355, 0.3889` | `0.0652` | **`0.4408`** |
| **Dyadic $\pi/4$ ($1/\sqrt{2}$)** | `0.5000` | `0.5000` | `1.0000` (all $T$) | `0.5000, 0.5000, 1.000, 0.5000, 1.000` | `0.5000, 0.8125, 0.8125, 1.000, 0.8125` | **`0.5000, 0.3008, 0.1387, 0.1112, 0.0902`** | `0.1500` | `0.3000` |
| Pythagorean `3-4-5` | `0.3600` | `0.6400` | `1.0000` (all $T$) | `0.3600, 0.3600, 1.000, 0.3600, 1.000` | `0.3600, 0.7600, 0.7600, 1.000, 0.7600` | **`0.3600, 0.2070, 0.0848, 0.0667, 0.0599`** | `0.1538` | `0.2404` |

### 2.4 Real-Dyadic COE ($\beta = 1$) $\to$ CUE ($\beta = 2$) Spectral Crossover
For palindromic Floquet circuits $F(\theta) \in O(2^{n+1}, \mathbb{Z}[1/\sqrt{2}])$ at $n = 5$ (dim $64$ real / $32$ complex, 40 trials, half-depth 8):
- At $\theta = 0$: exact complex symmetry $\|F_{\mathbb{C}}(0) - F_{\mathbb{C}}(0)^T\|_F \le 6.34 \times 10^{-15}$ (exact TRS), mean adjacent spacing ratio $\langle r \rangle = \mathbf{0.5481 \pm 0.0088}$ (COE $\beta = 1$ benchmark `0.5307`).
- At $\theta = \pi/4$ (still strictly in $O(64, \mathbb{Z}[1/\sqrt{2}])$!): TRS breaks ($\|F_{\mathbb{C}} - F_{\mathbb{C}}^T\|_F \ge 7.48$), jumping to $\langle r \rangle = \mathbf{0.6004 \pm 0.0093}$ (CUE $\beta = 2$ benchmark `0.5996`).

---

## 3. Probe 3: Growing-Genus $g = \Theta(n)$ Laurent Artin–Schreier Curves

### 3.1 Construction, Genus Formula, and Deterministic $\mathrm{poly}(n)$ $2$-Adic Point Counting
Consider the family of **growing-genus Laurent Artin–Schreier curves** over $\mathbb{F}_{2^n}$ with $k = k(n) = \lfloor n / 2 \rfloor$:
$$L(z) = \sum_{j=0}^{k-1} a_j \, z^{-(2j+1)} \quad (a_{k-1} \neq 0, \; 0^{-m} := 0), \qquad \widetilde{C}_b : w^2 + w = L(z) + b z,$$
and the corresponding Boolean function $h_n(z) = \mathrm{Tr}_{\mathbb{F}_{2^n}/\mathbb{F}_2}(L(z) + c z)$ (with $c = 0$ at even $n$, and $c$ chosen at a zero Walsh point $W(c) = 0$ at odd $n$ to achieve exact balance $|S_1| = |S_0| = 2^{n-1}$, which is necessary for $\mathrm{AI}(h_n) = \lceil n/2 \rceil$ since $M(2m+1, m) = 2^{2m}$).

> **Theorem 3.1 (Genus, Exact Walsh–Point-Count Identity, and Complexity).**
> 1. **Linear Genus & Quadratic Key Entropy**: For every $b \in \mathbb{F}_{2^n}^\times$ ($b \neq c$), $L(z) + b z$ has pole order $m_0 = 2k - 1$ at $z = 0$ and $m_\infty = 1$ at $z = \infty$ (both odd, Artin–Schreier reduced). By the characteristic-$2$ Hasse–Arf / Riemann–Hurwitz formula,
>    $$g(\widetilde{C}_b) = \frac{(m_0 + 1) + (m_\infty + 1)}{2} - 1 = k = \lfloor n / 2 \rfloor = \Theta(n),$$
>    carrying $k \cdot n = \lfloor n/2 \rfloor \cdot n = \Theta(n^2)$ bits of key entropy in $(a_0, \dots, a_{k-1})$.
> 2. **Exact Walsh–Curve Identity**: Including the $2$ wildly ramified smooth places at $z = 0, \infty$ and applying Hilbert Theorem 90 to $z \in \mathbb{F}_{2^n}^\times$ gives
>    $$W_{h_n}(b) = \#\widetilde{C}_{b + c}(\mathbb{F}_{2^n}) - 2^n, \qquad |W_{h_n}(b) - 1| \le 2 g \cdot 2^{n/2}$$
>    (verified identically for all $b \in \mathbb{F}_{2^n}^\times$ at $n = 5, 6, 7$).
> 3. **Deterministic $\mathrm{poly}(n)$ White-Box Dual Circuit**: Whereas Pila's $\ell$-adic method costs $n^{O(g^2)}$ (restricting $g = O(1)$), Kedlaya / Denef–Vercauteren / Lauder–Wan $2$-adic Monsky–Washnitzer cohomology computes $\#\widetilde{C}_b(\mathbb{F}_{2^n})$ in deterministic $\tilde{O}(g^4 n^3) = \tilde{O}(n^7) = \mathrm{poly}(n)$ bit operations even at $g = \Theta(n)$.
> 4. **$USp(2g)$ Katz–Sarnak Gaussian Forrelation Limit**: As $g = \lfloor n/2 \rfloor \to \infty$, the first $2g$ moments of $\mathrm{Tr}(M)$ for $M \sim \mathrm{Haar}(USp(2g))$ match $\mathcal{N}(0, 1)$ exactly (Diaconis–Shahshahani), driving the Forrelation from $g = 1$ Sato–Tate $\frac{8}{3\pi} \approx 0.8488$ to
>    $$\Phi_{h_n, \mathrm{sgn}(\widehat{h_n})} = \frac{1}{2^n}\sum_b \frac{|W_{h_n}(b)|}{2^{n/2}} \;\longrightarrow\; \mathbb{E}_{Z \sim \mathcal{N}(0, 1)}[|Z|] = \sqrt{\frac{2}{\pi}} \approx \mathbf{0.797885 > \frac{2}{3}}.$$

### 3.2 Exact Algebraic Immunity & Forrelation Sweep ($n = 5 \dots 12$)

| $n$ | Genus $g$ | Key Bits | Opt. $\lceil n/2 \rceil$ | Kloosterman $\mathrm{AI}$ (nullity) | Klo. $\Phi_Y$ | **Artin–Schreier $\mathrm{AI}$** (nullity) | **AS $\Phi_{\mathrm{YES}}$** | AS $\Phi_{\mathrm{NO}}$ | Max HW Ratio | Walsh Kurtosis | Flat 2-Planes |
|---:|---:|---:|---:|:---:|---:|:---:|---:|---:|---:|---:|:---:|
| 5 | 2 | 10 | 3 | 3 (0) | `0.8397` | **3** (0) | **`0.7955`** | `+0.0884` | `0.575` | `-0.625` | `3 / 465` |
| 6 | 3 | 18 | 3 | 3 (0) | `0.8125` | **3** (0) | **`0.8125`** | `-0.0312` | `0.354` | `-0.688` | `0 / 1,953` |
| 7 | 3 | 21 | 4 | 4 (0) | `0.8397` | **4** (0) | **`0.8176`** | `+0.0884` | `0.398` | `-0.484` | `0 / 8,001` |
| 8 | 4 | 32 | 4 | 4 (0) | `0.8438` | **4** (0) | **`0.7891`** | `-0.0430` | `0.367` | `+0.197` | `0 / 32,385` |
| **9** | **4** | **36** | **5** | **4 (3)** ← *leak* | `0.8507` | **5** (0) | **`0.8010`** | `+0.0180` | `0.381` | `-0.070` | — |
| 10 | 5 | 50 | 5 | 5 (0) | `0.8452` | **5** (0) | **`0.7971`** | `+0.0439` | `0.391` | `+0.032` | — |
| **11** | **5** | **55** | **6** | **5 (33)** ← *leak* | `0.8481` | **6** (0) | **`0.7962`** | `+0.0014` | `0.360` | `+0.059` | — |
| **12** | **6** | **72** | **6** | **5 (7)** ← *leak* | `0.8490` | **6** (0) | **`0.7981`** | `+0.0093` | `0.324` | `+0.066` | — |

Key observations:
- Bare Kloosterman $\mathrm{Tr}(z^{-1})$ obeys Feng–Liao–Yang's $O(\sqrt{n})$ algebraic immunity ceiling, dropping strictly below optimal $\lceil n/2 \rceil$ at **$n = 9$** (3 degree-4 annihilators), **$n = 11$** (33 degree-5 annihilators), and **$n = 12$** (7 degree-5 annihilators, breaking even dimensions as well!).
- Growing-genus Laurent Artin–Schreier curves achieve **exact linear optimal $\mathrm{AI}(h_n) = \lceil n/2 \rceil$** across **every** tested $n = 5 \dots 12$ (0 sub-optimal annihilators), zero flat 2-planes for $n = 6, 7, 8$, and converge smoothly to both the Gaussian Forrelation $\sqrt{2/\pi} = 0.7979$ (`0.7981` at $n=12$) and Gaussian excess kurtosis `0.00` (`+0.066` at $n=12$, vs Sato–Tate `-1.0`).

---

## 4. Probe 4: Jarzynski Forward-Only Variance Blowup vs. Crooks Bidirectional Acceptance (`FinGoI` Query Duality)

### 4.1 Operator-Algebraic & Thermodynamic Duality
In `goi_monotone.py`, the directional `FinGoI` Weingarten theorem proves that any 2-query forward-only orthogonal conduct querying $A \otimes I_m$ achieves reflective echo fidelity at most $\frac{2(d+1)}{(d-1)(d+2)} = O(1/d)$ (tightly attained at $1/d$ by Choi–Jamiolkowski teleportation), whereas supplying the transpose oracle $A \oplus A^T$ realizes $A^T B A$ with fidelity $1.0$. This directional query wall is the exact statistical-mechanics duality between **forward-only Jarzynski work estimation** and **bidirectional Crooks / Bennett Acceptance Ratio (BAR)** estimation:

1. **Balanced Reflective Quench ($H_0$ vs. $H_1 = B H_0 B^T$, $A \sim \mathrm{Haar}(O(d))$)**:
   Set $H_0$ to have ground state $|0\rangle$ at energy $0$ and $d - 1$ excited states at $\beta \Delta = \ln d$ (so $e^{-\beta \Delta} = 1/d$, $Z_0 = Z_1 = 2 - 1/d$, $\Delta F = 0$). Forward transitions occur with $P_F(f \mid i) = |\langle f | B^T A | i \rangle|^2$ and reverse transitions with $P_R(i \mid f) = |\langle i | A^T B | f \rangle|^2 = P_F(f \mid i)$ (microreversibility), obeying Crooks' Fluctuation Theorem $P_R(i, f) = P_F(f, i) e^{-\beta W(i \to f)}$ and Jarzynski's Equality $\mathbb{E}_F[e^{-\beta W}] = 1$ identically for every $A \in O(d)$.

> **Theorem 4.1 (Exact $\Theta(d)$ Jarzynski Rényi-2 Blowup vs. $O(1)$ Crooks/BAR Variance).**
> Over $A \sim \mathrm{Haar}(O(d))$ (where $\mathbb{E}[|\langle f | B^T A | i \rangle|^2] = 1/d$):
> 1. **Forward-Only Jarzynski Estimator** ($Y = e^{-\beta W}$, querying only $A$): its conditional variance equals the exact Rényi-2 $\chi^2$-divergence $\chi^2(P_R \| P_F) = e^{D_2(P_R \| P_F)} - 1$, whose Haar-$O(d)$ expectation is
>    $$\mathbb{E}_{A \sim O(d)}\big[\mathrm{Var}_F(e^{-\beta W} \mid A)\big] = \frac{(d^2 - d + 1)\big(1 + (d-1)/d^2\big)}{d(2 - 1/d)} - 1 = \frac{d}{2} - \frac{3}{4} + O(d^{-1}) = \mathbf{\Theta(d)}.$$
> 2. **Bidirectional Crooks / Bennett Acceptance Ratio** ($M/2$ forward $A$ queries + $M/2$ reverse $A^T$ queries, Fermi weight $f(W) = (1 + e^{\beta W})^{-1}$): its per-query asymptotic variance satisfies
>    $$M \cdot \mathrm{Var}(\widehat{r}_{\mathrm{BAR}}) = \frac{4 \, \mathrm{Var}_F(f(W))}{\mathbb{E}_F[f(W)]^2} \;\xrightarrow{d \to \infty}\; \mathbf{4.0 = O(1)}$$
>    strictly independent of $d$.
> 3. **Direct Reflective Echo $\mathcal{E}(A) = \langle 0 | A^T B A | 0 \rangle$**: for a Householder reflection $B = I_d - 2|+\rangle\langle +|$, forward-only trajectory importance sampling over $j \sim \mathrm{Unif}([d])$ suffers $\mathbb{E}_A[\mathrm{Var}_j] = (d-1)(1 - \frac{4}{d} + \frac{12}{d(d+2)}) = d - 5 + O(d^{-1}) = \Theta(d)$ (and relative variance $\chi^2(\delta_0 \| \mathrm{Unif}) = d - 1 = \Theta(d)$ for every $B$, while `FinGoI` CJ Hadamard rescaling costs $\Theta(d^2)$), whereas the bidirectional $A \oplus A^T$ overlap querying $A|0\rangle$ and $A^T B^T |A 0\rangle$ maintains $\mathrm{Var} = 1 - \mathcal{E}(A)^2 \le 1 = O(1)$ (specifically $\frac{4(d-1)}{d(d+2)} \to 0$ for Householder $B$ and $\frac{d}{d+2} \to 1$ for traceless $B = I_{d/2} \otimes X$).

### 4.2 Empirical + Analytical + Monte Carlo Variance Scaling ($d = 4, 8, 16, 32, 64$)

| $d$ | Jarzynski Exact ($\chi^2$) | Jarzynski Haar Emp. | Jarzynski MC ($M=400$) | **Crooks/BAR Exact** | **Crooks/BAR Haar Emp.** | **Crooks/BAR MC ($M=400$)** | Echo Fwd Exact | Echo Fwd Emp. | **Echo Crooks (House.)** | **Echo Crooks (Traceless)** |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 4 | `1.21` | `1.15` | `1.41` | **`0.96`** | **`0.93`** | **`1.09`** | `1.50` | `1.57` | `0.4770` (`0.5000`) | `0.6729` (`0.6667`) |
| 8 | `3.22` | `3.18` | `2.58` | **`1.86`** | **`1.86`** | **`1.41`** | `4.55` | `4.49` | `0.3589` (`0.3500`) | `0.7861` (`0.8000`) |
| 16 | `7.23` | `7.24` | `6.65` | **`2.67`** | **`2.69`** | **`2.96`** | `11.88` | `12.18` | `0.1880` (`0.2083`) | `0.9106` (`0.8889`) |
| 32 | `15.24` | `15.20` | `16.33` | **`3.24`** | **`3.24`** | **`3.73`** | `27.47` | `27.30` | `0.1194` (`0.1140`) | `0.9368` (`0.9412`) |
| **64** | **`31.24`** | **`31.23`** | **`29.69`** | **`3.59`** | **`3.60`** | **`2.90`** | **`59.24`** | **`58.94`** | **`0.0644`** (`0.0597`) | **`0.9694`** (`0.9697`) |

All empirical Haar averages agree with the closed-form analytical formulas across every $d \in \{4, 8, 16, 32, 64\}$, confirming the exact linear $\Theta(d)$ blowup of forward-only Jarzynski estimation versus $O(1)$ saturation of bidirectional Crooks / `FinGoI` $A \oplus A^T$ overlap.
