# Sporadic Re-Entrant Complexity (`TL_n` at `r = 3..7`) & Fock-Space Anderson vs. Cooperon Physics

**Branch:** `probe/sporadic-physics`  
**Code:** `src/pvp_core/sporadic_physics.py`  
**Verification Suite:** `tests/test_sporadic_physics.py`  
**Reproduce:** `python3 tests/test_sporadic_physics.py`

---

## Executive Summary

Two numerical studies: a reproduction of the known level-$r$ classification of Jones / $SU(2)_k$ braid representations (with an explicit qutrit-Clifford intertwiner at $r = 6$), and mesoscopic localization / Cooperon diagnostics on the Fock hypercube.

1. **The Re-Entrant `P` Island at `r = 6` (`SU(2)_4` Metaplectic / 3-State Potts Anyons):**  
   This is prior work: Jones' Hecke-algebra representations of the braid groups (1985/1987); Freedman–Larsen–Wang (2002), who proved the Jones representation images are dense except at $r = 1, 2, 3, 4, 6$; and Rowell–Strong–Wang / Hastings–Nayak–Wang, who identified the $SU(2)_4$ metaplectic images with qutrit Clifford groups. Generalizing `FibonacciRep` (`r = 5`) to `DynkinPathRep(r, n)` on the $A_{r-1}$ Dynkin graph $0 - 1 - \dots - (r-2)$ across $r = 3, 4, 5, 6, 7$ reproduces the non-monotone sequence **`P` $\to$ `P` $\to$ `PromiseBQP` $\to$ `P` $\to$ `PromiseBQP`**.
   - At **`r = 6`** ($\delta_6 = \sqrt{3}$), even though the sector dimension $\dim V_{2m+2, 2} = \mathbf{3^m}$ grows faster than for Fibonacci anyons ($\phi^{2m} \approx 2.618^m$), the braid image is a qutrit Clifford group. The repo constructs an explicit unitary intertwiner $U_m : V_{2m+2, 2} \to (\mathbb{C}^3)^{\otimes m}$ and checks it numerically (to $< 5\times 10^{-15}$) only for $m = 1, 2, 3$, i.e. $n = 4, 6, 8$, $\dim = 3, 9, 27$; the general-$m$ statement rests on the literature above.
   - Every braid generator $\sigma_i$ maps to an exact **$m$-qutrit Clifford unitary** normalizing the Heisenberg-Weyl group $\mathrm{HW}(3^m)$ with **zero qutrit stabilizer magic $M_2^{(3)} = 0$**, **zero Gross Discrete Wigner negativity**, and exact affine symplectic action $(S_i, \mathbf{a}_i) \in \mathbb{F}_3^{2m} \rtimes \mathrm{Sp}(2m, \mathbb{F}_3)$ on all $9^m$ Gross (2006) phase-point operators $A_{\mathbf{q}, \mathbf{p}}$.
   - **Two Distinct Mechanisms for `P` Islands:** Unlike `r = 4` (Ising / 1D Matchgates), where even the *continuous* dynamical Lie algebra shrinks to polynomial dimension $\dim \mathrm{Lie}\{i e_k\} = \binom{n}{2} = 28 < 63 = \dim\mathfrak{su}(8)$ at $n = 8$, at `r = 6` the continuous Lie algebra is **full $\mathfrak{su}(3^m)$** ($\dim = 8/8$ at $n=4$, $80/80$ at $n=6$), yet the *discrete* braid phase $\lambda_2/\lambda_1 = \omega = e^{2\pi i/3}$ (order 3) locks the braid image onto the **finite** qutrit Clifford group ($|P\mathrm{Cl}_1(3)| = 216$ at $n=4$; $|P\mathrm{Cl}_2(3)| = 81 \times |\mathrm{Sp}(4, \mathbb{F}_3)| = 4{,}199{,}040$ at $n=6$).
   - **2-Design Camouflage Seen in 3rd & 4th Moments:** Because the odd-prime Clifford group $\mathrm{Cl}_m(3)$ is an exact **unitary 2-design** ($F_2 = 2$), `r = 6` mimics Haar-universal `r = 5, 7` under a 2-design frame-potential check ($F_2 \approx 2.02$ at $n=8, d=27$), yet shatters at 3rd and 4th moments ($F_3 = 7$ at $m=1$, $F_3 \to 8$ for $m \ge 2$ vs. Haar $6$; $F_4 = 40$ at $m=1$, $F_4 \to 80$ for $m \ge 2$ vs. Haar $24$, matching the Gross–Nezami–Walter Schur–Weyl duality for the Clifford group, whose stochastic Lagrangian commutant gives $\prod_{j=0}^{t-2}(3^j+1)$).

2. **Mesoscopic Condensed-Matter Duality on the Fock Hypercube $\{0, 1\}^n$:**  
   - **Spectral & Localization Phase Diagram (`<r>`, IPR, and QLSP Chebyshev Bridge):** A disordered tight-binding Fock-hypercube spin Hamiltonian with genuine non-gaugeable 2-body Peierls plaquette flux ($\Phi_\square = 2\phi$) cleanly traverses **Anderson-localized Poisson** ($\langle r \rangle = 0.382\text{--}0.390$, $\mathrm{IPR} \approx 0.88$), **ergodic TRS GOE** ($\langle r \rangle = 0.525\text{--}0.538$, $\mathrm{IPR} \approx 0.008\text{--}0.017$), and **ergodic flux-broken GUE** ($\langle r \rangle = 0.605\text{--}0.608$, $\mathrm{IPR} \approx 0.005\text{--}0.011$). Bridging to `qlsp_chebyshev.py` separates **static eigenstate localization** (`Anderson Pauli QLSP`: $\mathrm{eigIPR}=0.63$, $\mathrm{solIPR}=0.999$, Chebyshev $M=32$ err $= 0.00\%$), **gapped Euclidean Green's-function localization** (`Regime-I Frustrated 2-Local`: ergodic GOE bulk $\mathrm{eigIPR}=0.016$ yet localized resolvent $\mathrm{solIPR}=0.905$, Chebyshev err $= 3.83\%$), and **true Fock-space delocalization** (`Regime-II Bipartite Expander`: $\mathrm{solIPR}=0.071$, Chebyshev err $= 52.38\%$).
   - **Synthetic Magnetic-Flux Cooperon Probe (`Echo(theta)`):** Measuring $|\langle 0^n | U(\theta)^T U(\theta) | 0^n \rangle|^2 = |\sum_x \psi_T(x;\theta)^2|^2$ under synthetic time-reversal-breaking diagonal flux $\theta \in [0, 0.3]$ shows numerically the behavior expected of multi-path coherent backscattering (no proof): chaotic $\{\mathrm{Toffoli}, H\}$ echoes plunge exponentially from `1.0000` down to the $O(2^{-n})$ classical Drude floor (`0.0059` at $n=8$, `0.0027` at $n=10$) with diffusive depth scaling $\theta_{1/2}\sqrt{T} \to \sqrt{\ln 2 / (4n)} \approx 0.147$ ($0.202 \to 0.180 \to 0.163$ across $T=6,12,24$), whereas Fock-space Anderson-localized circuits stay flux-insensitive on an $O(1)$ plateau (`0.827` at $n=8$, `0.773` at $n=10$) and classical reversible circuits remain identically `1.0000`. Continuous-time plaquette-flux Hamiltonians reproduce the exact same dichotomy (`0.800` localized vs. `0.017` ergodic at $\phi = 0.7$).
   - **Duality-Covariant Frame-Minimized Branching:** Conjugating a classical `Toffoli` gate by $H^{\otimes 3}$ yields $I - 2|--1\rangle\langle --1|$ with exact computational-basis $\ell_1$ row norm $\mathbf{2.0000}$ (branching excess $1.0$, noting $\|U\|_{\infty\to\infty} \le 2^{n/2}$ for any $n$-qubit unitary), producing a false positive $\Psi_{\mathsf{BQP}} = 0.9629 > 0$ under the raw computational-basis functional. Minimizing branching over the complete single-qubit Clifford frame coset space $\mathcal{F}_1^{\otimes n} = \{I, H, H S^\dagger\}^{\otimes n}$ ($3^n$ frames) immediately restores exact `0.0000` branching and $\Psi_{\mathsf{BQP}}^{\mathrm{cov}} = 0$ on `X`-basis, `Y`-basis, mixed-basis, and 4-qubit disguised multi-Toffoli circuits, while leaving the sampled universal $\{\mathrm{Toffoli}, H\}$ circuits positive across all $3^n$ frames. (Frame minimization does not fix the functional's other false positives, e.g. tensor products of generic single-qubit gates; see `artin_schreier_otoc_findings.md` §2.3.)

---

## Investigation 1: Sporadic Re-Entrant Complexity in `TL_n(delta_r) / <JW_{r-1}>` (`r = 3..7`)

### 1.1 Exact $A_{r-1}$ Path Model & Axiom Verification

For any integer $r \ge 3$, `DynkinPathRep(r, n)` constructs the unitary path representation on walks $w = (v_0 = 0, v_1, \dots, v_n)$ on the $A_{r-1}$ Dynkin graph $\{0, 1, \dots, r-2\}$ with:
$$\delta_r = 2\cos\!\left(\frac{\pi}{r}\right), \qquad \Delta_v = \frac{\sin((v+1)\pi/r)}{\sin(\pi/r)}, \qquad A_r = i\, e^{i\pi/(2r)} \quad \big(A_r^2 + A_r^{-2} = -\delta_r\big).$$
At $r = 5$, $A_5 = e^{3\pi i / 5}$, matching `FibonacciRep` (`src/pvp_core/tl_fib.py`) bit-for-bit (`< 1e-14`). Every Temperley-Lieb relation ($e_i^\dagger = e_i$, $e_i^2 = \delta_r e_i$, $e_i e_{i\pm 1} e_i = e_i$, $[e_i, e_j]=0$ for $|i-j|\ge 2$), Artin braid relation ($\sigma_i^\dagger \sigma_i = I$, $\sigma_i \sigma_{i+1} \sigma_i = \sigma_{i+1} \sigma_i \sigma_{i+1}$), and Markov trace normalization ($\sum_w \Delta_{w[n]}/\delta_r^n = 1$) holds to $\le 2.0 \times 10^{-15}$ across $r = 3, 4, 5, 6, 7$.

### 1.2 Complete `r = 3..7` Phase Diagram: Dimensions, Group Orders, Lie Algebras & Frame Potentials

| Level $r$ | $\delta_r = 2\cos(\pi/r)$ | Model / Anyon Class | Sector Dims ($n=4 \mid n=6 \mid n=8$) | $\operatorname{ord}_{PSU}(\sigma_0)$ | $\operatorname{ord}_{PSU}(\sigma_0\sigma_1^{-1})$ | $|\operatorname{Im}(B_3)|$ ($v=1$) | $|\operatorname{Im}(B_4)|$ (main sector) | $\dim\mathrm{Lie}\{i e_k\}$ ($n=4 \mid n=6 \mid n=8$) | Adjoint Gap ($n=6$) | Complexity |
|---:|---:|---|---|---:|---:|---:|---:|---|---:|---|
| **3** | `1.0000` | $A_2$ Trivial Abelian | `{0:1}` \| `{0:1}` \| `{0:1}` | `1` | `1` | `1` | `1` ($v=0, d=1$) | `0/0` \| `0/0` \| `0/0` | `0.0000` | **`P`** |
| **4** | `1.4142` | $A_3$ Ising / Majorana | `{0:2, 2:2}` \| `{0:4, 2:4}` \| `{0:8, 2:8}` | `4` | `3` | `24` ($S_4$) | `24` ($v=0, d=2$) | `3/3` \| `15/15` \| **`28/63`** ($\mathfrak{so}(8)$) | `0.2000` | **`P`** (Matchgate / Qubit Cl) |
| **5** | `1.6180` | $A_4$ Fibonacci ($SU(2)_3$) | `{0:2, 2:3}` \| `{0:5, 2:8}` \| `{0:13, 2:21}` | `10` | **$\infty$** | **$\infty$** | **$\infty$** ($v=2, d=3$) | `8/8` \| `63/63` \| full | `0.0820` | **`PromiseBQP`-complete** |
| **6** | `1.7321` | $A_5$ 3-State Potts / Metaplectic ($SU(2)_4$) | `{0:2, 2:3, 4:1}` \| `{0:5, 2:9, 4:4}` \| `{0:14, 2:27, 4:13}` | **`3`** | **`4`** | **`12`** ($A_4$) | **`216`** ($v=2, d=3$, $P\mathrm{Cl}_1(3)$) | `8/8` \| `80/80` \| full $\mathfrak{su}(27)$ | `0.0554` | **RE-ENTRANT `P`** (Qutrit Cl) |
| **7** | `1.8019` | $A_6$ $SU(2)_5$ Anyons | `{0:2, 2:3, 4:1}` \| `{0:5, 2:9, 4:5}` \| `{0:14, 2:28, 4:19}` | `14` | **$\infty$** | **$\infty$** | **$\infty$** ($v=2, d=3$) | `8/8` \| `80/80` \| full | `0.0625` | **`PromiseBQP`-complete** |

#### Haar Frame Potentials $F_k = \mathbb{E}_{b, b'}[|\operatorname{Tr}(U(b)^\dagger U(b'))|^{2k}]$ ($n = 6, 8$, 240 independent random braids)

For Haar-random $U \in U(d)$ ($d \ge k$): $F_1 = 1$, $F_2 = 2$, $F_3 = 6$, $F_4 = 24$.

| $n$ | Level $r$ | Sector $v$ | Dim $d$ | $F_1$ | $F_2$ (Haar `2`) | $F_3$ (Haar `6`) | $F_4$ (Haar `24`) | Design Verdict |
|---:|---:|---:|---:|---:|---:|---:|---:|---|
| 6 | 3 | 0 | 1 | 1.000 | 1.000 | 1.000 | 1.00 | Trivial 1D |
| 6 | 4 | 0 | 4 | 0.997 | 1.967 | 5.647 | 24.18 | Accidental $\mathrm{Spin}(6) \cong SU(4)$ |
| 6 | 5 | 2 | 8 | 0.998 | 1.997 | 6.020 | 24.18 | Haar-dense (`BQP`) |
| 6 | 6 | 2 | 9 | 0.992 | 1.917 | **6.408** | **35.34** | $\mathrm{Cl}_2(3)$: 2-design, breaks 3-/4-design! |
| 6 | 7 | 2 | 9 | 1.000 | 1.992 | 5.944 | 23.80 | Haar-dense (`BQP`) |
| 8 | 3 | 0 | 1 | 1.000 | 1.000 | 1.000 | 1.00 | Trivial 1D |
| 8 | 4 | 0 | 8 | 0.996 | **2.944** | **14.153** | **113.61** | $\mathrm{Spin}(8) \subsetneq SU(8)$: breaks even **2-design** ($F_2 \to 3$)! |
| 8 | 5 | 2 | 21 | 1.005 | 2.043 | 6.314 | 26.48 | Haar-dense (`BQP`) |
| 8 | 6 | 2 | 27 | 1.010 | **2.017** | **7.597** | **57.96** | **2-design camouflage ($F_2 \approx 2$), shatters at $F_3 \to 8, F_4 \to 80$!** |
| 8 | 7 | 2 | 28 | 0.996 | 1.981 | 5.920 | 23.72 | Haar-dense (`BQP`) |

*(Exact enumeration over all 216 elements of $P\mathrm{Cl}_1(3)$ at $r=6, n=4, v=2$ gives exact integer moments $F_1 = 1, F_2 = 2, F_3 = 7, F_4 = 40$, while for $m \ge 2$ the Gross-Nezami-Walter stochastic Lagrangian commutant yields exact asymptotics $F_2 = 2$, $F_3 = (3^0+1)(3^1+1) = 8$, $F_4 = (3^0+1)(3^1+1)(3^2+1) = 80$.)*

### 1.3 Explicit Qutrit Heisenberg-Weyl & Gross Discrete Wigner Check at `r = 6` (`V_{2m+2, 2} <-> (C^3)^{otimes m}`, $m \le 3$)

**Algebraic Dimension Miracle:** On the $A_5$ graph $0 - 1 - 2 - 3 - 4$, the 2-step adjacency matrix on even vertices $\{0, 2, 4\}$ is $M = \left(\begin{smallmatrix}1 & 1 & 0 \\ 1 & 2 & 1 \\ 0 & 1 & 1\end{smallmatrix}\right)$ with eigenvalues $\{3, 1, 0\}$. Starting from $e_0 = (1, 0, 0)^T = \frac{1}{6}(1,2,1)^T + \frac{1}{2}(1,0,-1)^T + \frac{1}{3}(1,-1,1)^T$ gives for every $m \ge 0$:
$$\dim V_{2m+2, 2} = \mathbf{3^m}, \qquad \dim V_{2m+2, 0} = \frac{3^m + 1}{2}, \qquad \dim V_{2m+2, 4} = \frac{3^m - 1}{2}.$$
Here $\frac{3^m+1}{2}$ and $\frac{3^m-1}{2}$ are the exact dimensions of the **even and odd metaplectic Weil subrepresentations** of $\mathrm{Sp}(2m, \mathbb{F}_3)$ (which split on odd $n = 2m+1$ strands because $\sigma_0, \dots, \sigma_{2m-1}$ commute with parity inversion $A_{\mathbf{0}, \mathbf{0}}$, and merge into the full $3^m$-dimensional $m$-qutrit Clifford space $V_{2m+2, 2}$ when the $(2m+2)$-th strand adds $\sigma_{2m}$ with nonzero affine shift $\mathbf{a}_{2m} = (0, \dots, 0, 2)$).

**Exact Potts/Clifford Intertwiner:** Define $2m+1$ order-3 $m$-qutrit Weyl clock operators:
$$g_0 = Z_0, \qquad g_{2j+1} = X_j \;(0 \le j < m), \qquad g_{2j} = Z_{j-1}^\dagger Z_j \;(1 \le j < m), \qquad g_{2m} = \omega\, Z_{m-1}^\dagger,$$
with $e_i^{\mathrm{Potts}} = \sqrt{3}\cdot\frac{1}{3}(I + g_i + g_i^2)$ and $\sigma_i^{\mathrm{Potts}} = A_6 I + A_6^{-1} e_i^{\mathrm{Potts}} = A_6(I + (\omega - 1)P_i)$. The twist $\omega$ on $g_{2m}$ forces $g_0 g_2 \cdots g_{2m} = \omega I \implies P_0 P_2 \cdots P_{2m} = 0$, matching $V_{2m+2, 2}$ identically while $P_0 P_2 \cdots P_{2m-2}$ has rank 1, pinning the unique cyclic vacuum walk $|0,1,0,1,\dots,0,1,2\rangle \mapsto |0^{\otimes m}\rangle$.

| $m$ (Qutrits) | Strands $n = 2m+2$ | $\dim V_{n, 2}$ | Phase Points $|\mathbb{F}_3^{2m}|$ | Intertwiner $\max\|U e_i U^\dagger - e_i^{\mathrm{Potts}}\|$ | Max $\sigma_i$ Err | Gross Wigner Perm Err | All $(S_i, \mathbf{a}_i) \in \mathbb{F}_3^{2m} \rtimes \mathrm{Sp}(2m,\mathbb{F}_3)$ | Max $M_2^{(3)}(\sigma_i)$ & Random Braids | Max Wigner Negativity | Exact Symplectic / Affine Image Order |
|---:|---:|---:|---:|---:|---:|---:|:---:|---:|---:|---|
| **1** | 4 | **3** | 9 | `1.12e-15` | `1.10e-15` | `1.44e-15` | **True** | **`0.0`** / **`0.0`** | **`0.0`** | Linear `24` ($|\mathrm{Sp}(2,\mathbb{F}_3)|$), Affine **`216`** ($|P\mathrm{Cl}_1(3)|$) |
| **2** | 6 | **9** | 81 | `2.16e-15` | `2.52e-15` | `3.00e-15` | **True** | **`0.0`** / **`0.0`** | **`0.0`** | Linear **`51,840`** ($|\mathrm{Sp}(4,\mathbb{F}_3)|$), span 4 $\implies$ **`4,199,040`** ($|P\mathrm{Cl}_2(3)|$) |
| **3** | 8 | **27** | 729 | `4.96e-15` | `5.62e-15` | `4.33e-15` | **True** | **`0.0`** / **`0.0`** | **`0.0`** | Clifford image (zero magic on all 729 phase points) |

For $m = 1$ ($n = 4$), the exact affine symplectic maps on $\mathbb{F}_3^2$ are:
$$\sigma_0 \mapsto \left(\begin{pmatrix}1 & 0 \\ 1 & 1\end{pmatrix},\; \begin{pmatrix}0 \\ 0\end{pmatrix}\right), \qquad \sigma_1 \mapsto \left(\begin{pmatrix}1 & 2 \\ 0 & 1\end{pmatrix},\; \begin{pmatrix}0 \\ 0\end{pmatrix}\right), \qquad \sigma_2 \mapsto \left(\begin{pmatrix}1 & 0 \\ 1 & 1\end{pmatrix},\; \begin{pmatrix}0 \\ 2\end{pmatrix}\right).$$

**Real Rejection Controls on Identical Dimension $d = 3$ ($V_{4, 2}$):**
- Non-Clifford qutrit gate $T_3 = \operatorname{diag}(1, e^{2\pi i/9}, e^{-2\pi i/9})$: $M_2^{(3)}(T_3) = \mathbf{0.5350}$, $W_{\mathrm{neg}}(T_3|+\rangle_3) = \mathbf{0.5863}$.
- Universal `r = 5` Fibonacci braid `[1, -2, 1, 3, -2, 1]` on $V_{4, 2}$ ($d=3$): $M_2^{(3)} = \mathbf{0.4342}$, $W_{\mathrm{neg}} = \mathbf{0.4319}$.
- Universal `r = 7` $SU(2)_5$ braid `[1, -2, 1, 3, -2, 1]` on $V_{4, 2}$ ($d=3$): $M_2^{(3)} = \mathbf{0.1935}$, $W_{\mathrm{neg}} = \mathbf{0.2701}$.

---

## Investigation 2: Mesoscopic Condensed-Matter Duality on the Fock Hypercube

### 2.1 Fock-Space Anderson Localization vs. Ergodic GOE / Flux-Broken GUE & QLSP Bridge

We model an $n$-qubit tight-binding Hamiltonian on $\{0, 1\}^n$ with genuine non-gaugeable 2-body Peierls plaquette flux $\Phi_\square = 2\phi$:
$$H(\phi) = \sum_i h_i Z_i + \sum_i J_i Z_i Z_{i+1} + \sum_i J_i' Z_i Z_{i+2} + \sum_i g_i \big(\cos\phi\, X_i + \sin\phi\, Y_i Z_{i+1}\big).$$

| Fock-Space Regime | $n$ ($\dim$) | $\langle r \rangle$ (Observed) | RMT Benchmark | Mid-Spectrum $\mathrm{IPR}$ | Effective Support $N_{\mathrm{eff}} = 1/\mathrm{IPR}$ |
|---|---:|---:|---:|---:|---:|
| Anderson-localized ($W=8, \Gamma=0.15, \phi=0$) | 8 (256) | **0.3900** | 0.3863 (Poisson) | **0.8943** | `1.1 / 256` |
| Intermediate crossover ($W=3, \Gamma=0.6, \phi=0$) | 8 (256) | 0.4290 | — | 0.1828 | `5.5 / 256` |
| Ergodic TRS / GOE ($W=1, \Gamma=1.2, \phi=0$) | 8 (256) | **0.5383** | 0.5307 (GOE) | **0.0167** | `59.8 / 256` |
| Ergodic Flux-Broken / GUE ($W=1, \Gamma=1.2, \phi=0.7$) | 8 (256) | **0.6054** | 0.5996 (GUE) | **0.0111** | `89.9 / 256` |
| Anderson-localized ($W=8, \Gamma=0.15, \phi=0$) | 9 (512) | **0.3822** | 0.3863 (Poisson) | **0.8779** | `1.1 / 512` |
| Crossover ($W=3, \Gamma=0.6, \phi=0$) | 9 (512) | 0.4554 | — | 0.1294 | `7.7 / 512` |
| Ergodic TRS / GOE ($W=1, \Gamma=1.2, \phi=0$) | 9 (512) | **0.5254** | 0.5307 (GOE) | **0.0083** | `120.6 / 512` |
| Ergodic Flux-Broken / GUE ($W=1, \Gamma=1.2, \phi=0.7$) | 9 (512) | **0.6082** | 0.5996 (GUE) | **0.0054** | `186.1 / 512` |

#### Direct Bridge to Sparse Chebyshev Inversion (`qlsp_chebyshev.py`, $n = 8$, $\kappa = 8$, budget $M = 32 / 256$)

| QLSP Matrix Family | Bulk $\langle r \rangle$ | Eigenstate $\mathrm{IPR}$ | Resolvent $A^{-1}|0^n\rangle$ $\mathrm{IPR}$ | Chebyshev Top-$M$ ($M=32$) Rel. Error | Physical Mechanism |
|---|---:|---:|---:|---:|---|
| Anderson-Localized Pauli QLSP ($W=6, \Gamma=0.15$) | 0.4086 | 0.6265 | **0.9986** | **0.00%** | Static Fock-space Anderson localization |
| Regime-I Frustrated 2-Local (`qlsp_chebyshev.py`) | 0.5287 | 0.0164 | **0.9051** | **3.83%** | Ergodic bulk, yet gapped Euclidean Green's-function localization around $|0^n\rangle$ |
| Regime-II Bipartite Expander (`qlsp_chebyshev.py`) | 0.2284* | 0.0164 | **0.0710** | **52.38%** | Indefinite delocalized expander walk defeating local truncation |

*\*Raw spectrum of bipartite $A = \alpha Z_0 + \beta X_0 \otimes M$ has 2-fold chiral pairing degeneracy.*

### 2.2 Synthetic Magnetic-Flux Cooperon Test: $|\langle 0^n | U(\theta)^T U(\theta) | 0^n \rangle|^2$

Threading intermediate diagonal flux $D_t(\theta) = \exp(i\theta \sum_j \alpha_{t,j} Z_j)$ breaks time-reversal symmetry ($D_t^T = D_t \neq D_t^\dagger$), doubling the Aharonov-Bohm loop phase in $\langle 0^n | U(\theta)^T U(\theta) | 0^n \rangle = \sum_x \psi_T(x;\theta)^2$:

#### Discrete Circuit Cooperon Curves (depth $T = 12$, averaged over 20 random seeds)

| $n$ (Drude $2^{-n}$) | Circuit Regime | $\mathrm{IPR}(\theta=0)$ | $\theta = 0.00$ | $\theta = 0.02$ | $\theta = 0.05$ | $\theta = 0.10$ | $\theta = 0.15$ | $\theta = 0.20$ | $\theta = 0.30$ |
|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|
| **8** (`0.0039`) | Chaotic `{Toffoli, H}` | 0.0231 | `1.0000` | `0.9002` | `0.5252` | `0.0993` | `0.0263` | `0.0177` | **`0.0059`** |
| **8** (`0.0039`) | Anderson-Localized | 0.8037 | `1.0000` | `0.9953` | `0.9734` | `0.9190` | `0.8711` | `0.8409` | **`0.8273`** |
| **8** (`0.0039`) | Classical `{Toffoli}` | 1.0000 | `1.0000` | `1.0000` | `1.0000` | `1.0000` | `1.0000` | `1.0000` | **`1.0000`** |
| **10** (`0.0010`) | Chaotic `{Toffoli, H}` | 0.0063 | `1.0000` | `0.8733` | `0.4405` | `0.0581` | `0.0082` | `0.0029` | **`0.0027`** |
| **10** (`0.0010`) | Anderson-Localized | 0.7426 | `1.0000` | `0.9937` | `0.9637` | `0.8868` | `0.8173` | `0.7774` | **`0.7726`** |
| **10** (`0.0010`) | Classical `{Toffoli}` | 1.0000 | `1.0000` | `1.0000` | `1.0000` | `1.0000` | `1.0000` | `1.0000` | **`1.0000`** |

#### Diffusive Depth Scaling ($\theta_{1/2}\sqrt{T}$, Chaotic `{Toffoli, H}`, $n = 8$, 20 seeds)

Theoretical delocalized diffusive Cooperon decay law $P(\theta) \approx e^{-4 n T \theta^2} + O(2^{-n})$ predicts $\theta_{1/2}\sqrt{T} = \sqrt{\frac{\ln 2}{4 n}} = \mathbf{0.1472}$ at $n = 8$:

| Depth $T$ | Half-Decay Flux $\theta_{1/2}$ | $\theta_{1/2}\sqrt{T}$ | $P(\theta = 0.05)$ | $P(\theta = 0.20)$ |
|---:|---:|---:|---:|---:|
| 6 | 0.0826 | **0.2023** | 0.7645 | 0.0655 |
| 12 | 0.0520 | **0.1800** | 0.5252 | 0.0177 |
| 24 | 0.0333 | **0.1632** | 0.2191 | 0.0102 |

#### Continuous-Time Hamiltonian Plaquette-Flux Cooperon Echo ($n = 7$, $t = 5.0$, 6 seeds, Drude $2^{-7} = 0.0078$)

| Hamiltonian Regime | $\mathrm{IPR}(\phi=0)$ | $\phi=0.00$ | $\phi=0.05$ | $\phi=0.10$ | $\phi=0.20$ | $\phi=0.30$ | $\phi=0.50$ | $\phi=0.70$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Anderson-localized ($W=8, \Gamma=0.15$) | 0.7626 | `1.0000` | `0.9987` | `0.9948` | `0.9797` | `0.9554` | `0.8856` | **`0.8003`** |
| Ergodic ($W=1, \Gamma=1.2$) | 0.0303 | `1.0000` | `0.9289` | `0.7563` | `0.3984` | `0.1908` | `0.0501` | **`0.0170`** |

### 2.3 Duality-Covariant Single-Qubit Clifford Frame-Minimized Branching

Because the 24-element projective single-qubit Clifford group modulo its 8-element monomial subgroup $\langle X, Z, S\rangle$ (which preserves $\|U\|_{\infty\to\infty}$) has exact size **3**, minimizing $\ell_1$ row norm over $\mathcal{F}_1^{\otimes n} = \{I, H, H S^\dagger\}^{\otimes n}$ ($3^n$ frames) exhausts all single-qubit stabilizer basis changes.

Notice analytically: $H^{\otimes 3}\,\mathrm{Toffoli}\,H^{\otimes 3} = I - 2|--1\rangle\langle --1|$ has exact raw $\ell_1$ row norm $\mathbf{2.0000}$ (never $2^n$; Cauchy-Schwarz bounds every $n$-qubit unitary by $\|U\|_{\infty\to\infty} \le 2^{n/2}$), which triggers a false positive $\Psi_{\mathsf{BQP}} = 0.9629 > 0$ in the naive computational-basis functional from `kloosterman_triple.py`. Frame minimization eliminates every disguised classical circuit in this table while leaving the universal $\{\mathrm{Toffoli}, H\}$ examples positive:

| Unitary Circuit | Raw $\|U\|_{\infty\to\infty}$ | Frame-Min $\|F U F^\dagger\|_{\infty\to\infty}$ | Optimal Frame $F^*$ | Magic $M_2$ | Majorana Leakage | Naive $\Psi_{\mathsf{BQP}}$ | Covariant $\Psi_{\mathsf{BQP}}^{\mathrm{cov}}$ |
|---|---:|---:|---|---:|---:|---:|---:|
| Classical `Toffoli` ($Z$-basis, $n=3$) | 1.0000 | **1.0000** | `(I, I, I)` | 1.5406 | 0.6250 | 0.0000 | **0.0000** |
| Disguised `X`-basis `Toffoli` ($H^{\otimes 3}\mathrm{Toff}H^{\otimes 3}$) | **2.0000** | **1.0000** | `(I, H, I)`* | 1.5406 | 0.6250 | **0.9629** (FP!) | **0.0000** |
| Disguised `Y`-basis `Toffoli` ($(SH)^{\otimes 3}\mathrm{Toff}(HS^\dagger)^{\otimes 3}$) | **2.0000** | **1.0000** | `(I, HS^dag, I)`* | 1.5406 | 0.6250 | **0.9629** (FP!) | **0.0000** |
| Disguised `X`-basis 3-Toffoli ($n=3$) | **2.0000** | **1.0000** | `(H, H, H)` | 3.3561 | 0.8750 | **2.9366** (FP!) | **0.0000** |
| Disguised Mixed-basis 3-Toffoli ($n=3$) | **2.5000** | **1.0000** | `(H, I, HS^dag)` | 3.3561 | 0.8646 | **4.3525** (FP!) | **0.0000** |
| **Universal `{Toffoli, H}` ($n=3$)** | 2.0000 | **2.0000** | `(I, I, I)` | 3.0811 | 0.9375 | 2.8886 | **2.8886** |
| Disguised `X`-basis 4-Toffoli ($n=4$, 81 frames) | **3.0000** | **1.0000** | `(H, H, H, H)` | — | — | — | **0.0000** (branch = 0) |
| **Universal `{Toffoli, H}` ($n=4$, 81 frames)** | 3.0000 | **2.0000** | `(I, H, H, H)` | — | — | — | **strictly > 0** (branch = 1.0) |

*\*Because $CCZ$ is symmetric in all three qubits, both `(H, H, H)` and single-qubit `H` on a control restore a classical Toffoli gate (`branching = 0.0`); multi-Toffoli circuits break this symmetry and pin the unique disguising frame.*

---

## Structural Takeaway: Four Known Classical `P` Islands & Cooperon Numerics

Combining `kloosterman_triple.py` with `sporadic_physics.py`, the probes exhibit **four** known classical polynomial-time families inside $U(D)$:
1. **Basis-Covariant Reversible / MASA** ($\exists F \in \mathrm{Cl}_1^{\otimes n}$ with zero $\ell_1$ branching) — flux-insensitive single-path dynamics ($P_{\mathrm{echo}}(\theta) \equiv 1$);
2. **Qubit Clifford / Stabilizer** ($M_2^{(2)} = 0$, e.g. $r=4$ Ising) — $\mathbb{F}_2$-symplectic linear algebra;
3. **1D Free-Fermion Matchgates** (Majorana leakage $= 0$, $r=4$ continuous $\mathfrak{so}(n)$ Lie collapse);
4. **Odd-Prime Qutrit Clifford / Metaplectic Weil** ($M_2^{(3)} = 0$, Gross Discrete Wigner non-negativity, $r=6$ $SU(2)_4$ braids with $\dim V_{2m+2, 2} = 3^m$ and discrete $\mathbb{F}_3$-symplectic locking despite full $\mathfrak{su}(3^m)$ continuous Lie algebra; Freedman–Larsen–Wang, Rowell–Strong–Wang, Hastings–Nayak–Wang).

In these numerics, the sampled circuits outside all four families and outside Fock-space Anderson / gapped-resolvent localization show delocalized, time-reversal-sensitive echo behavior on the $2^n$-vertex Fock hypercube: small midpoint amplitudes ($|\psi(x)| \sim 2^{-n/2}$, $\mathrm{IPR} = O(2^{-n})$), GOE/GUE level repulsion ($\langle r \rangle \approx 0.531 \to 0.600$), non-zero stabilizer magic / Wigner negativity, and fast collapse of the backscattering echo under small time-reversal-breaking flux $\theta \sim (n T)^{-1/2}$. This is a correlation observed on examples, not a characterization of `PromiseBQP`.
