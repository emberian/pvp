# Empirical & Algebraic Probe of `TL_n(phi) / <JW_4>` Skein Compression vs. Disguised Fibonacci Echoes

**Branch:** `probe/tl-jw4`  
**Code:** `src/pvp_core/tl_probe.py`, `experiments/tl_jw4_probe.py`, `tests/test_tl_probe.py`  
**Reproduce:** `PYTHONPATH=src python3 experiments/tl_jw4_probe.py` (103s, deterministic seed `20261205`) and `PYTHONPATH=src python3 tests/test_tl_probe.py`

---

## 1. Executive Verdict on Blueprint 1 (`TL_n(phi) / JW_4 = 0` Renormalization)

**Refutation of low-bond-dimension MPO compression and exact symbolic `TL_n(phi)/<JW_4>` rewriting as a `PromiseP = PromiseBQP` collapse mechanism.**

While quotienting the Catalan algebra $TL_n(\phi)$ ($\dim = C_n \sim 4^n$) by the negligible 4-strand Jones-Wenzl ideal $\langle JW_4 \rangle$ dramatically compresses the ambient representation space to the unitary $A_4$ Fibonacci path algebra ($\dim V_n = F_{n+1} \sim \phi^n / \sqrt{5}$, exact Markov-weighted MPO gates of bond dimension 2), **two independent barriers block polynomial-time classical simulation** across the Three-Class Braid Gauntlet:

1. **Volume-Law Operator Entanglement Barrier (kills MPO/SVD compression):**  
   Even modulo $JW_4 = 0$, the exact operator Schmidt rank of a generic $n$-strand unitary in $TL_n(\phi)/\langle JW_4 \rangle$ grows exponentially as $\chi_{\max}(n) = \Theta(\phi^n)$ (reaching $64$ at $n=10$), with effective Schmidt rank $R_{\mathrm{eff}}(n) \approx 0.56\,\chi_{\max}(n)$ and linear volume-law operator entanglement entropy $S_{\mathrm{op}}(n) \approx n \ln\phi - 1.08$ nats. Any polynomial bond-dimension cap $\chi \ll \chi_{\max}(n)$ irreversibly loses norm ($\|M\|_F \to 0$) during scrambling and fails to refocus echo braids (`err > 0.30` even at $\chi = 32 = \chi_{\max}/2$ on $n=10$, and `err > 0.90` at $\chi = 4, 8$).

2. **Exact-Kernel vs. Galois-Hyperbolic Near-Kernel Barrier (kills white-box symbolic normalizers):**  
   - **Family B (Artin-scrambled unknots $b = 1 \in B_n$)** is completely collapsed to `[]` in `< 7 ms` by classical **Dehornoy handle reduction**, even when forward/midpoint MPO fails (`err = 0.993` at $n=10, \chi=4$).
   - **Family C1 (Exact kernel of $B_n \to TL_n(\phi)/\langle JW_4 \rangle$, $b \neq 1 \in B_n$)** defeats Dehornoy 100% of the time, is mostly collapsed by a white-box symbolic `TL_n(phi)` normalizer (combining cyclic Dehornoy, commuting $\sigma_i^{10} = 1$ reduction, and 3/4-strand local kernel deletion) on $\sigma_i^{10}$ (18/18) and $(\Delta_3^2)^5$ (5/6), yet already exhibits a **5-strand non-semisimple Jordan-block kernel element** $(\Delta_5^2)^5 \in \ker(\rho_{\mathrm{Fib}_5}) \setminus \ker(\rho_{TL_5})$ that resists 4-strand local rewriting (0/6).
   - **Family C2 (Solovay-Kitaev Near-Kernel & Disguised Fibonacci Echoes)** defeats **every** classical strategy simultaneously: Dehornoy (0/16), cyclic symbolic `TL_n(phi)/<JW_4>` normalizer (0/16), forward MPO (`err = 0.304–0.986` at $n=10$), raw midpoint MPO (`err = 0.301–0.984` at $n=10$), and—on two-stage echoes $E_1 E_2$—even cosine-normalized midpoint MPO (`|cos_Y|` drops from `0.907` to `0.103` at $\chi=4$, `0.259` at $\chi=8$, `0.556` at $\chi=16$).

---

## 2. Exact Algebraic Findings & Theorem Candidates

### Theorem 1 (Exact Bipartite Fibonacci MPO & Exponential Bond-Dimension Ceiling)
In the $A_4$ path model (`0 -- 1 -- 2 -- 3`) of $TL_n(\phi)/\langle JW_4 \rangle$, every length-$n$ walk $w = (v_0=0, v_1=1, v_2, \dots, v_n)$ satisfies $v_k \equiv k \pmod 2$. Encoding each active vertex $v_{p+2}$ ($p = 0, \dots, n-2$) by the single bit
$$s_p = \begin{cases} 0 & v_{p+2} \in \{0, 3\}\; (\Delta = 1), \\ 1 & v_{p+2} \in \{1, 2\}\; (\Delta = \phi), \end{cases}$$
identifies `FibonacciRep(n)` with the $(n-1)$-qubit golden chain forbidding $(s_p, s_{p+1}) = (0, 0)$ (dimension $D_n = F_{n+1}$). In this basis:
1. Every braid generator $\sigma_i^{\pm 1}$ is a **bond-dimension-2** local MPO gate (1-site diagonal for $i=0$, 2-site for $i=1$, 3-site diagonally controlled on $s_{i-2}, s_i$ for $i \ge 2$).
2. The final bit $s_{n-2}$ (encoding $v_n$) is conserved by every $\sigma_i$, so the Markov weight $W = \mathrm{diag}\!\left(\sqrt{\Delta_{s_{n-2}}/\phi^n}\right)$ commutes with $\rho_{\mathrm{Fib}}(B_n)$. Evolving $M = W \cdot U$ preserves exact unit Frobenius norm $\|M\|_F = \|U\|_{\mathrm{Markov}} = 1$, and mixed-canonical SVD truncation minimizes the exact Markov Hilbert-Schmidt error $\|U - \tilde U\|_{\mathrm{Markov}}$.
3. Across cut $c \in \{1, \dots, n-2\}$ ($c$ sites left, $r = n - 1 - c$ sites right), the exact operator Schmidt rank of a generic unitary in $\mathrm{End}(V_{n,0}) \oplus \mathrm{End}(V_{n,1})$ is
   $$\mathrm{rank}_c(n) = \min\!\left(F_{c+2}^2,\; F_r^2 + F_{r+1}^2\right) = \min\!\left(F_{c+2}^2,\; F_{2r+1}\right),$$
   giving $\chi_{\max}(n) = (5, 9, 13, 25, 34, 64, 89, 169)$ for $n = 5..12$, asymptotically $\chi_{\max}(n) = \Theta(\phi^n)$.

*Verified numerically to machine precision (`< 4e-14` dense matrix error, `< 1e-15` trace error, exact integer bond ranks) in `tests/test_tl_probe.py`.*

---

### Theorem 2 (Four-Tier Strict Separation of Braid Kernels at $r = 5$, $\delta = \phi$)
For $n \ge 5$, the sequence of representations $B_n \twoheadrightarrow \rho_{TL}(B_n) \subset TL_n(\phi) \twoheadrightarrow \rho_{\mathrm{Fib}}(B_n) \subset TL_n(\phi)/\langle JW_4 \rangle$ yields **strict inclusions**:
$$\{1\} \;\subsetneq\; \langle\!\langle \sigma_1^{10} \rangle\!\rangle \;\subsetneq\; \ker(B_n \to TL_n(\phi)) \;\subsetneq\; \ker(B_n \to \mathrm{Fib}_n) \;\subsetneq\; \mathrm{NearKer}_\varepsilon(\rho_{\mathrm{Fib}_n}),$$
with explicit exact witnesses verified in $\mathbb{Z}[\zeta_{10}]$:

| Boundary Separated | Explicit Witness $b$ | Exact Proof / Behavior |
|---|---|---|
| $\{1\} \subsetneq \langle\!\langle \sigma_1^{10} \rangle\!\rangle$ | $\sigma_1^{10}$ | $\sigma_1$ has eigenvalues $A = z^3$ and $-z = z^6$ (order 10); $\sigma_1^{10} = 1$ in $TL_n(\phi)$ while $\mathrm{writhe} = 10 \neq 0$ in $B_n$. |
| $\langle\!\langle \sigma_1^{10} \rangle\!\rangle \subsetneq \ker(\rho_{TL})$ | $(\Delta_3^2)^5 = (\sigma_1 \sigma_2)^{15}$ | Exact $1$ in $TL_4(\phi)$; in reduced Burau rep at $t = e^{i\pi/5}$, $\sigma_1^{10} = \sigma_2^{10} = I_2$ yet $(\Delta_3^2)^5 = t^{15} I_2 = -I_2 \neq I_2$. |
| $\ker(\rho_{TL}) \subsetneq \ker(\rho_{\mathrm{Fib}})$ | $(\Delta_5^2)^5 = (\sigma_1\sigma_2\sigma_3\sigma_4)^{25}$ | Exact $I$ in `FibonacciRep(5)` (modulo $JW_4=0$), yet in $TL_5(\phi)$, $\rho_{TL}((\Delta_5^2)^5) = 1 + N$ with **$N \neq 0$, $N^2 = 0$, $N \in \mathrm{Rad}_{\mathrm{Markov}}(TL_5(\phi)) = \langle JW_4 \rangle$**. Hence $((\Delta_5^2)^5)^k = 1 + k N$ has **infinite order** in $TL_5(\phi)$ (a genuine non-semisimple $2 \times 2$ Jordan block gluing spin $j=3$ and $j=5$!). |
| $\ker(\rho_{\mathrm{Fib}}) \subsetneq \mathrm{NearKer}_\varepsilon$ | `w1` (len 14), `SK pair0` (len 18), `[w1, s1 w1 s1^-1]` (len 52) | Operator distance $0.1856, 0.0709, 0.0513$ from $I$ in `Fib(3)` (and identically in `Fib(n)` at every shift!), non-trivial in $TL_3(\phi)$ and **infinite order** in $\rho_{\mathrm{Fib}}(B_3)$. |

---

### Theorem 3 (Galois Hyperbolic Obstruction in $\mathbb{Z}[\zeta_{10}]$)
Under the Galois automorphism $\tau: \mathbb{Z}[\zeta_{10}] \to \mathbb{Z}[\zeta_{10}]$ sending $\zeta_{10} \mapsto \zeta_{10}^3$ (so $\phi \mapsto -\phi^{-1}$), the compact unitary 2D irrep of $B_3$ maps to the discrete faithful hyperbolic triangle group $\Delta(2,3,10) \subset SU(1,1) \cong SL(2,\mathbb{R})$. For any 3-strand word $w$ of writhe $\equiv 0 \pmod{10}$ with $\rho_{\mathrm{Fib}_3}(w) \neq I$ and $\|\rho_{\mathrm{Fib}_3}(w) - I\|_{\mathrm{op}} = \varepsilon$:
$$\big|(\mathrm{tr}_{2D}(w) - 2) \cdot (\tau(\mathrm{tr}_{2D}(w)) - 2)\big| \in \mathbb{Z}_{\ge 1} \;\implies\; |\tau(\mathrm{tr}_{2D}(w)) - 2| \ge \frac{1}{\varepsilon^2}.$$
Hence:
1. Every sufficiently tight non-exact $\varepsilon$-near-identity ($\varepsilon < 1/2$) is **strictly hyperbolic** ($|\tau(\mathrm{tr}_{2D}(w))| > 2$) in $\Delta(2,3,10)$, hence has **infinite order** in $\rho_{\mathrm{Fib}}(B_3)$—proving no finite-order or exact algebraic quotient relation of $TL_n(\phi)/\langle JW_4 \rangle$ can collapse it.
2. Its exact $\mathbb{Z}[\zeta_{10}]$ integer coefficients explode as $\Omega(\varepsilon^{-2})$:

| Witness Word (3-strand) | Length | Exact $\mathrm{tr}_{2D}$ in $\mathbb{Z}[\phi]$ | Exact $\|\rho - I\|_{\mathrm{op}}$ | Galois Conjugate $\tau(\mathrm{tr}_{2D})$ | Exact Norm $N(\mathrm{tr}_{2D}-2)$ |
|---|---:|---|---:|---:|---:|
| `w1` | 14 | $2 - \phi^{-7} = 10 - 13\phi^{-1}$ | $\phi^{-7/2} = 0.185585$ | $2 + \phi^{7} \approx +31.034$ | $-1$ |
| `SK pair0` (`g + g_tilde_inv`) | 18 | $2 - \phi^{-11} = 57 - 89\phi^{-1}$ | $\phi^{-11/2} = 0.070887$ | $2 + \phi^{11} \approx +201.005$ | $-1$ |
| `[w1, s1 w1 s1^-1]` | 52 | $-63556 + 102839\phi^{-1}$ | $0.051293$ | $-229952.997$ | $+605$ |

This exact unit-norm law explains the sharp spectral floor $\phi^{-11/2} = 0.0708872344$ observed across our 280-pair length-18..20 Solovay-Kitaev approximate-inverse bank!

---

## 3. Empirical Tables (`n = 5..10`, `chi = 4, 8, 16, 32`)

### Table 1: Exact Operator Schmidt Spectrum & Volume-Law Barrier (Random Scrambling Braid, $t = 30n$)

| $n$ | `Fib` dim $F_{n+1}$ | $\phi^n$ | Exact $\chi_{\max}(n)$ | Observed Rank | Effective Rank $R_{\mathrm{eff}}$ | $S_{\mathrm{op}}$ (nats) | Retained $\|M\|_F^2$ at $\chi=4$ | $\chi=8$ | $\chi=16$ | $\chi=32$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 5 | 8 | 11.09 | 5 | 5 | 3.3 | 1.370 | 0.944 | 1.000 | 1.000 | 1.000 |
| 6 | 13 | 17.94 | 9 | 9 | 5.8 | 1.905 | 0.761 | 0.992 | 1.000 | 1.000 |
| 7 | 21 | 29.03 | 13 | 13 | 8.3 | 2.277 | 0.610 | 0.891 | 1.000 | 1.000 |
| 8 | 34 | 46.98 | 25 | 25 | 13.6 | 2.788 | 0.421 | 0.695 | 0.951 | 1.000 |
| 9 | 55 | 76.01 | 34 | 34 | 21.2 | 3.225 | 0.296 | 0.514 | 0.790 | 0.995 |
| 10 | 89 | 122.99 | 64 | 64 | 34.2 | 3.730 | 0.199 | 0.357 | 0.598 | 0.869 |

*Linear slope of $S_{\mathrm{op}}(n)$ from $n=5$ to $10$ is $0.472$ nats/strand vs. $\ln\phi = 0.481$ nats/strand (full volume law).*

---

### Table 2: Family A — Chaotic Random Braids (The "Output 0" False-Positive Trap)

Because $\rho_{\mathrm{Fib}}(B_n)$ is dense in $\prod_{v_n} SU(V_{n,v_n})$, Haar-random braids concentrate at RMS $\sqrt{1+\phi^2}/\phi^n \approx 1.902\,\phi^{-n}$ (decaying as $\phi^{-n}$, even faster than $\phi^{-n/2}$!):

| $n$ | Haar Theory $\frac{\sqrt{1+\phi^2}}{\phi^n}$ | RMS ($t=40$) | RMS ($t=80$) | RMS ($t=160$) | `t=120` "Output 0" Err | MPO Err ($\chi=4$) | MPO Err ($\chi=8$) | MPO Err ($\chi=16$) | MPO Err ($\chi=32$) | MPO $\|M\|_F$ ($\chi=8$) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 5 | 0.1715 | 0.1241 | 0.1446 | 0.2136 | 0.2154 | 0.1369 | 0.0000 | 0.0000 | 0.0000 | 1.000 |
| 6 | 0.1060 | 0.1149 | 0.1031 | 0.0997 | 0.1848 | 0.1234 | 0.0348 | 0.0000 | 0.0000 | 0.898 |
| 7 | 0.0655 | 0.0812 | 0.0672 | 0.0558 | 0.0431 | 0.0349 | 0.0690 | 0.0000 | 0.0000 | 0.662 |
| 8 | 0.0405 | 0.0539 | 0.0381 | 0.0335 | 0.0288 | 0.0280 | 0.0201 | 0.0208 | 0.0000 | 0.394 |
| 9 | 0.0250 | 0.0270 | 0.0215 | 0.0224 | 0.0192 | 0.0153 | 0.0190 | 0.0087 | 0.0018 | 0.328 |
| 10 | 0.0155 | 0.0171 | 0.0140 | 0.0157 | 0.0141 | 0.0138 | 0.0083 | 0.0070 | 0.0019 | 0.422 |

**Takeaway:** Low MPO error on random braids is a pure mirage: at $n=10$, "always output 0" already achieves additive error `0.0141`, and low-$\chi$ MPO mimics it only because SVD truncation collapses $\|M\|_F$ toward `0`!

---

### Table 3: Family B — Artin-Scrambled Braid Unknots ($b = 1 \in B_n$, Exact Trace $= 1.0000$)

Mean over 3 seeded trials per $n$ (`half_len = max(55, 14n)`, 320 Artin/commutation scramble moves; naive free reduction leaves length `150–303`):

| $n$ | Mean Len | Dehornoy Final Len | Dehornoy Time | Fwd MPO Err ($\chi=4$) | $\chi=8$ | $\chi=16$ | $\chi=32$ | Mid Raw Err ($\chi=8$) | $\chi=16$ | $\chi=32$ | Mid Cos Err ($\chi=4$) | $\chi=8$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 5 | 150.0 | **0** (3/3) | 0.9 ms | 0.336 | 0.000 | 0.000 | 0.000 | 0.000 | 0.000 | 0.000 | 0.075 | 0.000 |
| 6 | 164.7 | **0** (3/3) | 0.8 ms | 0.723 | 0.066 | 0.000 | 0.000 | 0.066 | 0.000 | 0.000 | 0.106 | 0.006 |
| 7 | 202.0 | **0** (3/3) | 1.3 ms | 0.893 | 0.418 | 0.000 | 0.000 | 0.412 | 0.000 | 0.000 | 0.303 | 0.038 |
| 8 | 239.3 | **0** (3/3) | 6.6 ms | 0.964 | 0.842 | 0.329 | 0.000 | 0.877 | 0.341 | 0.000 | 0.544 | 0.358 |
| 9 | 275.3 | **0** (3/3) | 4.1 ms | 0.982 | 0.915 | 0.502 | 0.010 | 0.922 | 0.500 | 0.011 | 0.611 | 0.339 |
| 10 | 303.3 | **0** (3/3) | 3.4 ms | **0.993** | **0.967** | **0.817** | **0.340** | **0.972** | **0.800** | **0.338** | **0.818** | **0.354** |

**Takeaway:** Forward and raw midpoint MPO lose coherence in the middle of $w$ and fail catastrophically at $n=8..10$ (`err = 0.817` at $\chi=16$ and `0.340` at $\chi=32$ on $n=10$), while **Dehornoy handle reduction** instantly collapses every single scrambled unknot to `[]` in `< 7 ms`.

---

### Table 4: Family C1 — Exact Kernel of $B_n \to TL_n(\phi)/\langle JW_4 \rangle$ ($b \neq 1 \in B_n$, Exact Trace $= 1.0000$)

Subtypes: `C1a` = 1–3 scrambled conjugates of $\sigma_i^{10}$; `C1b` = scrambled conjugate of $(\Delta_3^2)^5$; `C1c` = scrambled conjugate of 5-strand Jordan-block $(\Delta_5^2)^5 \in \ker(\rho_{\mathrm{Fib}}) \setminus \ker(\rho_{TL})$.

| $n$ | Subtype | Init Len | Dehornoy Len | SymTL Final Len | SymTL Collapsed? | Fwd MPO Err ($\chi=4$) | $\chi=8$ | $\chi=16$ | $\chi=32$ |
|---:|---|---:|---:|---:|:---:|---:|---:|---:|---:|
| 5 | `C1a-s10-2c` | 104 | 84 | **0** | YES | 0.305 | 0.000 | 0.000 | 0.000 |
| 5 | `C1b-D3^10` | 112 | 180 | **0** | YES | 0.332 | 0.000 | 0.000 | 0.000 |
| 5 | `C1c-D5^10` | 164 | 160 | 142 | **NO** | 0.350 | 0.000 | 0.000 | 0.000 |
| 7 | `C1a-s10-2c` | 134 | 140 | **0** | YES | 0.789 | 0.319 | 0.000 | 0.000 |
| 7 | `C1b-D3^10` | 144 | 188 | **0** | YES | 0.920 | 0.556 | 0.000 | 0.000 |
| 7 | `C1c-D5^10` | 184 | 174 | 156 | **NO** | 0.842 | 0.217 | 0.000 | 0.000 |
| 8 | `C1a-s10-1c` | 142 | 138 | **0** | YES | 0.951 | 0.687 | 0.131 | 0.000 |
| 9 | `C1b-D3^10` | 178 | 318 | **0** | YES | 0.921 | 0.776 | 0.324 | 0.003 |
| 9 | `C1c-D5^10` | 212 | 202 | 136 | **NO** | 0.921 | 0.644 | 0.108 | 0.000 |
| 10 | `C1a-s10-1c` | 164 | 182 | **0** | YES | 0.954 | 0.803 | 0.207 | 0.000 |
| 10 | `C1a-s10-2c` | 172 | 124 | **0** | YES | 0.975 | 0.892 | 0.331 | 0.004 |
| 10 | `C1b-D3^10` | 198 | 210 | **0** | YES | 0.937 | 0.202 | 0.000 | 0.000 |
| 10 | `C1c-D5^10` | 228 | 322 | 100 | **NO** | 0.978 | 0.858 | 0.451 | 0.024 |

*Summary across all 30 C1 trials (`n=5..10`): Dehornoy collapsed **0/30**; `symbolic_tl_reduce` collapsed **18/18** `C1a` ($\sigma_i^{10}$), **5/6** `C1b` ($(\Delta_3^2)^5$), and **0/6** `C1c` (5-strand Jordan-block $(\Delta_5^2)^5$).*

---

### Table 5: Family C2 — The Killer Test: Solovay-Kitaev Near-Kernel & Disguised Fibonacci Echoes

All paired YES (`|tr| >= 0.89`) vs. NO (`|tr| <= 0.17`) instances are **outside** $\ker(B_n \to \mathrm{Fib}_n)$ (Galois hyperbolic!).

#### Table 5A: `C2a` — Pure Non-Algebraic Brick-Wall Disguised Echoes (0% Exact Inverses Anywhere!)

Every 3-strand gate $g_j$ in $V$ is inverted by a **non-algebraic** approximate inverse $\tilde g_j^{\mathrm{inv}}$ ($\|\rho(\tilde g_j^{\mathrm{inv}} g_j) - I\|_{\mathrm{op}} = \phi^{-11/2} = 0.0709$, Dehornoy length $\ge 16$).

| $n$ | Layers | Len (Y) | Exact $|Y|$ | Exact $|N|$ | Dehornoy | SymTL | Fwd Err ($\chi=4$) | $\chi=8$ | $\chi=16$ | $\chi=32$ | Fwd $|Y|$ ($\chi=16,32$) | Mid Raw Err ($\chi=16,32$) | Mid Cos $|Y|$ ($\chi=4,8,16,32$) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|---|---|
| 5 | 6 | 240 | 0.9641 | 0.1691 | 320 | 238 | 0.336 | 0.000 | 0.000 | 0.000 | 0.964, 0.964 | 0.000, 0.000 | 0.903, 0.964, 0.964, 0.964 |
| 6 | 6 | 240 | 0.9811 | 0.0775 | 336 | 230 | 0.825 | 0.158 | 0.000 | 0.000 | 0.981, 0.981 | 0.000, 0.000 | 0.604, 0.936, 0.981, 0.981 |
| 7 | 8 | 454 | 0.9661 | 0.0535 | 526 | 452 | 0.909 | 0.585 | 0.000 | 0.000 | 0.966, 0.966 | 0.000, 0.000 | 0.563, 0.824, 0.966, 0.966 |
| 8 | 8 | 468 | 0.9502 | 0.0265 | 702 | 448 | 0.917 | 0.781 | 0.288 | 0.000 | 0.663, 0.950 | 0.295, 0.000 | 0.251, 0.792, 0.903, 0.950 |
| 9 | 10 | 768 | 0.9280 | 0.0243 | 846 | 760 | 0.917 | 0.892 | 0.714 | 0.069 | 0.214, 0.859 | 0.722, 0.084 | 0.419, 0.513, 0.717, 0.905 |
| 10 | 10 | 782 | **0.9274** | **0.0108** | **1210** | **752** | **0.920** | **0.906** | **0.776** | **0.327** | **0.151, 0.601** | **0.776, 0.350** | 0.237, 0.359, 0.699, 0.850 |

#### Table 5B: `C2b` — Conjugated Solovay-Kitaev Iterated Commutators (`[w1, s1 w1 s1^-1]` + SK Outer Lock)

| $n$ | Len (Y) | Exact $|Y|$ | Exact $|N|$ | Dehornoy | SymTL | Fwd Err ($\chi=4$) | $\chi=8$ | $\chi=16$ | $\chi=32$ | Mid Raw Err ($\chi=8,16,32$) | Mid Cos $|Y|$ ($\chi=4,8,16,32$) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|---|
| 5 | 298 | 0.9943 | 0.1392 | 316 | 272 | 0.365 | 0.000 | 0.000 | 0.000 | 0.000, 0.000, 0.000 | 0.946, 0.994, 0.994, 0.994 |
| 6 | 336 | 0.9911 | 0.0507 | 474 | 320 | 0.837 | 0.226 | 0.000 | 0.000 | 0.249, 0.000, 0.000 | 0.834, 0.939, 0.991, 0.991 |
| 7 | 364 | 0.9929 | 0.0565 | 438 | 304 | 0.895 | 0.637 | 0.000 | 0.000 | 0.636, 0.000, 0.000 | 0.641, 0.832, 0.993, 0.993 |
| 8 | 442 | 0.9926 | 0.0196 | 514 | 366 | 0.971 | 0.880 | 0.363 | 0.000 | 0.892, 0.367, 0.000 | 0.540, 0.696, 0.944, 0.993 |
| 9 | 470 | 0.9905 | 0.0208 | 404 | 382 | 0.985 | 0.972 | 0.807 | 0.078 | 0.970, 0.791, 0.080 | 0.358, 0.674, 0.884, 0.987 |
| 10 | 500 | **0.9896** | **0.0077** | **608** | **418** | **0.986** | **0.970** | **0.807** | **0.342** | **0.966, 0.810, 0.350** | 0.656, 0.610, 0.817, 0.942 |

#### Table 5C: `C2c` — Two-Stage Disguised Echoes $E_1 E_2$ (Defeats Even Cosine-Normalized Midpoint MPO!)

On a single centered echo, cosine renormalization $\langle M_2, M_1 \rangle / (\|M_2\|\|M_1\|)$ partially masks norm loss because $M_1$ and $M_2$ approximate the same intermediate unitary at the cut. Composing two independent disguised echoes $E_1 \cdot E_2$ forces **both** halves through independent volume-law scrambling bottlenecks, collapsing **even cosine-normalized midpoint MPO**:

| $n$ | Len (Y) | Exact $|Y|$ | Exact $|N|$ | Dehornoy | SymTL | Fwd Err ($\chi=4,8,16,32$) | Mid Raw Err ($\chi=4,8,16,32$) | Mid Cos $|Y|$ ($\chi=4,8,16,32$) | Mid Cos $|N|$ ($\chi=4,8,16,32$) |
|---:|---:|---:|---:|---:|---:|---|---|---|---|
| 7 | 696 | 0.9275 | 0.0555 | 808 | 678 | 0.883, 0.621, 0.000, 0.000 | 0.903, 0.754, 0.000, 0.000 | 0.373, 0.528, 0.927, 0.927 | 0.249, 0.043, 0.055, 0.055 |
| 8 | 698 | 0.9101 | 0.0156 | 1220 | 678 | 0.883, 0.763, 0.280, 0.000 | 0.890, 0.785, 0.274, 0.000 | 0.324, 0.496, 0.813, 0.910 | 0.074, 0.036, 0.027, 0.016 |
| 9 | 1090 | 0.8918 | 0.0201 | 1170 | 1062 | 0.886, 0.858, 0.677, 0.065 | 0.889, 0.874, 0.668, 0.063 | 0.151, 0.295, 0.620, 0.876 | 0.065, 0.039, 0.011, 0.015 |
| 10 | 1070 | **0.9068** | **0.0034** | **1238** | **1044** | **0.903, 0.890, 0.768, 0.304** | **0.906, 0.897, 0.776, 0.301** | **0.103, 0.259, 0.556, 0.818** | 0.022, 0.028, 0.009, 0.008 |

---

## 4. Synthesis & Open Theorem Candidates

1. **Exact Complexity Diagnosis of Blueprint 1**:  
   Quotienting $TL_n(\phi)$ by $JW_4 = 0$ removes both the Catalan exponential overhead ($4^n \to \phi^n$) and genuine non-semisimple logarithmic/Jordan blocks such as $(\Delta_5^2)^5 - 1$, leaving a clean unitary golden-chain MPO algebra. However, **unitarity + universality (density in $\prod SU(V_{n,v_n})$) immediately recreates an exponential operator-entanglement barrier $\chi_{\max}(n) = \Theta(\phi^n)$** inside the quotient itself, while **Galois-hyperbolic Solovay-Kitaev near-identities** immunize high-trace echo braids against every exact algebraic or topological word-problem simplifier.

2. **Theorem Candidate A (Formal Lower Bound for Bounded-Bond MPOs on Disguised Echoes)**:  
   Prove unconditionally that for any constant-error $\varepsilon < 1/3$ additive approximation of $\mathrm{tr}_{\mathrm{Markov}}(\rho_{\mathrm{Fib}}(b))/\phi^n$ on depth-$O(n)$ 2-stage disguised Fibonacci echoes $b \in B_n$, any sequential left-to-right or midpoint-split SVD-truncated MPO must maintain bond dimension $\chi = \Omega(\phi^{\alpha n})$ (with $\alpha \to 1$ under Haar-flat scrambling).

3. **Theorem Candidate B (Non-Semisimple Radical Tower & Local Rewriting Incompleteness)**:  
   Characterize the exact minimal-strand generators of $\ker(B_n \to \mathrm{Fib}_n) / \ker(B_n \to TL_n(\phi))$ for $n \ge 5$ via the tilting-module Jordan blocks of central full twists $\Delta_{2m+1}^2$ at $r=5$, and test whether the exact word problem of $B_n / \ker(\rho_{\mathrm{Fib}_n})$ is even finitely presented (or requires unboundedly many multi-strand relations as $n$ grows).

4. **Theorem Candidate C (Approximate-Kernel Equivalence / Metrized Rewriting)**:  
   Our Galois-hyperbolic obstruction shows that *exact* symbolic rewriting fails because near-identities are infinite-order hyperbolic elements of $\Delta(2,3,10)$. Any viable white-box approach would need **metrized (approximate) peephole rewriting** (replacing small-strand blocks that are $\varepsilon$-close to $I$ in `Fib(3)`/`Fib(4)`). Yet even a metrized $k$-strand peephole rewriter is defeated once a disguised echo interleaves overlapping non-commuting gates across $> k$ strands (just like $O(1)$-local circuit obfuscation / quantum circuit equivalence, which is `QMA`-complete!).
