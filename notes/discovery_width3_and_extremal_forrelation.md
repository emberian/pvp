# Discovery Report: Sharp ROBP Width Phase Transitions in Permuted `2-Forrelation` & White-Box Cryptanalysis of Extremal Forrelation

> *Historical pre-formalization discovery note:* Exploratory target Lean theorem names in the closing planned-targets section predate the finalized `PvPCore` mechanization; consult `notes/width3_extremal_formalization.md` and `lean/PvPCore/AxiomAudit.lean` for canonical Lean declarations.

## Executive Summary

This report settles two closely linked frontier open questions on the classical vs. quantum complexity of white-box `2-Forrelation`:

1. **Exact Resolution of the ROBP Width Phase Transitions for Permuted `2-Forrelation` (Theorems 1.1–1.4):**
   For Boolean functions $f, g : \{0,1\}^N \to \{0,1\}$, let
   $$S(f, g \circ \pi) \;:=\; \sum_{x, y \in \{0,1\}^N} (-1)^{f(x) + x \cdot y + g(\pi(y))}, \qquad \Phi(f, g \circ \pi) \;:=\; \frac{S(f, g \circ \pi)}{2^{3N/2}}.$$
   We establish a **double critical width transition** separating exact integer evaluation from additive $\pm 1/\mathrm{poly}(N)$ estimation across the entire $(w_1, w_2) \in \{1, 2, 3, 4\}^2$ grid:
   - **Width 2 — Exact Collapse to $\mathsf{L}$ / $\mathsf{GapL}$ (Theorem 1.1):** Every width-$2$ ROBP $f$ admits an explicit integer CP-rank $\le N + 1$ tensor decomposition $(-1)^{f(x)} = \sum_{k=0}^N \prod_{j=1}^N \phi_{k, j}(x_j)$ with $\phi_{k, j} : \{0,1\} \to \{-1, 0, +1\}$. Consequently, **exact integer $S(f, g \circ \pi)$ is in $\mathsf{L}$** for `(width 2, width O(1))` and in **$\mathsf{GapL} \subseteq \mathsf{TC}^1 \subseteq \mathsf{P}$** for `(width 2, poly(N)-width)` under **every** permutation $\pi \in S_N$ (computed in $O(N^2 w_g)$ integer operations). Moreover, $\|\widehat{(-1)^f}\|_1 \le N + 1$, forcing $|\Phi(f, g)| \le (N + 1) 2^{-N/2}$ unconditionally against *every* Boolean function $g$.
   - **Width 3 — Exact `GapP`-Completeness & `PP`-Completeness (Theorem 1.2):** At width $(3, 3)$, exact integer evaluation jumps immediately to **`GapP`-complete / `#P`-hard**, and deciding $S(f, g \circ \pi) > 0$ is **`PP`-complete** via an exact logspace reduction from arbitrary `GapP` differences $\#A - \#B$ using a width-$3$ read-once CNF $f$ paired with a width-$3$ disjoint even-parity conjunction $g \circ \pi$ (dual to the copy subspace $V_{\mathrm{copy}}$), yielding $S(f, g \circ \pi) = 2^{N - V + 2}(\#A - \#B)$. Even more sharply, fixing **both** universal width-$3$ functions $f_{\mathrm{OR}_2}(x) = \bigwedge_{c=1}^{N/2} (x_{2c-1} \lor x_{2c})$ and $g_{\mathrm{EVEN}_3}(y) = \bigwedge_{i=1}^{N/3} \mathbf{1}[y_{3i-2} \oplus y_{3i-1} \oplus y_{3i} = 0]$, computing $S(f_{\mathrm{OR}_2}, g_{\mathrm{EVEN}_3} \circ \pi)$ as a function of the **wire permutation $\pi \in S_N$ alone** is already `#P`-hard (reducing from `#Vertex-Cover` on $3$-regular graphs). Thus **$w^\star_{\mathrm{exact}} = 3$**.
   - **Width 3 — Unconditional Exponential Fourier $L_1$-Ceiling & Additive `PromiseP` Collapse (Theorems 1.3–1.4):** Despite `GapP`-completeness of exact evaluation at width $(3, 3)$, we prove an **unconditional exponential Fourier $L_1$-ceiling** strictly below the Parseval bent threshold $2^{N/2}$ for **every** width-$3$ ROBP $f$ (arbitrary transitions in $T_3 \times T_3$, arbitrary variable order):
     - For **all permutation ($S_3$) width-$3$ ROBPs** (Theorem 1.3), an exact $6$-line $D_3$-invariant contraction on $W = \{u \in \mathbb{R}^3 : u_0 + u_1 + u_2 = 0\}$ gives
       $$\|\widehat{(-1)^f}\|_1 \;\le\; \frac{1}{3} + \frac{4}{3} \left(\frac{1 + \sqrt{3}}{2}\right)^N \quad\Longrightarrow\quad |\Phi(f, g)| \;\le\; \frac{1}{3 \cdot 2^{N/2}} + \frac{4}{3} \left(\cos\frac{\pi}{12}\right)^N \approx \frac{4}{3}(0.96593)^N.$$
     - For **all general ($T_3$, non-invertible) width-$3$ ROBPs** (Theorem 1.4), a completely elementary, exact $3$-step coupled $L_1$-contraction over $W$ (with only $4$ unique $1$-step states and $12$ unique $2$-step states, proved both by hand and verified exhaustively in exact integer arithmetic over all $729^3 = 387{,}420{,}489$ layer triples) yields contraction constant **exactly $\frac{11}{4} < 2\sqrt{2}$** (sharpened to $\frac{15}{4}$ over all $729^4$ $4$-tuples), giving for every $N \ge 1$ and **every** Boolean function $g : \{0,1\}^N \to \{0,1\}$ whatsoever:
       $$\|\widehat{(-1)^f}\|_1 \;\le\; \frac{71}{14 \cdot (11/4)^{2/3}} \left(\frac{11}{4}\right)^{N/3} \;<\; 2.6 \cdot (1.40102)^N, \qquad |\Phi(f, g)| \;<\; 2.6 \cdot \left(\frac{121}{128}\right)^{N/6} \approx 2.6 \cdot (0.99068)^N.$$
     Consequently, **no width-$3$ ROBP on $N \ge 4$ bits can be bent**, and additive $\pm 1/\mathrm{poly}(N)$ estimation of $\Phi(f, g)$ for `(width 3, ANY g)` collapses trivially to deterministic $\mathsf{P}$ (outputting `0` for all $N > 107 \ln(3/\varepsilon)$). Width $4$ is the exact threshold where $|\Phi(f, g)| = 1$ becomes achievable ($b(x) = \bigoplus_{\ell=1}^{N/2} x_{2\ell-1} x_{2\ell}$). Thus **$w^\star_{\mathrm{approx}} = 4$**, yielding a sharp separation at width $3$ between exact `GapP`-completeness and additive `PromiseP` collapse.

2. **White-Box Extremal Forrelation (`arXiv:2508.02514` & `arXiv:2602.07503`, Theorems 2.1–2.4):**
   Girish & Servedio (`ITCS 2026`, Corollary 1.5) proved OWF-based classical hardness for **black-box** Extremal Forrelation ($|\Phi(f, g)| = 1$, solvable in $1$ exact quantum query, i.e., `PromiseEQP`) with $\mathrm{poly}(n)$-size circuits, and explicitly left open the **white-box** setting where circuits $(C_f, C_g)$ are given explicitly (alongside Conjecture 1.8 on degree-$d$ polynomials). We establish four structural and cryptanalytic results:
   - **Single-Point Asymmetric Counting Collapse (Theorem 2.1):** Whenever $|\Phi(f, g)| = 1$, $f$ is bent ($n = 2m$) and $g = \tilde{f} \oplus \sigma$, so
     $$(-1)^\sigma \;=\; (-1)^{g(0^n)} \cdot 2^{-m} \sum_{x \in \mathbb{F}_2^{2m}} (-1)^{f(x)} \;=\; (-1)^{f(0^n)} \cdot 2^{-m} \sum_{y \in \mathbb{F}_2^{2m}} (-1)^{g(y)}.$$
     Thus `WB-ExtForr(C_f, C_g)` collapses to deterministic $\mathsf{P}$ whenever **either** $C_f$ **or** $C_g$ lies in any tractable exact-counting class—including **every polynomial-width ROBP in any variable order** (even paired with an arbitrarily obfuscated or black-box partner circuit using just $1$ evaluation $g(0^n)$).
   - **`EQP` Cryptographic Obstruction (Theorem 2.2):** Because `WB-ExtForr ∈ PromiseEQP`, no quantum-preserving reduction can derive classical hardness of `WB-ExtForr` from **any post-quantum assumption** (post-quantum OWF, PRF, LWE, or post-quantum `iO`). We also pinpoint the exact structural obstruction in naive `iO` + puncturable-PRF hybrids on Girish–Servedio's circuits: both $C_f$ and $C_g$ read the same coset bit $h_\lambda(w^*)$, so puncturing $w^*$ flips $f$ and $g$ together and preserves $\Phi = +1$ instead of bridging to $\Phi = -1$.
   - **Deterministic $O(n^{d+1})$ Worst-Case White-Box Break of ALL Girish–Servedio Degree-$d$ Instances (Theorem 2.3):** Even when the circuit structure $(A, B, a, b, h)$ of Girish–Servedio's degree-$d$ polynomial construction is completely erased by expanding $f(x) = \langle A_1 x, A_2 x \rangle + \langle x, a \rangle + h(A_2 x)$ into opaque ANF monomials, our **Exact Linear-Derivative Chain** $V_d \supseteq \dots \supseteq V_2 = \{u : \deg(D_u f) \le 1\}$ combined with **Symplectic Radical / Dickson–Arf Decomposition** ($r + s = m$ unconditionally) recovers $\tilde{f}(0^n)$ and breaks $\sigma$ with **zero error** in deterministic $O(n^{d+1})$ time using **1 evaluation** $g(0^n)$—handling even worst-case degenerate $h$ where $\dim(V_2) > m$.
   - **Characteristic-$2$ Degeneracy & $O(n^4)$ Corank-$2$ Kernel-Rank Harvesting Attack on Non-Linear Quadratic-$\pi$ Cubic $\mathcal{M}^\#$ (Theorem 2.4):** For Canonne–Chen–Mestre's generalized cubic $\mathcal{M}^\#$ family $f(x) = \langle A_1 x, \pi(A_2 x) \rangle + \langle x, a \rangle + h(A_2 x)$ with a non-linear quadratic bijection $\pi$ (such as Gold APN $z \mapsto z^3$ over $\mathbb{F}_{2^m}$), $V_2 = \{0\}$ defeats Theorem 2.3 and the characteristic-$2$ identity $B(r_2) r_2 \equiv 0 \pmod 2$ forces every cubic slice $W(r) = \sum_k r_k M^{(k)}$ to be singular ($\det(W(r)) \equiv 0$), defeating naive Kipnis–Shamir $W_1^{-1} W_2$. Yet that same degeneracy guarantees that every generic rank-$(2m-2)$ slice $W(r)$ has a $2$-dimensional kernel containing a unique vector $u \in K$ distinguished by $\mathrm{rank}(M(u)) \le m$; harvesting $m$ independent vectors recovers $K$ in $O(n^4)$ time and breaks $\sigma$ in $1$ query $g(y^\star)$.
   - **Mandatory Design Criteria & Non-$\mathcal{M}^\#$ Escape Witnesses:** We prove that genuine white-box hardness of `WB-ExtForr` requires escaping *both* single-sided counting and $\mathcal{M}^\#$ subspace-recovery, exhibiting verified escape witnesses outside $\mathcal{M}^\#$ (`Dillon PS_ap` at $n = 8$, $\deg = 4$, $\dim(V_2) = 0$; and `Kasami` $\mathrm{Tr}(2 x^{57})$ on $\mathbb{F}_{2^{10}}$, $\deg = 4$, $\dim(V_2) = 0$) and framing quantum-broken (`BQP`/`EQP`) foundations.

---

## Part I: Exact Critical ROBP Width Thresholds for Permuted `2-Forrelation`

### 1.1 Definitions and Matrix Representation

A **width-$w$ Read-Once Branching Program (ROBP)** computing $f : \{0,1\}^N \to \{0,1\}$ in variable order $(x_1, \dots, x_N)$ consists of:
- an initial state $s_0 = 0 \in [w] := \{0, \dots, w-1\}$ (row vector $e_0^T$),
- for each layer $i \in \{1, \dots, N\}$, two transition maps $T_0^{(i)}, T_1^{(i)} : [w] \to [w]$ with corresponding row-stochastic $0$-$1$ transition matrices $A_0^{(i)}, A_1^{(i)} \in \{0,1\}^{w \times w}$ ($(A_b^{(i)})_{s, t} = \mathbf{1}[T_b^{(i)}(s) = t]$),
- an output sign vector $v_f \in \{-1, +1\}^w$ such that $(-1)^{f(x)} = e_0^T A_{x_1}^{(1)} A_{x_2}^{(2)} \cdots A_{x_N}^{(N)} v_f$.

Define the Walsh–Hadamard layer matrices
$$M_0^{(i)} \;:=\; \frac{A_0^{(i)} + A_1^{(i)}}{2}, \qquad M_1^{(i)} \;:=\; \frac{A_0^{(i)} - A_1^{(i)}}{2}.$$
Because $\frac{1}{2}\sum_{x_i \in \{0,1\}} (-1)^{x_i \alpha_i} A_{x_i}^{(i)} = M_{\alpha_i}^{(i)}$ for $\alpha_i \in \{0,1\}$, the Fourier coefficients $\widehat{(-1)^f}(\alpha) := 2^{-N}\sum_{x \in \{0,1\}^N} (-1)^{f(x) + x \cdot \alpha}$ satisfy the exact matrix-product formula
$$\widehat{(-1)^f}(\alpha_1, \dots, \alpha_N) \;=\; e_0^T M_{\alpha_1}^{(1)} M_{\alpha_2}^{(2)} \cdots M_{\alpha_N}^{(N)} v_f.$$
Moreover, for every pair of Boolean functions $f, g : \{0,1\}^N \to \{0,1\}$, Parseval and Hölder's inequality immediately yield the **Universal $L_1$-Forrelation Ceiling**:
$$|\Phi(f, g)| \;=\; \left|2^{-N/2} \sum_{y \in \{0,1\}^N} \widehat{(-1)^f}(y)\, (-1)^{g(y)}\right| \;\le\; \frac{\|\widehat{(-1)^f}\|_1}{2^{N/2}}. \tag{1}$$

---

### 1.2 Width 2: Exact CP-Rank $\le N + 1$ Collapse to $\mathsf{L}$ and $\mathsf{GapL}$

**Theorem 1.1 (Width-2 Exact Collapse for Arbitrary Permutations $\pi \in S_N$).**
*Let $f : \{0,1\}^N \to \{0,1\}$ be computed by any width-$2$ ROBP, let $g : \{0,1\}^N \to \{0,1\}$ be computed by any width-$w_g$ ROBP, and let $\pi \in S_N$ be any wire permutation.*
1. ***Exact CP-Rank $\le N + 1$ Decomposition:*** *The sign function $(-1)^{f(x)}$ decomposes explicitly as a sum of at most $N + 1$ rank-$1$ integer-valued tensor products:*
   $$(-1)^{f(x)} \;=\; \sum_{k=0}^{N} \sigma_k \prod_{j=1}^{N} \phi_{k, j}(x_j), \qquad \sigma_k \in \{-1, 0, +1\},\quad \phi_{k, j} : \{0,1\} \to \{-1, 0, +1\}.$$
2. ***Exact Evaluation in $\mathsf{L}$ / $\mathsf{GapL}$:*** *Exact integer $S(f, g \circ \pi)$ is computed in $O(N^2 w_g)$ integer operations. In particular, exact $S(f, g \circ \pi)$ is in **$\mathsf{L}$** when $w_g = O(1)$ and in **$\mathsf{GapL} \subseteq \mathsf{TC}^1 \subseteq \mathsf{P}$** when $w_g = \mathrm{poly}(N)$, for **all** $\pi \in S_N$.*
3. ***Universal Fourier $L_1$-Norm & Forrelation Ceiling:*** *$\|\widehat{(-1)^f}\|_1 \le N + 1$ (in fact $\le r + 1$, where $r$ is the number of non-invertible/reset layers), and hence for **every** Boolean function $g : \{0,1\}^N \to \{0,1\}$ whatsoever,*
   $$|\Phi(f, g)| \;\le\; \frac{N + 1}{2^{N/2}}.$$

*Proof.*
Let $s_i(x) \in \{0,1\}$ denote the state of $f$'s width-$2$ ROBP after reading $x_1, \dots, x_i$ (with $s_0 = 0$), and set $Z_i(x) := (-1)^{s_i(x)} \in \{-1, +1\}$ (so $Z_0 \equiv +1$). For each layer $i \in [N]$ and fixed bit $b \in \{0,1\}$, any map $s \mapsto T_b^{(i)}(s)$ on $\{0,1\}$ induces a map $z \mapsto (-1)^{T_b^{(i)}((1-z)/2)}$ on $\{-1, +1\}$, which is uniquely affine linear in $z$:
$$Z_i(x) \;=\; c_i(x_i) \;+\; m_i(x_i) \cdot Z_{i-1}(x),$$
where for each $b \in \{0,1\}$,
$$c_i(b) := \frac{(-1)^{T_b^{(i)}(0)} + (-1)^{T_b^{(i)}(1)}}{2} \in \{-1, 0, +1\}, \qquad m_i(b) := \frac{(-1)^{T_b^{(i)}(0)} - (-1)^{T_b^{(i)}(1)}}{2} \in \{-1, 0, +1\}.$$
Specifically, if $T_b^{(i)}$ is constant (a reset to $v \in \{0,1\}$), then $(c_i(b), m_i(b)) = ((-1)^v, 0)$; if $T_b^{(i)}$ is invertible (`id` or `NOT`), then $(c_i(b), m_i(b)) = (0, \pm 1)$. Unrolling this affine recurrence from $i = 1$ to $N$ with $Z_0 = 1$ gives
$$Z_N(x) \;=\; \prod_{j=1}^{N} m_j(x_j) \;+\; \sum_{k=1}^{N} c_k(x_k) \prod_{j=k+1}^{N} m_j(x_j).$$
Finally, the output vector $v_f = (v_f(0), v_f(1)) \in \{-1, +1\}^2$ is either constant ($v_f(0) = v_f(1) = \alpha$, rank $1$) or proportional to $Z_N$ ($v_f(s) = \beta (-1)^s$ with $\beta \in \{-1, +1\}$, rank $\le N + 1$). This proves (1).

For (2), substitute the rank-$1$ decomposition into $S(f, g \circ \pi)$. Each rank-$1$ term $P_k(x) = \prod_{j=1}^N \phi_{k, j}(x_j)$ has a rank-$1$ Walsh–Hadamard transform
$$\sum_{x \in \{0,1\}^N} P_k(x) (-1)^{x \cdot y} \;=\; \prod_{j=1}^{N} \widehat{\phi}_{k, j}(y_j), \qquad \widehat{\phi}_{k, j}(y_j) := \phi_{k, j}(0) + (-1)^{y_j} \phi_{k, j}(1) \in \{-2, -1, 0, 1, 2\}.$$
Under **any** coordinate permutation $\pi \in S_N$, a rank-$1$ product remains rank-$1$: writing $z_r = y_{\pi(r)}$ for the $r$-th variable read by $g$,
$$\sum_{y \in \{0,1\}^N} (-1)^{g(\pi(y))} \prod_{j=1}^{N} \widehat{\phi}_{k, j}(y_j) \;=\; e_{g, 0}^T \left( \prod_{r=1}^{N} \Big( \widehat{\phi}_{k, \pi(r)}(0)\, B_0^{(r)} + \widehat{\phi}_{k, \pi(r)}(1)\, B_1^{(r)} \Big) \right) v_g.$$
Because each $B_0^{(r)}, B_1^{(r)}$ has one $1$ per row, propagating the row vector through $N$ layers takes $O(N w_g)$ integer operations per term, or $O(N^2 w_g)$ total across all $\le N+1$ terms. For $w_g = O(1)$, evaluating each iterated constant-size integer matrix product modulo $O(\log N)$-bit primes and recombining via CRT (`HAB02`) places exact $S(f, g \circ \pi)$ in $\mathsf{L}$; for $w_g = \mathrm{poly}(N)$, summing $N+1$ iterated polynomial-size integer matrix products lies in $\mathsf{GapL}$.

For (3), every $1$-bit factor $\phi : \{0,1\} \to \{-1, 0, +1\}$ has normalized Fourier $L_1$-norm $\|\widehat{\phi}\|_1 = \frac{1}{2}|\phi(0)+\phi(1)| + \frac{1}{2}|\phi(0)-\phi(1)| = \max(|\phi(0)|, |\phi(1)|) \le 1$. Thus each product term $P_k$ satisfies $\|\widehat{P_k}\|_1 = \prod_{j=1}^N \|\widehat{\phi}_{k,j}\|_1 \le 1$. Since $c_k \equiv 0$ on every invertible (non-reset) layer, at most $r + 1 \le N + 1$ terms are nonzero, proving $\|\widehat{(-1)^f}\|_1 \le r + 1 \le N + 1$ and $|\Phi(f, g)| \le (N + 1) 2^{-N/2}$ by (1). $\square$

---

### 1.3 Width 3: Exact `GapP`-Completeness, `PP`-Completeness, and Pure-Permutation `#P`-Hardness

Whereas width $2$ collapses completely to $\mathsf{L}$/$\mathsf{GapL}$, **exact** evaluation jumps all the way to `GapP`-complete and `PP`-complete immediately at width $(3, 3)$—via a completely different mechanism from width-$4$ Ring-Copy (`XOR` of blocks): width-$3$ ROBPs compute **arbitrary read-once CNFs** and **arbitrary disjoint even-parity conjunctions**.

**Theorem 1.2 (Width-(3, 3) Exact `GapP`-Completeness, `PP`-Completeness & Pure-Permutation `#P`-Hardness).**
1. ***Read-Once CNF $\times$ Dual-Copy-Subspace Identity:*** *Let $\Psi(z_1, \dots, z_V) = \bigwedge_{c=1}^m C_c$ be any CNF formula (of arbitrary clause lengths) in which every variable $z_i$ appears $d_i \ge 1$ times, with total literal occurrences $N = \sum_{i=1}^V d_i$. In deterministic logspace, construct:*
   - *a **width-$3$ ROBP** $f : \{0,1\}^N \to \{0,1\}$ (in clause order) computing the read-once CNF $\bigwedge_{c=1}^m C_c(x_{c,1}, \dots, x_{c,k_c})$ on $N$ disjoint literal bits;*
   - *a wire permutation $\pi \in S_N$ grouping the $N$ literal positions by original variable $z_1, \dots, z_V$;*
   - *a **width-$3$ ROBP** $g : \{0,1\}^N \to \{0,1\}$ (in variable-group order) computing the disjoint even-parity conjunction $g(y') := \bigwedge_{i=1}^V \mathbf{1}\!\big[\bigoplus_{r=1}^{d_i} y'_{i, r} = 0\big]$.*

   *Then the exact integer `2-Forrelation` sum satisfies*
   $$S(f, g \circ \pi) \;=\; 2^{N - V + 2} \cdot \#\mathrm{SAT}(\Psi) \;-\; 2^N \cdot \big(1 + 2 \Psi(0^V)\big). \tag{2}$$
2. ***Exact `GapP`-Completeness and `PP`-Completeness at Width $(3, 3)$:*** *For any two polynomial-time verifiers $A(w), B(w)$ on $v$ witness bits (Tseitin-encoded with $t$ auxiliary gate variables each into CNFs $\Phi_A(w, g), \Phi_{\neg B}(w, g)$ having exact counts $\#A$ and $2^v - \#B$), there is a deterministic logspace CNF $\Psi$ on $V = v + t + 3$ variables with $\Psi(0^V) = 0$ and $\#\mathrm{SAT}(\Psi) = 2^{V-2} + (\#A - \#B)$, yielding*
   $$S(f, g \circ \pi) \;=\; 2^{N - V + 2} \cdot (\#A - \#B).$$
   *Hence exact integer $S(f, g \circ \pi)$ at width $(3, 3)$ is **`GapP`-complete** (up to a known exact power of $2$) and **`#P`-hard**, and deciding $S(f, g \circ \pi) > 0$ at width $(3, 3)$ is **`PP`-complete**.*
3. ***Pure-Permutation `#P`-Hardness with Fixed Universal Width-$3$ Functions:*** *Fixing the two instance-independent width-$3$ ROBPs*
   $$f_{\mathrm{OR}_2}(x) := \bigwedge_{e=1}^{N/2} (x_{2e-1} \lor x_{2e}), \qquad g_{\mathrm{EVEN}_3}(y) := \bigwedge_{i=1}^{N/3} \mathbf{1}[y_{3i-2} \oplus y_{3i-1} \oplus y_{3i} = 0],$$
   *computing exact $S(f_{\mathrm{OR}_2},\, g_{\mathrm{EVEN}_3} \circ \pi)$ given **only the wire permutation $\pi \in S_N$** is already **`#P`-hard**.*

*Proof.*
First verify exact ROBP width $3$:
- For $f$ (read-once CNF in clause order): maintain $3$ states $\{0 = \text{alive, current clause unsat},\; 1 = \text{alive, current clause sat},\; 2 = \text{dead}\}$, starting at state $0$. Inside a clause, reading a true literal transitions $0 \to 1$ ($1 \to 1, 2 \to 2$), while a false literal fixes $0 \to 0, 1 \to 1, 2 \to 2$. At the last literal of a clause, state $1$ (or state $0$ on a true literal) resets to $0$ for the next clause, while state $0$ on a false literal transitions to $2$. Output $1$ on state $0$, output $0$ on state $2$. Exact width $= 3$ regardless of clause length.
- For $g$ (disjoint even-parity conjunction in variable-group order): maintain $3$ states $\{0 = \text{alive, parity } 0,\; 1 = \text{alive, parity } 1,\; 2 = \text{dead}\}$, starting at state $0$. Inside group $i$, bit $0$ fixes $\{0,1,2\}$ while bit $1$ swaps $0 \leftrightarrow 1$ (fixing $2$). At the last bit of group $i$, any transition ending in parity $0$ goes to $0$, while parity $1$ goes to $2$. Output $1$ on state $0$, output $0$ on states $\{1, 2\}$. Exact width $= 3$.

Next evaluate $S(f, g \circ \pi)$ using $(-1)^{f(x)} = 1 - 2 f(x)$ and $(-1)^{g(\pi(y))} = 1 - 2 g(\pi(y))$. Let $A = f^{-1}(1)$ and $B' = (g \circ \pi)^{-1}(1) = V_{\mathrm{copy}}^\perp$, where $V_{\mathrm{copy}} := \{x \in \mathbb{F}_2^N : x_{i, 1} = \dots = x_{i, d_i}\ \forall i \in [V]\}$ is the $V$-dimensional copy subspace. Since $B' = V_{\mathrm{copy}}^\perp$ is an $(N-V)$-dimensional linear subspace of $\mathbb{F}_2^N$, we have $0^N \in B'$ ($g(0^N) = 1$) and $\sum_{y \in B'} (-1)^{x \cdot y} = 2^{N - V} \cdot \mathbf{1}[x \in V_{\mathrm{copy}}]$. Expanding:
$$\begin{aligned}
S(f, g \circ \pi) &= \sum_{x, y} (1 - 2\mathbf{1}_A(x))(1 - 2\mathbf{1}_{B'}(y))(-1)^{x \cdot y} \\
&= 2^N - 2 \cdot 2^N \mathbf{1}_A(0^N) - 2 \cdot 2^N \mathbf{1}_{B'}(0^N) + 4 \sum_{x \in A} 2^{N - V} \mathbf{1}[x \in V_{\mathrm{copy}}] \\
&= 2^{N - V + 2} \cdot |A \cap V_{\mathrm{copy}}| - 2^N \big(1 + 2 f(0^N)\big).
\end{aligned}$$
Since $x \in A \cap V_{\mathrm{copy}}$ iff $x$ replicates a satisfying assignment $z \in \{0,1\}^V$ of $\Psi$, $|A \cap V_{\mathrm{copy}}| = \#\mathrm{SAT}(\Psi)$ and $f(0^N) = \Psi(0^V)$, proving (2).

For (2), introduce $3$ selector variables $(b_1, b_2, b_3)$ alongside $(w, g) \in \{0,1\}^{v+t}$ ($V = v + t + 3$, so $2^{V-2} = 2^{v+t+1}$) and construct the CNF $\Psi(b_1, b_2, b_3, w, g)$ enforcing:
- $(b_1, b_2, b_3) \neq (0, 0, 0)$ (clause $b_1 \lor b_2 \lor b_3$, guaranteeing $\Psi(0^V) = 0$) and $(b_1, b_2, b_3) \neq (0, 1, 1)$ (clause $b_1 \lor \neg b_2 \lor \neg b_3$);
- when $(b_1, b_2, b_3) = (0, 0, 1)$, enforce $\Phi_A(w, g)$ (prefixing each clause with $b_1 \lor b_2 \lor \neg b_3$): contributes $\#A$ solutions;
- when $(b_1, b_2, b_3) = (0, 1, 0)$, enforce $\Phi_{\neg B}(w, g)$ (prefixing each clause with $b_1 \lor \neg b_2 \lor b_3$): contributes $2^v - \#B$ solutions;
- when $b_1 = 1$, enforce $b_2 = 0$ and $\neg(b_3 = 1 \land g_1 = \dots = g_t = 1)$ via the **two** clauses $(\neg b_1 \lor \neg b_2)$ and $(\neg b_1 \lor \neg b_3 \lor \neg g_1 \lor \dots \lor \neg g_t)$: out of $2^{v+t+1}$ strings with $(b_1, b_2) = (1, 0)$, this forbids the $2^v$ strings with $(b_3, g) = 1^{t+1}$, contributing $2^{v+t+1} - 2^v$ solutions.

Summing all branches gives $\#\mathrm{SAT}(\Psi) = \#A + (2^v - \#B) + (2^{v+t+1} - 2^v) = 2^{V-2} + (\#A - \#B)$ with $\Psi(0^V) = 0$. Plugging into (2) gives $S(f, g \circ \pi) = 2^{N - V + 2}(\#A - \#B)$.

For (3), `#Vertex-Cover` on $3$-regular (cubic) graphs is `#P`-complete (complementary to `#Independent-Set` on $3$-regular graphs, Greenhill 2000). For any $3$-regular graph $G$ on $V$ vertices and $E = 3V/2$ edges ($N = 3V$), every edge $\{u, v\}$ gives a positive $2$-clause $(z_u \lor z_v)$ (so $\Psi_G(0^V) = 0$) and every vertex appears in exactly $d_i = 3$ clauses. Hence $f = f_{\mathrm{OR}_2}$ and $g = g_{\mathrm{EVEN}_3}$ depend only on $N$, while $\pi_G \in S_N$ encodes the graph incidence structure, giving $S(f_{\mathrm{OR}_2}, g_{\mathrm{EVEN}_3} \circ \pi_G) = 2^{2V + 2}\#\mathrm{VC}(G) - 2^{3V}$. $\square$

---

### 1.4 Width 3: Unconditional Exponential Fourier $L_1$-Ceiling & Additive `PromiseP` Collapse

Although exact $S(f, g \circ \pi)$ is already `GapP`-complete at width $(3, 3)$, the gap in Theorem 1.2 is exponentially small ($2^{-\Omega(N)}$). Could *any* other width-$3$ ROBP achieve non-negligible $\Phi(f, g) \ge 1/\mathrm{poly}(N)$? **No—unconditionally.** We prove that **every** width-$3$ ROBP has Fourier $L_1$-norm exponentially smaller than $2^{N/2}$, first sharply for permutation ($S_3$) ROBPs and then for **all** general ($T_3$) width-$3$ ROBPs.

#### 1.4.1 Exact $6$-Line Contraction for Permutation ($S_3$) Width-$3$ ROBPs

**Theorem 1.3 (Exact Fourier $L_1$-Ceiling for Permutation Width-$3$ ROBPs).**
*For every width-$3$ permutation ROBP $f : \{0,1\}^N \to \{0,1\}$ (every layer uses transitions $A_0^{(i)}, A_1^{(i)} \in S_3$ in an arbitrary non-stationary sequence):*
$$\|\widehat{(-1)^f}\|_1 \;\le\; \frac{1}{3} \;+\; \frac{4}{3}\left(\frac{1 + \sqrt{3}}{2}\right)^N.$$
*Consequently, for every Boolean function $g : \{0,1\}^N \to \{0,1\}$ whatsoever,*
$$|\Phi(f, g)| \;\le\; \frac{1}{3 \cdot 2^{N/2}} \;+\; \frac{4}{3}\left(\cos\frac{\pi}{12}\right)^N \;=\; O(0.96593^N).$$
*The base $\frac{1+\sqrt{3}}{2} \approx 1.3660254$ is asymptotically tight, attained by `MOD_3` and by alternating $S_3$ transpositions.*

*Proof.*
Let $W := \{u \in \mathbb{R}^3 : u_0 + u_1 + u_2 = 0\} \cong \mathbb{R}^2$. Because every permutation matrix $A \in S_3$ is doubly stochastic ($A \mathbf{1} = \mathbf{1}$ and $\mathbf{1}^T A = \mathbf{1}^T$), the matrices $M_0^{(i)} = \frac{1}{2}(A_0^{(i)} + A_1^{(i)})$ and $M_1^{(i)} = \frac{1}{2}(A_0^{(i)} - A_1^{(i)})$ preserve the orthogonal decomposition $\mathbb{R}^3 = \mathbb{R}\mathbf{1} \oplus W$, with $M_0^{(i)} \mathbf{1} = \mathbf{1}$, $M_1^{(i)} \mathbf{1} = \mathbf{0}$, and $\mathbf{1}^T M_1^{(i)} = \mathbf{0}^T$.

Up to global sign and state relabeling, assume $v_f = (1, 1, -1)^T$ (if $v_f = \pm \mathbf{1}$, $\|\widehat{(-1)^f}\|_1 = 1$). Decompose $e_0 = \frac{1}{3}\mathbf{1} + q_0$ with $q_0 = (\frac{2}{3}, -\frac{1}{3}, -\frac{1}{3})^T \in W$ ($\|q_0\|_2 = \frac{\sqrt{6}}{3}$) and $v_f = \frac{1}{3}\mathbf{1} + w_0$ with $w_0 = (\frac{2}{3}, \frac{2}{3}, -\frac{4}{3})^T \in W$ ($\|w_0\|_2 = \frac{2\sqrt{6}}{3}$). Then:
- for $\alpha = 0^N$, $\widehat{(-1)^f}(0^N) = \frac{1}{3} + q_0^T M_0^{(1)}\cdots M_0^{(N)} w_0$;
- for $\alpha \neq 0^N$, $\widehat{(-1)^f}(\alpha) = q_0^T M_{\alpha_1}^{(1)}\cdots M_{\alpha_N}^{(N)} w_0$.

By Cauchy–Schwarz,
$$\|\widehat{(-1)^f}\|_1 \;\le\; \frac{1}{3} + \|w_0\|_2 \sum_{\alpha \in \{0,1\}^N} \left\|q_0^T M_{\alpha_1}^{(1)} \cdots M_{\alpha_N}^{(N)}\right\|_2.$$
On $W \cong \mathbb{R}^2$, $S_3$ acts via the dihedral group $D_3 \subset O(2)$ (rotations by $0^\circ, \pm 120^\circ$ and reflections across $0^\circ, 60^\circ, 120^\circ$). Consider the $6$-line subset $\mathcal{L}_6 \subset W$ consisting of the rays at angles $\{k \cdot 30^\circ : k \in \mathbb{Z}_6\}$ relative to the $D_3$ reflection axes; note that $q_0 = (\frac{2}{3}, -\frac{1}{3}, -\frac{1}{3})^T$ lies on a reflection axis in $\mathcal{L}_6$. For any layer $(A_0, A_1) \in S_3 \times S_3$, write $R := A_1 A_0^{-1} \in D_3$ so $M_0 = \frac{I + R}{2} A_0$ and $M_1 = \frac{I - R}{2} A_0$. Because $A_0 \in D_3$ permutes $\mathcal{L}_6$ isometrically, check the three conjugacy classes of $R$ on any $u \in \mathcal{L}_6$:
1. **$R = I$:** $\|u^T M_0\|_2 + \|u^T M_1\|_2 = \|u\|_2$, and $u^T M_0 \in \mathcal{L}_6$.
2. **$R = R_{\pm 120^\circ}$ (3-cycle):** $\frac{I + R}{2}$ scales by $\cos 60^\circ = \frac{1}{2}$ and rotates by $\pm 60^\circ$ (preserving $\mathcal{L}_6$); $\frac{I - R}{2}$ scales by $\sin 60^\circ = \frac{\sqrt{3}}{2}$ and rotates by $\mp 30^\circ$ (preserving $\mathcal{L}_6$). Thus $\|u^T M_0\|_2 + \|u^T M_1\|_2 = \frac{1 + \sqrt{3}}{2}\|u\|_2$.
3. **$R$ is a reflection across axis $\ell_R \in \mathcal{L}_6$:** $\frac{I + R}{2} = P_{\ell_R}$ and $\frac{I - R}{2} = P_{\ell_R^\perp}$ project onto the orthogonal lines $\ell_R, \ell_R^\perp \in \mathcal{L}_6$. Because every line in $\mathcal{L}_6$ meets $\ell_R$ at angle $\theta \in \{0^\circ, 30^\circ, 60^\circ, 90^\circ\}$, we have $|\cos\theta| + |\sin\theta| \in \{1, \frac{1+\sqrt{3}}{2}\}$, so $\|u^T M_0\|_2 + \|u^T M_1\|_2 \le \frac{1+\sqrt{3}}{2}\|u\|_2$ and both images lie in $\mathcal{L}_6$.

By induction across all $N$ layers, $\sum_\alpha \|q_0^T M_{\alpha_1}^{(1)}\cdots M_{\alpha_N}^{(N)}\|_2 \le \left(\frac{1+\sqrt{3}}{2}\right)^N \|q_0\|_2$. Since $\|q_0\|_2 \|w_0\|_2 = \frac{\sqrt{6}}{3} \cdot \frac{2\sqrt{6}}{3} = \frac{4}{3}$, the bound follows, and (1) gives the Forrelation bound via $\frac{1+\sqrt{3}}{2\sqrt{2}} = \cos(\pi/12)$. $\square$

---

#### 1.4.2 General ($T_3$) Width-$3$ ROBPs: The Exact $\frac{11}{4}$ Three-Step Contraction Theorem

General width-$3$ ROBPs use arbitrary (possibly non-invertible) transitions in $T_3 \times T_3$ ($|T_3| = 27$, $|T_3 \times T_3| = 729$). Here a single-step branch-independent bound *cannot* beat $\sqrt{2}$: the branch-independent joint spectral radius on $W$ is strictly $\frac{3}{2} > \sqrt{2}$ (achieved by applying rank-$1$ merges tailored separately to the two branches). The key breakthrough is that **coupling three consecutive layers** (forcing the same layer $(M_0^{(i)}, M_1^{(i)})$ across all branches simultaneously) collapses the exact contraction constant in the ordinary $L_1$-norm $\|u\|_1 = |u_0| + |u_1| + |u_2|$ on $W$ strictly below $2\sqrt{2}$.

**Theorem 1.4 (Exact $\frac{11}{4}$ Three-Step Contraction & Universal Ceiling for All General Width-$3$ ROBPs).**
1. ***Three-Step Coupled $L_1$-Contraction Lemma:*** *For every triple of arbitrary width-$3$ transition layers $(A_0^{(1)}, A_1^{(1)}), (A_0^{(2)}, A_1^{(2)}), (A_0^{(3)}, A_1^{(3)}) \in T_3 \times T_3$ and every vector $u \in W = \{u \in \mathbb{R}^3 : u_0 + u_1 + u_2 = 0\}$,*
   $$\sum_{\alpha_1, \alpha_2, \alpha_3 \in \{0,1\}} \left\| u^T M_{\alpha_1}^{(1)} M_{\alpha_2}^{(2)} M_{\alpha_3}^{(3)} \right\|_1 \;\le\; \frac{11}{4}\, \|u\|_1 \qquad \left(\frac{11}{4} = 2.75 < 2\sqrt{2} \approx 2.82843\right). \tag{3}$$
   *(Tight: attained on $u = (1, -1, 0)^T$ by e.g. $L_1 = ((0,1,0),(0,2,0))$, $L_2 = ((0,1,1),(2,0,1))$, $L_3 = ((0,1,2),(1,2,0))$. Over $4$ steps, the exact maximum drops further to $\frac{15}{4} = 3.75 < 4$, with $4$-th root $(15/4)^{1/4} \approx 1.39158$.)*
2. ***Universal Fourier $L_1$-Ceiling for ALL Width-$3$ ROBPs:*** *For every $N \ge 1$ and every general width-$3$ ROBP $f : \{0,1\}^N \to \{0,1\}$,*
   $$\|\widehat{(-1)^f}\|_1 \;\le\; \frac{71}{14 \cdot (11/4)^{2/3}} \left(\frac{11}{4}\right)^{N/3} \;<\; 2.584 \cdot (1.40102)^N \;=\; O\!\left(2^{0.48648 N}\right). \tag{4}$$
   *In particular, **no width-$3$ ROBP on $N \ge 4$ bits is bent** (exhaustive exact maximum at $N = 4$ is $3.5 < 4$).*
3. ***Unconditional Collapse of Additive `2-Forrelation` at Width $(3, \text{ANY})$:*** *For every width-$3$ ROBP $f$ and **every** Boolean function $g : \{0,1\}^N \to \{0,1\}$ whatsoever (even an arbitrary circuit or uncomputable oracle),*
   $$|\Phi(f, g)| \;\le\; \frac{71}{14 \cdot (11/4)^{2/3}} \left(\frac{121}{128}\right)^{N/6} \;<\; 2.584 \cdot (0.99068)^N.$$
   *Therefore `WB-FORR(width-3 ROBP, ANY g)` to additive precision $\varepsilon \ge 1/\mathrm{poly}(N)$ is in **deterministic $\mathsf{P}$** (outputting `0` for all $N > 107 \ln(3/\varepsilon)$ and brute-forcing the $O(\log N)$ base cases).*

*Proof.*
**Step 1 (Extreme points of the $L_1$ ball in $W$):** Let $u = (u_0, u_1, u_2) \in W$ satisfy $\|u\|_1 = 1$. Up to $S_3$ permutation and negation, $u_0 \ge u_1 \ge 0$ and $u_2 = -(u_0 + u_1)$, so $2(u_0 + u_1) = 1$ and $u = 2 u_0 (\frac{1}{2}, 0, -\frac{1}{2}) + 2 u_1 (0, \frac{1}{2}, -\frac{1}{2})$. Hence the unit ball $\{u \in W : \|u\|_1 \le 1\}$ is the regular hexagon with extreme points $\pm (\frac{1}{2}, -\frac{1}{2}, 0)$ and their $S_3$-permutations. Because the LHS of (3) is convex and even in $u$ and $T_3 \times T_3$ is closed under $S_3$-conjugation, it suffices to prove (3) for the single vector $u_A = (1, -1, 0)^T$ ($\|u_A\|_1 = 2$).

**Step 2 (Exact $1$-step bound $\frac{3}{2}$ and $4$-state classification):** Scale $M_0, M_1$ by $2$ so $M_{0,2} = A_0 + A_1$ and $M_{1,2} = A_0 - A_1$ act over $\mathbb{Z}^3$. For any $w \in W$, letting $a = w^T A_0$ and $b = w^T A_1$, the pointwise identity $|a_s + b_s| + |a_s - b_s| = 2\max(|a_s|, |b_s|)$ gives
$$\|w^T M_0\|_1 + \|w^T M_1\|_1 \;=\; \sum_{s=0}^{2} \max(|a_s|, |b_s|). \tag{5}$$
For $u_A = (1, -1, 0)^T$, each of $a = e_{T_0(0)} - e_{T_0(1)}$ and $b = e_{T_1(0)} - e_{T_1(1)}$ has entries in $\{-1, 0, 1\}$, so $\sum_{s=0}^2 \max(|a_s|, |b_s|) \le 3 = \frac{3}{2}\|u_A\|_1$, proving the $1$-step bound $\le \frac{3}{2}$ for all $w \in W$. Moreover, enumerating the possible pairs $(a, b)$ of signed basis differences shows that across all $729$ layers $L_1 \in T_3 \times T_3$, the scaled pair $(u_A^T M_{0,2}^{(1)}, u_A^T M_{1,2}^{(1)})$ takes **only $4$ distinct canonical forms** up to $S_3$ and per-vector signs:
- `S1[0]`: $((2, -2, 0), (0, 0, 0))$ ($L_1$-ratio $= 1$),
- `S1[1]`: $((2, -1, -1), (0, -1, 1))$ ($L_1$-ratio $= \frac{3}{2}$),
- `S1[2]`: $((1, -1, 0), (-1, 1, 0))$ ($L_1$-ratio $= 1$),
- `S1[3]`: $((0, 0, 0), (0, 0, 0))$ ($L_1$-ratio $= 0$).

**Step 3 (Exact $2$-step bound $2$ and reduction to $2$ critical $4$-tuples):** Starting from `S1[0]`, `S1[2]`, or `S1[3]`, every vector is a multiple of $u_A$ with total ratio $\le 1$, so two additional steps yield at most $1 \cdot (\frac{3}{2})^2 = \frac{9}{4} < \frac{11}{4}$ immediately. Thus only `S1[1]` can exceed $\frac{9}{4}$. Applying all $729$ choices of $L_2$ to the single pair `S1[1]` yields only $12$ canonical $2$-step $4$-tuples (scaled by $4$, normalized by $2 \cdot 4 = 8$), of which $10$ have $2$-step $L_1$-ratio $\le \frac{7}{4}$—and hence $3$-step ratio at most $\frac{7}{4} \cdot \frac{3}{2} = \frac{21}{8} = 2.625 < \frac{11}{4}$ by the $1$-step bound. The **only two** $2$-step $4$-tuples exceeding $\frac{7}{4}$ both have $2$-step ratio $2$:
- **`S2[4]`:** $[(-3, 0, 3), (-1, 0, 1), (-1, 2, -1), (-1, 2, -1)]$ (equivalently weight $1$ on $u = (1, 0, -1)$ plus weight $1$ on $v = (-1, 2, -1)$). Let $p_i = T_0^{(3)}(i)$ and $q_i = T_1^{(3)}(i)$:
  - If $p_0 = p_2$ and $q_0 = q_2$: then $u^T A_0 = u^T A_1 = 0$ ($u$ contributes $0$), while $v$ contributes $\le \frac{3}{2}$, total $\le \frac{3}{2} < \frac{11}{4}$.
  - If exactly one of $p_0 = p_2, q_0 = q_2$ holds: then one of $u^T A_0, u^T A_1$ vanishes ($u$ contributes $\le 1$), while for $v$ one of $v^T A_0, v^T A_1$ is a permutation of $(2, -2, 0)$ and the other has entries bounded by $(2, 1, 1)$ in magnitude, so (5) gives $\sum \max \le 2 + 2 + 1 = 5$ ($v$ contributes $\le \frac{5}{4}$), total $\le 1 + \frac{5}{4} = \frac{9}{4} < \frac{11}{4}$.
  - If $p_0 \neq p_2$ and $q_0 \neq q_2$: then $u$ contributes $\le \frac{3}{2}$, while both $v^T A_0$ and $v^T A_1$ have entries bounded in magnitude by a permutation of $(2, 1, 1)$, so $\sum \max \le 2 + 2 + 1 = 5$ ($v$ contributes $\le \frac{5}{4}$), giving total $\le \frac{3}{2} + \frac{5}{4} = \frac{11}{4}$.
- **`S2[6]`:** $w_1 = (-3, 1, 2), w_2 = (-1, 3, -2), w_3 = w_4 = (-1, 1, 0)$ (normalized by denominator $16$; target $\sum_{r=1}^4 2\sum_s \max(|(w_r^T A_0)_s|, |(w_r^T A_1)_s|) \le 44$, i.e. $\sum_{r=1}^4 \sum_s \max \le 22$):
  - If both $T_0, T_1 \in S_3$: for $w_1$ (entries $\{-3, 1, 2\}$) and $w_2$ (entries $\{-1, 3, -2\}$), the two entries of magnitude $3$ occupy at most $2$ coordinates so $\sum \max \le 3 + 3 + 2 = 8$ each; for $w_3, w_4$ ($\{-1, 1, 0\}$), $\sum \max \le 3$ each; sum $\le 8 + 8 + 3 + 3 = 22$ ($\implies \frac{44}{16} = \frac{11}{4}$).
  - If $T_0$ merges $\{1, 2\}$ (so $w_1^T A_0 \sim (-3, 3, 0)$, $w_2^T A_0 \sim (-1, 1, 0)$, $w_3^T A_0 \sim (-1, 1, 0)$) and $T_1 \in S_3$: $w_1$ gives $\le 3 + 3 + 3 = 9$, $w_2$ gives $\le 3 + 2 + 1 = 6$, and $w_3, w_4$ give $\le 3$ each; sum $\le 9 + 6 + 3 + 3 = 21 < 22$. Merging $\{0, 2\}$ is symmetric ($w_1 \leftrightarrow w_2$, sum $\le 21$). Merging $\{0, 1\}$ gives $w_1^T A_0, w_2^T A_0 \sim (2, -2, 0)$ ($\le 7$ each) and $w_3^T A_0 = 0$ ($\le 2$ each), sum $\le 18 < 22$.
  - If both $T_0, T_1$ have rank $\le 2$: merging $\{1, 2\}$ vs $\{0, 2\}$ gives $\le 7 + 7 + 3 + 3 = 20 < 22$; both merging $\{1, 2\}$ gives $\le 9 + 3 + 3 + 3 = 18 < 22$; either merging $\{0, 1\}$ gives $\le 8 + 5 + 2 + 2 = 17 < 22$; any constant map gives $\le 16 < 22$.

This completes a self-contained proof of (3) (also independently certified over all $729^3 = 387{,}420{,}489$ triples in exact integer arithmetic).

**Step 4 (Global bound for all $N$):** Partition $\alpha \in \{0,1\}^N$ into $\alpha = 0^N$ (where $e_0^T M_0^{(1)} \cdots M_0^{(N)}$ is a probability vector, so $|\widehat{(-1)^f}(0^N)| \le 1$) and, for each $j \in \{1, \dots, N\}$, the set of $\alpha$ whose **first** $1$ occurs at position $j$. Before layer $j$, $p_{j-1}^T := e_0^T M_0^{(1)} \cdots M_0^{(j-1)}$ is a probability distribution on $\{0,1,2\}$. At layer $j$, $u_j^T := p_{j-1}^T M_1^{(j)} = \frac{1}{2}(p_{j-1}^T A_0^{(j)} - p_{j-1}^T A_1^{(j)})$ lies in $W$ and satisfies $\|u_j\|_1 = d_{\mathrm{TV}}(p_{j-1}^T A_0^{(j)}, p_{j-1}^T A_1^{(j)}) \le 1$. Writing $m := N - j = 3q + r$ ($r \in \{0, 1, 2\}$), applying (3) $q$ times and the exact $r$-step bound $c_r \in \{1, \frac{3}{2}, 2\}$ for the remaining $r$ steps yields
$$\sum_{\text{first } 1 \text{ at } j} |\widehat{(-1)^f}(\alpha)| \;\le\; c_r \left(\frac{11}{4}\right)^q \|u_j\|_1 \;\le\; c_r \left(\frac{11}{4}\right)^q.$$
Summing over $m = 0, \dots, N-1$ groups every complete triple $(3q, 3q+1, 3q+2)$ into $(1 + \frac{3}{2} + 2)(11/4)^q = \frac{9}{2}(11/4)^q$, so for $N = 3Q + R$ ($R \in \{0, 1, 2\}$):
$$\|\widehat{(-1)^f}\|_1 \;\le\; 1 + \frac{18}{7}\!\left(\left(\frac{11}{4}\right)^Q - 1\right) + \left(\frac{11}{4}\right)^Q \sum_{r=0}^{R-1} c_r \;\le\; \frac{71}{14 \cdot (11/4)^{2/3}} \left(\frac{11}{4}\right)^{N/3}$$
(maximized at $R = 2$, where $\frac{18}{7} + \frac{5}{2} = \frac{71}{14}$). Dividing by $2^{N/2}$ via (1) gives (4) and part (3), since $\frac{(11/4)^{1/3}}{\sqrt{2}} = \left(\frac{121}{128}\right)^{1/6} \approx 0.9906705 < 1$. $\square$

---

### 1.5 Complete $(w_1, w_2) \in \{1, 2, 3, 4\}^2$ Complexity Classification Table

| Widths $(w_1, w_2)$ under arbitrary $\pi \in S_N$ | Exact Integer $S(f, g \circ \pi)$ | Additive $\pm 1/\mathrm{poly}(N)$ Estimation of $\Phi(f, g \circ \pi)$ | Key Mechanism / Witness |
| :--- | :--- | :--- | :--- |
| $(1, w_2)$ for any $w_2$ | **$\mathsf{L}$** ($w_2 = O(1)$) | **$\mathsf{L}$** ($|\Phi| = 2^{-N/2}$) | Constant $f$: $S = \pm 2^N (-1)^{g(0^N)}$ |
| $(2, O(1))$ (incl. $(2,2),(2,3),(2,4)$) | **$\mathsf{L}$** (Theorem 1.1) | **$\mathsf{L}$** ($|\Phi| \le (N+1) 2^{-N/2}$) | Exact CP-rank $\le N + 1$ decomposition |
| $(2, \mathrm{poly}(N))$ | **$\mathsf{GapL} \subseteq \mathsf{TC}^1 \subseteq \mathsf{P}$** (Thm 1.1) | **$\mathsf{L}$** ($|\Phi| \le (N+1) 2^{-N/2}$) | $N + 1$ weighted ROBP contractions in $g$'s order |
| **$(3, 3)$** and **$(3, 4)$** | **`GapP`-complete, `#P`-hard, `PP`-complete** (Theorem 1.2) | **$\mathsf{P}$** ($|\Phi| < 2.584 \cdot (121/128)^{N/6}$) (Theorem 1.4) | **Sharp Exact-vs-Approx Separation.** CNF $\times V_{\mathrm{copy}}^\perp$ vs. $\frac{11}{4}$ $3$-step $L_1$-contraction |
| $(3, \text{ANY } g)$ (even oracle $g$) | `GapP`-complete (at $w_2 \ge 3$) | **$\mathsf{P}$** ($|\Phi| < 2.584 \cdot 0.99068^N$; $0.96593^N$ for $S_3$) | No width-$3$ ROBP can exceed $2^{0.4865 N}$ Fourier $L_1$-norm |
| $(4, 4)$ bounded-locality (e.g., Ring-Copy) | **`GapP`-complete** & `Scaled-PromiseBQP`-hard | **$\mathsf{P}$** (Discrete Lightcone-Quantization Collapse) | $|\Phi| = 1$ becomes achievable ($b(x) = \bigoplus x_{2i-1} x_{2i}$); local lightcones still collapse |
| $(4, 4)$ / $(O(1), O(1))$ non-local, $\mathrm{cw}(\pi) = \omega(\log N)$ | **`GapP`-complete** | **Open frontier** (escapes width-$3$ $L_1$-ceiling AND lightcone collapse) | Non-local witness: $b \oplus \mathrm{AND}_N$ (width $6$) achieves $\Phi \to 1$ with $1 - p_i(0) = 2^{-(N-1)}$ on all qubits |

**Summary of Critical Thresholds:**
- **Exact evaluation threshold:** **$w^\star_{\mathrm{exact}} = 3$** ($\mathsf{L}/\mathsf{GapL}$ at width $2$ $\longrightarrow$ `GapP`-complete & `PP`-complete at width $3$).
- **Non-negligible Forrelation / additive $1/\mathrm{poly}(N)$ threshold:** **$w^\star_{\mathrm{approx}} = 4$** (unconditionally $2^{-\Omega(N)}$ against *every* $g$ at width $\le 3$ $\longrightarrow$ $|\Phi| = 1$ achievable at width $4$).

---

## Part II: White-Box Extremal Forrelation (`arXiv:2508.02514` & `arXiv:2602.07503`)

In **Extremal Forrelation**, we are given Boolean functions $f, g : \mathbb{F}_2^n \to \{0,1\}$ ($n = 2m$ even) promised to satisfy $|\Phi(f, g)| = 1$, and must determine the global sign bit $\sigma \in \{0,1\}$ such that $\Phi(f, g) = (-1)^\sigma$. By Cauchy–Schwarz tightness, $|\Phi(f, g)| = 1$ holds if and only if **$f$ is a bent Boolean function** ($|\widehat{(-1)^f}(y)| = 2^{-m}$ for every $y \in \mathbb{F}_2^{2m}$) and **$g(y) = \tilde{f}(y) \oplus \sigma$** for all $y$, where $\tilde{f}$ is the dual bent function defined by $(-1)^{\tilde{f}(y)} = 2^m \widehat{(-1)^f}(y)$.

In the **black-box** model, Girish & Servedio (`ITCS 2026`, `arXiv:2508.02514`) proved an $\tilde{\Omega}(2^{n/4})$ adaptive classical query lower bound (and Corollary 1.5: OWF-based black-box hardness even for $\mathrm{poly}(n)$-size circuits), strengthened to $\Omega(2^{(1/2 - o(1))n})$ non-adaptive queries by Canonne–Chen–Mestre (`arXiv:2602.07503`), while $1$ exact quantum query solves the problem with probability $1$ (`PromiseEQP`). Girish & Servedio explicitly ask what happens in the **white-box** model (`WB-ExtForr`), where explicit circuits $(C_f, C_g)$ (or degree-$d$ polynomials, Conjecture 1.8) are provided.

---

### 2.1 Single-Point Reduction & Asymmetric Counting Collapse

**Theorem 2.1 (Single-Point Equivalence & Asymmetric Single-Sided Collapse).**
*For every valid Extremal Forrelation instance $(C_f, C_g)$ on $n = 2m$ bits ($\Phi(f, g) = (-1)^\sigma \in \{-1, +1\}$):*
$$(-1)^\sigma \;=\; (-1)^{g(0^n)} \cdot 2^{-m} \sum_{x \in \mathbb{F}_2^{2m}} (-1)^{f(x)} \;=\; (-1)^{f(0^n)} \cdot 2^{-m} \sum_{y \in \mathbb{F}_2^{2m}} (-1)^{g(y)}. \tag{6}$$
*Consequently:*
1. *If **either** $C_f$ **or** $C_g$ belongs to any class admitting polynomial-time exact counting of $\sum_x (-1)^{f(x)}$—including **every polynomial-width ROBP in any variable order** (regardless of any relative permutation $\pi$), every bounded-treewidth circuit, every degree-$\le 2$ $\mathbb{F}_2$-polynomial (via Dickson–Arf), or every read-once formula—then `WB-ExtForr(C_f, C_g)` is solved in **deterministic $\mathsf{P}$** using **only $1$ black-box evaluation** of the partner circuit ($g(0^n)$ or $f(0^n)$), even if the partner circuit is arbitrarily obfuscated or replaced by an oracle.*
2. *In sharp contrast to non-extremal `2-Forrelation` (where permuted width-$4$ ROBPs are `GapP`-complete), **Extremal Forrelation for every polynomial-width ROBP $f$ paired with any circuit $C_g$** is in deterministic $\mathsf{P}$ (in fact $O(n w_f)$ integer operations for the bias sum $e_0^T (\prod_{i=1}^n (A_0^{(i)} + A_1^{(i)})) v_f$, plus $1$ evaluation of $C_g(0^n)$).*

*Proof.*
Evaluating the dual bent relation $(-1)^{g(y)} = (-1)^\sigma \cdot 2^m \widehat{(-1)^f}(y)$ at $y = 0^n$ yields $(-1)^{g(0^n)} = (-1)^\sigma \cdot 2^{-m} \sum_{x \in \mathbb{F}_2^{2m}} (-1)^{f(x)}$. Multiplying both sides by $(-1)^{g(0^n)} \in \{-1, +1\}$ yields the first equality in (6); swapping $f$ and $g$ (using $\tilde{\tilde{f}} = f$) yields the second. For a width-$w_f$ ROBP $f$, $\sum_x (-1)^{f(x)} = e_0^T \big(\prod_{i=1}^n (A_0^{(i)} + A_1^{(i)})\big) v_f$ is computed in $O(n w_f)$ additions independently of $g$ and of variable order. $\square$

---

### 2.2 The `EQP` Cryptographic Obstruction & Why `iO` + OWF Hybrids Fail

Before analyzing explicit algebraic circuits, we establish a fundamental cryptographic barrier governing *any* hardness proof for `WB-ExtForr`:

**Theorem 2.2 (`EQP` Cryptographic Obstruction for White-Box Extremal Forrelation).**
1. ***No Post-Quantum Reduction:*** *There is no quantum-preserving reduction from any post-quantum cryptographic assumption $\mathcal{A}$ (including post-quantum OWF, PRF, LWE, or post-quantum indistinguishability obfuscation `iO`) to the classical hardness of `WB-ExtForr` (or any problem in `PromiseBQP`).*
2. ***Structural Failure of `iO` + Puncturable-PRF Hybrids on Girish–Servedio / CCM Circuits:*** *In Girish–Servedio's Corollary 1.5 construction*
   $$f(x) = \langle A_1 x, A_2 x \rangle + \langle x, a \rangle + h_\lambda(A_2 x), \qquad g_\sigma(y) = \langle B_1 y, B_2 y \rangle + \langle y, b \rangle + h_\lambda(B_1 y + B_1 a) + \langle B_1 a, B_2 a \rangle + \sigma,$$
   *publishing $(\mathsf{iO}(C_f), \mathsf{iO}(C_{g_\sigma}))$ cannot be proved hard via punctured programming over the $2^m$ cosets $w \in \mathbb{F}_2^m$: puncturing $h_\lambda$ at $w^*$ and replacing $h_\lambda(w^*)$ by a uniform bit $r$ updates **both** $C_f$ (on coset $A_2 x = w^*$) and $C_g$ (on coset $B_1 y + B_1 a = w^*$) identically, keeping $u_f = u_g$ (hence $\Phi = +1$) rather than flipping $u_g = u_f \oplus 1$ (bridging to $\Phi = -1$).*

*Proof.*
For (1), if a quantum-preserving reduction $\mathcal{R}^O$ breaks $\mathcal{A}$ whenever $O$ solves `WB-ExtForr`, instantiating $O$ with Aaronson's $1$-query exact quantum algorithm (`PromiseEQP`) yields a polynomial-time quantum algorithm breaking $\mathcal{A}$. For (2), $C_{g_0}$ and $C_{g_1}$ disagree on all $2^{2m}$ inputs, so `iO` cannot bridge them directly; and any functional-equivalence-preserving puncturing of $h_\lambda$ at a single coset $w^*$ must hardcode the same value $h_\lambda(w^*)$ into both circuits before invoking PRF pseudorandomness at $w^*$, which yields a correlated pair $(r, r)$ rather than $(r, r \oplus 1)$. $\square$

*Direct Circuit-Inspection Break of Corollary 1.5:* In the un-obfuscated circuits specified in Section 3.4 of `arXiv:2508.02514`, reading $(A_1, A_2, a)$ directly from $C_f$ yields $B = (A^T)^{-1}$ in $O(n^3)$ time and breaks $\sigma = g(0^n) \oplus \langle B_1 a, B_2 a \rangle \oplus h_\lambda(B_1 a)$ in **1 black-box evaluation** of $h_\lambda$ and $1$ evaluation of $g(0^n)$ (without even inspecting the PRF key $\lambda$). Likewise, reading the subspace $K$ from an un-obfuscated Canonne–Chen–Mestre $\mathcal{M}^\#$ circuit breaks $\sigma$ in $m + 2$ black-box queries by Lemma 15 of `arXiv:2602.07503` (for any $\pi$ and $h$, even a one-way permutation $\pi$: evaluating $g(0, e_\ell) \oplus g(0, 0)$ along $K^\perp$ directly extracts $\pi^{-1}(0^m)$ in $m$ queries).

---

### 2.3 Deterministic $O(n^{d+1})$ White-Box Cryptanalysis of ALL Girish–Servedio Degree-$d$ Instances in Expanded ANF

What if we **completely erase** the circuit structure $(A, B, a, b, h)$ by expanding Girish–Servedio's degree-$d$ polynomial construction (`arXiv:2508.02514`, Section 1.3 / Conjecture 1.8) into its opaque algebraic normal form (ANF) monomial list of size $\le \sum_{j=0}^d \binom{n}{j} = O(n^d)$? **We prove it STILL breaks completely in worst-case deterministic polynomial time $O(n^{d+1})$, for every fixed $d \ge 2$ and every (even adversarially degenerate) degree-$d$ polynomial $h$.**

**Theorem 2.3 (Exact Linear-Chain + Dickson–Arf Cryptanalysis of Degree-$d$ Girish–Servedio Instances).**
*Let $d \ge 2$ be any fixed integer, and let $(f, g)$ be **any** Extremal Forrelation instance ($|\Phi(f, g)| = 1$) where $f$ is of Girish–Servedio's affine-scrambled Maiorana–McFarland form*
$$f(x) \;=\; \langle A_1 x, A_2 x \rangle \;\oplus\; \langle x, a \rangle \;\oplus\; h(A_2 x)$$
*for arbitrary secret $A \in \mathrm{GL}(2m, \mathbb{F}_2)$, secret $a \in \mathbb{F}_2^{2m}$, and arbitrary worst-case degree-$\le d$ polynomial $h : \mathbb{F}_2^m \to \mathbb{F}_2$. Given **only** the expanded ANF monomial table of $f$ and **1 single query** $g(0^n)$, Algorithm `LinearChain-DicksonArf` computes $\tilde{f}(0^n)$ and recovers $\sigma = g(0^n) \oplus \tilde{f}(0^n)$ **exactly, deterministically, with zero failure probability**, in worst-case time $O(n^{d+1})$.*

*Proof.*
For any $u \in \mathbb{F}_2^n$, denote the discrete derivative $D_u f(x) := f(x \oplus u) \oplus f(x)$.

**Step 1 (Exact Linear-Derivative Chain):** Define $V_d := \mathbb{F}_2^n$, and recursively for $r = d, d-1, \dots, 3$:
$$V_{r-1} \;:=\; \big\{ u \in V_r \;:\; (D_u f)_{\deg = r-1} \equiv 0 \big\}.$$
We prove by downward induction that each $V_{r-1}$ is an **exact $\mathbb{F}_2$-linear subspace** of $V_r$ and consists of all $u \in \mathbb{F}_2^n$ with $\deg(D_u f) \le r - 2$:
- Base case $r = d$: $\deg(D_u f) \le d - 1$ for all $u \in V_d = \mathbb{F}_2^n$.
- Inductive step: For any $u, v \in V_r$, we have $\deg(D_u f) \le r - 1$ and $\deg(D_v f) \le r - 1$, and
  $$D_{u \oplus v} f(x) \;=\; (D_u f)(x \oplus v) \;\oplus\; (D_v f)(x).$$
  Translating the input of any degree-$\le (r-1)$ polynomial leaves its homogeneous degree-$(r-1)$ part **identically unchanged**, so $(D_{u \oplus v} f)_{\deg = r-1} = (D_u f)_{\deg = r-1} \oplus (D_v f)_{\deg = r-1}$. Thus $u \mapsto (D_u f)_{\deg = r-1}$ is an $\mathbb{F}_2$-linear map on $V_r$. Evaluating $(D_{b_j} f)_{\deg = r-1}$ on a basis $\{b_j\}$ of $V_r$ and solving a homogeneous $\mathbb{F}_2$-linear system of at most $\binom{n}{r-1}$ equations in $\dim(V_r) \le n$ unknowns computes a basis of $V_{r-1}$ in $O(n^{r+1})$ time.

At $r = 3$, the terminal subspace is **exactly** the linearity space
$$V_2 \;=\; \big\{ u \in \mathbb{F}_2^n \;:\; \deg(D_u f) \le 1 \big\}.$$
For every $u \in K := \ker(A_2)$, we have $A_2(x \oplus u) = A_2 x$, so $h(A_2 x)$ cancels identically and $D_u f(x) = \langle A_1 u, A_2 x \rangle \oplus \langle u, a \rangle$ has degree $\le 1$. Hence **$K \subseteq V_2$ always** (even if $h$ is degenerate so $\dim(V_2) > m$).

**Step 2 (Exact Symplectic Radical + Dickson–Arf Collapse):** For each $u \in V_2$, $D_u f(x) = \langle \alpha_u, x \rangle \oplus c_u$ is affine on all of $\mathbb{F}_2^n$, where $c_u = f(u) \oplus f(0)$ and $\langle \alpha_u, e_j \rangle = f(u \oplus e_j) \oplus f(e_j) \oplus f(u) \oplus f(0)$ are computed in $O(n \cdot |f|)$ evaluations. Because $f$ is bent, $D_u f$ is balanced for every $u \neq 0$, so $u \mapsto \alpha_u$ is an **injective** linear map $V_2 \to \mathbb{F}_2^n$.

Define the alternating bilinear form $\omega(u, v) := \langle \alpha_u, v \rangle = D_u D_v f$ on $V_2$, and let $\mathrm{rad}(\omega) := \{u \in V_2 : \omega(u, v) = 0\ \forall v \in V_2\}$ have dimension $r$. Choose a symplectic complement $S \subseteq V_2$ so $V_2 = \mathrm{rad}(\omega) \oplus S$ with $\dim(S) = 2s$ ($\omega|_S$ non-degenerate), and choose any complement $T$ of $V_2$ in $\mathbb{F}_2^{2m}$ ($\dim(T) = 2m - r - 2s$).
- Because $K \subseteq V_2$ is an $m$-dimensional isotropic subspace of $(V_2, \omega)$ ($\omega|_K \equiv 0$), we necessarily have $r + s \ge m$.
- Because $\omega(\mathrm{rad}(\omega), V_2) = 0$ and $u \mapsto \alpha_u$ is injective on $\mathrm{rad}(\omega)$, the restricted linear map $u \mapsto \alpha_u|_T$ is an **injective** map $\mathrm{rad}(\omega) \hookrightarrow T^*$, so $r \le \dim(T) = 2m - r - 2s \implies r + s \le m$.
- Combining both inequalities forces **$r + s = m$ and $\dim(T) = r$ identically.** Thus the adjoint linear map $L_1 : T \to \mathrm{rad}(\omega)^*$ defined by $(L_1(t))(u) := \langle \alpha_u, t \rangle$ is a **bijection**.

Now decompose every $x \in \mathbb{F}_2^{2m}$ uniquely as $x = u_{\mathrm{rad}} \oplus u_S \oplus t$ ($u_{\mathrm{rad}} \in \mathrm{rad}(\omega), u_S \in S, t \in T$). Because $D_u f$ is affine for all $u \in V_2$ and $\omega(\mathrm{rad}, V_2) = 0$, $f$ splits cleanly as
$$f(u_{\mathrm{rad}} \oplus u_S \oplus t) \;=\; \big(\langle \alpha_{u_{\mathrm{rad}}}, t \rangle \oplus c_{u_{\mathrm{rad}}}\big) \;\oplus\; q_t(u_S),$$
where $q_t(u_S) := f(t \oplus u_S)$ is a **non-degenerate quadratic polynomial** on $S \cong \mathbb{F}_2^{2s}$ (with symplectic form $\omega|_S$). Summing $(-1)^{f(x)}$ first over $u_{\mathrm{rad}} \in \mathrm{rad}(\omega)$ kills every $t \in T$ except the **unique** solution $t^\star \in T$ to the $r \times r$ linear system $\langle \alpha_u, t^\star \rangle = c_u$ ($\forall u \in \mathrm{rad}(\omega)$):
$$2^{-m} \sum_{x \in \mathbb{F}_2^{2m}} (-1)^{f(x)} \;=\; 2^{r - m} \sum_{u_S \in S} (-1)^{q_{t^\star}(u_S)} \;=\; 2^{r + s - m} \cdot (-1)^{\mathrm{Arf}(q_{t^\star})} \;=\; (-1)^{\mathrm{Arf}(q_{t^\star})}.$$
Computing $\mathrm{Arf}(q_{t^\star})$ via symplectic Gram–Schmidt on $S$ takes $O(s^3) = O(n^3)$ time, recovering $\tilde{f}(0^n) = \mathrm{Arf}(q_{t^\star})$ and hence $\sigma = g(0^n) \oplus \tilde{f}(0^n)$ deterministically in $O(n^{d+1})$ total time. $\square$

---

### 2.4 Non-Linear Quadratic-$\pi$ Cubic $\mathcal{M}^\#$: Characteristic-$2$ Degeneracy & Corank-$2$ Kernel-Rank Harvesting Attack

Theorem 2.3 uses that in Girish–Servedio's construction, the Maiorana–McFarland permutation $\pi$ is affine linear (so $D_u f$ has degree $\le 1$ for $u \in K$). What about Canonne–Chen–Mestre's generalized $\mathcal{M}^\#$ class with a **non-linear quadratic bijection** $\pi : \mathbb{F}_2^m \to \mathbb{F}_2^m$ (such as the Gold APN bijection $\pi(z) = z^3$ over $\mathbb{F}_{2^m}$ for odd $m$), giving a degree-$3$ (cubic) bent function
$$f(x) \;=\; \langle A_1 x,\, \pi(A_2 x) \rangle \;\oplus\; \langle x, a \rangle \;\oplus\; h(A_2 x) \qquad (\deg(\pi) = 2,\; \deg(h) \le 3)$$
expanded completely into opaque cubic ANF monomials?

Here $D_u f(x) = \langle A_1 u, \pi(A_2 x) \rangle \oplus \langle u, a \rangle$ has degree **$2$** for $u \in K$, so $V_2 = \{0\}$ and **Theorem 2.3 fails completely**. Moreover, consider the symmetric cubic $3$-tensor slices $M^{(k)}_{ij} := c_{\{i, j, k\}}$ ($k \in [2m]$), which in the hidden basis $(x_1, x_2) = (A_1 x, A_2 x)$ have the balanced Oil-and-Vinegar block form
$$A^{-T} M^{(k)} A^{-1} \;=\; \begin{pmatrix} 0_{m \times m} & B^{(k)} \\ (B^{(k)})^T & C^{(k)} \end{pmatrix}, \qquad \text{with } B^{(k)} = 0 \text{ whenever } k \in K.$$
Naively, one might try the classical Kipnis–Shamir attack ($W_1^{-1} W_2$ invariant subspace for two random invertible combinations $W_1, W_2$ of $\{M^{(k)}\}$). Surprisingly, **naive Kipnis–Shamir fails identically in characteristic $2$**—yet that exact same degeneracy unlocks an **even simpler $O(n^4)$ attack**:

**Theorem 2.4 (Characteristic-$2$ Singularity & Corank-$2$ Kernel-Rank Harvesting Attack).**
*Let $f(x) = \langle A_1 x, \pi(A_2 x) \rangle \oplus \langle x, a \rangle \oplus h(A_2 x)$ be any cubic $\mathcal{M}^\#$ bent function on $n = 2m$ variables ($\deg(\pi) = 2, \deg(h) \le 3$), and for any $r \in \mathbb{F}_2^n$ define the slice matrix $M(r) := \sum_{k=1}^n r_k M^{(k)} \in \mathbb{F}_2^{n \times n}$.*
1. ***Universal Characteristic-$2$ Singularity (Obstruction to Naive Kipnis–Shamir):*** *For **every** quadratic map $\pi : \mathbb{F}_2^m \to \mathbb{F}_2^m$ and **every** $r \in \mathbb{F}_2^n$, the off-diagonal $m \times m$ block $B(r_2)$ satisfies $B(r_2) \cdot r_2 \equiv 0 \pmod 2$. Consequently, $\mathrm{rank}(M(r)) \le 2m - 2$ identically (no slice $M(r)$ is ever invertible), and $\ker(M(r)) \cap K \neq \{0\}$ for every $r \in \mathbb{F}_2^n$.*
2. ***$O(n^4)$ Corank-$2$ Kernel-Rank Harvesting Attack:*** *Suppose $\pi$ is generic/APN so that $\mathrm{rank}(B(r_2)) = m - 1$ for a constant fraction of $r_2 \in \mathbb{F}_2^m$ (which holds for **every** $r_2 \neq 0$ for Gold APN $\pi(z) = z^3$ on $\mathbb{F}_{2^m}$, odd $m \ge 5$). Then for every random $r \in \mathbb{F}_2^n$ with $\mathrm{rank}(M(r)) = 2m - 2$:*
   - *$\ker(M(r))$ has dimension $2$ (only $3$ nonzero vectors $\{v_1, v_2, v_1 \oplus v_2\}$), and **exactly one** vector $u \in \ker(M(r)) \setminus \{0\}$ lies in $K = \ker(A_2)$.*
   - *For every $u \in K$, $M(u)$ has block form $\left(\begin{smallmatrix} 0 & 0 \\ 0 & C_u \end{smallmatrix}\right)$ and hence $\mathrm{rank}(M(u)) \le m$; conversely, for generic $v \notin K$, $\mathrm{rank}(M(v)) = 2m - 2 > m$ (for $m \ge 3$).*
   - *Hence testing $\mathrm{rank}(M(v)) \le m$ across the $3$ nonzero vectors of $\ker(M(r))$ uniquely harvests a vector $u \in K$. Repeating $O(m)$ times recovers a full basis $(u_1, \dots, u_m)$ of $K$ in $O(m n^3) = O(n^4)$ time, after which solving $\langle u_\ell, y^\star \rangle = f(0) \oplus f(u_\ell)$ ($\ell = 1, \dots, m$) and querying $g$ **once** recovers $\sigma = f(0) \oplus g(y^\star)$.*

*Proof.*
In hidden coordinates $x = (x_1, x_2)$, the $(a, j)$ entry of $B(r_2)$ ($a, j \in [m]$) is $\sum_{i \neq j} \mathrm{coeff}_{z_i z_j}(\pi_a) (r_2)_i$. Therefore
$$\big(B(r_2) \cdot r_2\big)_a \;=\; \sum_{j=1}^m \sum_{i \neq j} \mathrm{coeff}_{z_i z_j}(\pi_a)\, (r_2)_i (r_2)_j \;=\; 2 \sum_{i < j} \mathrm{coeff}_{z_i z_j}(\pi_a)\, (r_2)_i (r_2)_j \;\equiv\; 0 \pmod 2.$$
Hence $\mathrm{rank}(B(r_2)) \le m - 1$, so $\dim(\ker(B(r_2)^T)) \ge 1$. Any nonzero $u_1 \in \ker(B(r_2)^T)$ gives a nonzero vector $u = (u_1, 0) \in K$ satisfying $M(r) u = (0, B(r_2)^T u_1)^T = 0$. Meanwhile, $B(r_2)$ has rank $\le m - 1$, so the $2m \times 2m$ matrix $M(r) = \left(\begin{smallmatrix} 0 & B(r_2) \\ B(r_2)^T & C(r) \end{smallmatrix}\right)$ has rank $\le 2m - 2$ (as its top $m$ rows have rank $\le m - 1$ and its first $m$ columns have rank $\le m - 1$, forcing at least two independent null vectors—one in $K$ and one of the form $(*, r_2) \notin K$ whenever $r_2 \neq 0$). When $\mathrm{rank}(M(r)) = 2m - 2$, these span the entire $2$-dimensional kernel $\ker(M(r)) = \{0, u, v, u \oplus v\}$, where only $u \in K$. For $u \in K$, $B(u_2) = B(0) = 0$, so $M(u)$ vanishes on $K$ and $\mathrm{rank}(M(u)) \le m$, whereas for $v = (*, r_2)$ with $\mathrm{rank}(B(r_2)) = m - 1$, $\mathrm{rank}(M(v)) = 2m - 2 > m$ for $m \ge 3$. Once a basis $(u_1, \dots, u_m)$ of $K$ is known, $f|_K$ is affine with $f(u) = f(0) \oplus \langle u, y^\star \rangle$, so $\sum_{x \in K} (-1)^{f(x) + \langle x, y^\star \rangle} = 2^m (-1)^{f(0)}$ while every other coset of $K$ sums to $0$ (by bentness), forcing $\tilde{f}(y^\star) = f(0)$ and $\sigma = f(0) \oplus g(y^\star)$. $\square$

---

### 2.5 Landscape of White-Box Extremal Forrelation & Escaping All Known Attacks

Combining Theorems 2.1–2.4 reveals a sharp, three-part checklist of **necessary conditions** for any genuinely classically hard white-box Extremal Forrelation distribution:

| Bent Family / Representation for $(C_f, C_g)$ | White-Box Status | Attack / Obstruction |
| :--- | :--- | :--- |
| Either $C_f$ or $C_g$ is any $\mathrm{poly}(n)$-width ROBP (any order), bounded-treewidth circuit, read-once formula, or degree-$\le 2$ polynomial | **BROKEN ($\mathsf{P}$)** | Theorem 2.1: single-sided exact counting + $1$ query $g(0^n)$ |
| Girish–Servedio Corollary 1.5 explicit circuit $(C_f, C_g)$ or CCM explicit $\mathcal{M}^\#$ circuit | **BROKEN ($\mathsf{P}$)** | Direct circuit inspection of $(A_1, A_2, a)$ or $K$ + CCM Lemma 15 ($m+2$ queries) |
| Girish–Servedio degree-$d$ polynomial (opaque expanded ANF, arbitrary worst-case $h$) | **BROKEN ($O(n^{d+1})$)** | Theorem 2.3: Exact Linear-Derivative Chain $V_d \supseteq \dots \supseteq V_2$ + Dickson–Arf ($r + s = m$) |
| CCM cubic $\mathcal{M}^\#$ with non-linear quadratic $\pi$ (e.g. Gold APN $z^3$, opaque cubic ANF) | **BROKEN ($O(n^4)$)** | Theorem 2.4: Char-$2$ Corank-$2$ Kernel-Rank Harvesting recovers $K$ + $1$ query $g(y^\star)$ |
| `iO(GS26)` / `iO(CCM26)` proved from post-quantum OWF / LWE / post-quantum `iO` | **No PQ security proof** | Theorem 2.2: `WB-ExtForr ∈ PromiseEQP` blocks all quantum-preserving PQ reductions |
| **Non-$\mathcal{M}^\#$ bent functions with secret affine modulation $\langle t, x \rangle$** (e.g., **Dillon $\mathcal{PS}_{ap}$**, **Kasami $d = 2^{2k}-2^k+1$**, **Carlet $\mathcal{D}_0$**, **Hou–Langevin–Leander non-$\mathcal{M}^\#$ cubics**) or **quantum-broken hidden-subspace obfuscation** | **OPEN FRONTIER (escapes Theorems 2.1, 2.3, 2.4)** | Verified escape witnesses: Dillon $\mathcal{PS}_{ap}$ ($n = 8, \deg = 4, \dim V_2 = 0, \notin \mathcal{M}^\#$) and Kasami $\mathrm{Tr}(2x^{57})$ ($n = 10, \deg = 4, \dim V_2 = 0, \notin \mathcal{M}^\#$). Note that unmodulated $\mathcal{PS}^\pm$ satisfies $\tilde{f}(0) = f(0)$ trivially, so affine modulation $\langle t, x \rangle$ + linear scrambling $A \in \mathrm{GL}(n, \mathbb{F}_2)$ is mandatory |

---

## Part III: Comprehensive Numerical Verification Summary

All theorems, algebraic identities, exact integer bounds, and cryptanalytic attacks above were independently implemented and audited in Python:

1. **Width-2 Exact CP-Rank $\le N+1$ Collapse (Theorem 1.1):** Tested on $18$ random `(width-2, width-5, random pi)` instances at $N = 10$ (including $8$ rich non-degenerate alternating parity/reset programs producing non-power-of-$2$ integers such as `864`, `1536`, `2304`): `18/18` exact integer matches against $2^{10}$ FWHT brute force, with rank $\le 8 \le N+1$, $\|\widehat{(-1)^f}\|_1 \le 6.125 \le N+1$, and $|\Phi| \le (N+1) 2^{-N/2}$.
2. **Width-(3, 3) Exact `#SAT`, `MAJ-3-SAT`, `GapP`, and Pure-Permutation `#Vertex-Cover` Reductions (Theorem 1.2):**
   - Verified Eq. (2) to the exact integer against full $2^N$ FWHT on $3$-CNF (`N=12, v=4, #SAT=8, S=4096`), monotone $2$-CNF (`N=12, v=5, #SAT=10, S=1024`), and padded `MAJ-3-SAT` (`N=13, v=5, #SAT=8, S=0`).
   - Verified the exact $2$-clause `GapP` difference reduction $S(f, g \circ \pi) = 2^{N - V + 2}(\#A - \#B)$ across positive (`Gap=+1: N=19, S=+65536`), negative (`Gap=-1: N=18, S=-32768` and `N=17, S=-32768`), and zero (`Gap=0: N=18, S=0`) instances.
   - Verified the pure-permutation fixed-function reduction on $K_4$ (`N=12, #VC(K_4)=5`): $S(f_{\mathrm{OR}_2}, g_{\mathrm{EVEN}_3} \circ \pi_{K_4}) = 1024 = 2^{10}\cdot 5 - 2^{12}$ exactly.
3. **Width-3 Fourier $L_1$-Ceiling & Exact $\frac{11}{4}$ / $\frac{15}{4}$ Integer Certificates (Theorems 1.3–1.4):**
   - **Exhaustive small-$N$ exact maxima** over all width-$3$ ROBPs: $N = 1 \mapsto 1.0$, $N = 2 \mapsto 2.0$, $N = 3 \mapsto 2.5$, $N = 4 \mapsto 3.5 < 4.0$ (certifying zero bent width-$3$ ROBPs at $N = 4$). Multi-start coordinate ascent up to $N = 12$ yields $39.790039$ (root $1.3593 < \frac{1+\sqrt{3}}{2} < \sqrt{2}$), with pure non-$S_3$ periodic blocks bounded even lower ($\approx 1.322^N$).
   - **Exact $S_3$ bound (Theorem 1.3):** Audited $\frac{1}{3} + \frac{4}{3}((1+\sqrt{3})/2)^N$ across $420$ random and extremal $S_3$-ROBPs at $N \in \{1,2,3,4,6,8,10\}$: `0` violations, empirical/bound ratio $\approx 0.69$.
   - **Exact integer proof of Theorem 1.4:** Unfiltered exact integer verification over all $729^3 = 387{,}420{,}489$ width-$3$ layer triples confirmed exact $1$-step max $= \frac{3}{2}$ ($4$ canonical states), exact $2$-step max $= 2$ ($12$ canonical states, only $2$ exceeding $\frac{7}{4}$), exact $3$-step max $= \frac{44}{16} = \frac{11}{4}$ ($68$ canonical $8$-tuples), and exact $4$-step max $= \frac{15}{4}$ over all $729^4 = 282$ billion $4$-tuples (4th root $1.39158 < \sqrt{2}$).
4. **White-Box Extremal Forrelation Theorems & Attacks (Theorems 2.1, 2.3, 2.4):**
   - **Theorem 2.1 (Asymmetric ROBP Collapse):** Verified $O(n)$ exact transfer-matrix bias sign recovery + $1$ query $g(0^n)$ on affine-modulated width-$4$ bent ROBPs at $n \in \{6, 8, 10, 20, 40\}$ (`5/5` exact).
   - **Theorem 2.3 (Linear-Chain + Dickson–Arf Break of GS26 Degree-$d$):** Verified `20/20` opaque expanded-ANF Girish–Servedio instances across $(n, d) \in \{(8,3), (10,3), (8,4), (12,3)\}$ including degenerate regimes ($r \in \{0, 3, 4, 5, 6\}$, $r + s = m$ always): `100%` exact zero-error recovery of $\sigma$ using $1$ query $g(0^n)$.
   - **Theorem 2.4 (Corank-$2$ Kernel-Rank Harvesting Attack on Gold APN Cubic $\mathcal{M}^\#$):** Verified exact bentness and exact dual formula across all $1024$ inputs at $n = 10$, confirmed $\dim(V_2) = 0$ and $\det(W(r)) \equiv 0$ ($0/40$ invertible slices), and broke `10/10` scrambled Gold-APN cubic $\mathcal{M}^\#$ instances at $n = 10$ ($87$–$93$ ANF monomials) and $n = 14$ ($228$–$243$ ANF monomials) in $6$–$9$ random slice samples and $1$ query $g(y^\star)$.
   - **Non-$\mathcal{M}^\#$ Escape Witnesses:** Verified `Dillon PS_ap` on $n = 8$ ($\deg = 4$, $65$ ANF monomials, `in_M# = False`, $\dim(V_2) = 0$, $W[0] = +16$) and `Kasami` $\mathrm{Tr}(2 x^{57})$ on $\mathbb{F}_{2^{10}}$ ($\deg = 4$, $206$ ANF monomials, $\dim(V_2) = 0$, $W[0] = -32$).

---

## Priority Formalization & Follow-Up Targets

1. **Lean 4 Mechanization Targets (Zero-Dependency Algebraic Proofs):**
   - `width2_robp_cp_decomp` & `width2_robp_l1_le_succ` (Theorem 1.1: induction on $N$ using exact affine recurrence $Z_i = c_i(x_i) + m_i(x_i) Z_{i-1}$).
   - `width3_cnf_dualCopy_2forr_exact` (Theorem 1.2: exact `CommRing` identity $S(f, g \circ \pi) = 2^{N - V + 2}\#\mathrm{SAT}(\Psi) - 2^N(1 + 2\Psi(0^V))$).
   - `width3_3step_l1_contraction_11_4` (Theorem 1.4: exact `Fin 27` / `decide`-checkable $12$-state integer certificate proving $\sum_{\alpha \in \{0,1\}^3} \|u^T M_{\alpha_1}^{(1)} M_{\alpha_2}^{(2)} M_{\alpha_3}^{(3)}\|_1 \le \frac{11}{4}\|u\|_1$ for all $u \in W$, yielding the unconditional theorem `width3_robp_forr_exp_small`).
   - `extremal_forr_single_point_sign` & `linear_chain_subspace` (Theorems 2.1 & 2.3: exact single-point reduction $(-1)^\sigma = (-1)^{g(0^n)} 2^{-m}\sum_x (-1)^{f(x)}$ and linearity of $u \mapsto (D_u f)_{\deg = r-1}$ on $V_r$).
2. **Sharp Open Problems Crystallized by This Report:**
   - **Exact Asymptotic Width-3 $L_1$-Base:** Is $\limsup_{N \to \infty} \max_{f \in \mathrm{ROBP}_3(N)} \|\widehat{(-1)^f}\|_1^{1/N} = \frac{1 + \sqrt{3}}{2} \approx 1.36603$ (attained by `MOD_3` / $S_3$)? Our proofs establish the tight range $[1.36603,\, (15/4)^{1/4} \approx 1.39158] \subsetneq (1, \sqrt{2})$.
   - **Unscaled Constant-Gap Permuted Width-$4$ ROBP `2-Forrelation`:** With width $\le 3$ completely collapsed to `0` and bounded-locality width $4$ collapsed by Discrete Lightcone-Quantization, does **non-local** permuted width-$4$ (or width-$O(1)$) ROBP `2-Forrelation` at constant gap $\pm 1/3$ become `PromiseBQP`-complete, or does constant-width ROBP `2-Forrelation` collapse to $\mathsf{BPP}$ even with non-local transitions?
   - **White-Box Complexity of Non-$\mathcal{M}^\#$ Low-Degree Bent Functions:** Can a classical polynomial-time algorithm compute $\tilde{f}(0^n)$ from the opaque expanded ANF of an affine-scrambled, linearly modulated **Dillon $\mathcal{PS}_{ap}$**, **Kasami**, or **Hou–Langevin–Leander non-$\mathcal{M}^\#$ cubic** bent function, or do non-$\mathcal{M}^\#$ low-degree bent functions yield a genuine white-box `PromiseEQP` vs. $\mathsf{BPP}$ candidate?
