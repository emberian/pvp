# Mask-Free White-Box Yamakawa–Zhandry (`TFNP ∩ FBQP`) & the Underdetermined MQ Degree Phase Transition

This note documents the mathematical theory and `Classical.choice`-free Lean 4 formalization (`lean/PvPCore/TotalSearchMQ.lean`) of **mask-free white-box total quantum search** (`TFNP ∩ FBQP`, following Yamakawa–Zhandry 2022/2024) and the **underdetermined multivariate quadratic (`Kipnis–Patarin`) algebraic degree phase transition** that governs when white-box classical algebra breaks or fails to break public coordinate hashes.

---

## 1. Why Mask-Free `TFNP ∩ FBQP` Escapes the Forrelation Point-Counting Trap

In white-box 2-Forrelation (`PromiseBQP`), an unmasked circuit pair $(C_f, C_g)$ must synthesize the dual sign $g(y) = \mathrm{sgn}(W_f(y))$ in $\mathrm{poly}(n)$ gates. Whenever $W_f(y)$ itself is classically computable in $\mathrm{poly}(n)$ time (for instance via Schoof/Satoh elliptic-curve point counting on Kloosterman or Artin–Schreier pairs), the expectation
$$\Phi_{f, g} \;=\; \mathbb{E}_{y \in \mathbb{F}_2^n}\!\left[\frac{W_f(y)\, g(y)}{2^{n/2}}\right]$$
has Hasse–Weil bounded summands $|W_f(y) / 2^{n/2}| \le 2 + 2^{-n/2}$ and is immediately decided in classical $\mathsf{BPP}$ via $O(1/\varepsilon^2)$ Hoeffding Monte Carlo samples—unless secret input wire isomorphisms $(A_1, A_2) \in \mathrm{GL}(n, \mathbb{F}_2)^2$ hide the field basis.

**Mask-free white-box Yamakawa–Zhandry (`TFNP ∩ FBQP`) eliminates all three vulnerabilities simultaneously**:
1. **Total search (`TFNP`), no promise gap**: Let $q = 2^m$, let $C = \mathrm{RS}_{\mathbb{F}_q}[n, k]$ ($n \le q - 1$, rate $R = k/n > 1/2$) be a **completely public** Reed–Solomon code on distinct public evaluation points $\alpha_1, \dots, \alpha_n \in \mathbb{F}_q^\times$, and let $h_1, \dots, h_n : \mathbb{F}_q \to \{0, 1\}$ be **completely public** Boolean circuits with $S_i = h_i^{-1}(1)$ ($|S_i| \approx q/2$). A valid witness is any codeword
   $$c = (c_1, \dots, c_n) \in C \cap (S_1 \times \dots \times S_n), \qquad \text{verified in deterministic } \mathsf{P} \text{ by } H_{\mathrm{code}}\, c = 0 \;\land\; \bigwedge_{i=1}^n \big(h_i(c_i) = 1\big).$$
   Whenever $q^k \cdot 2^{-n} = 2^{k m - n} \gg 1$, valid witnesses exist in abundance without any semantic promise.
2. **No dual circuit $C_g$**: Only forward circuits for $h_1, \dots, h_n$ appear in the public instance; no circuit ever computes Walsh coefficients of $h_i$.
3. **Zero secret wire masks $(A_1, A_2)$ needed to defeat classical Monte Carlo sampling**:
   - **Random codeword sampling** ($c \leftarrow C$): hits $S_1 \times \dots \times S_n$ with probability $\prod_{i=1}^n (|S_i|/q) \approx 2^{-n}$.
   - **Random Cartesian-product sampling** ($z \leftarrow S_1 \times \dots \times S_n$, trivial coordinate-wise since $|S_i|/q \approx 1/2$): hits $C$ with probability $q^{-(n-k)} = 2^{-m(n-k)}$.
   - **Random $k$-point Lagrange interpolation** (pick $c_1 \in S_1, \dots, c_k \in S_k$ and uniquely interpolate $c_{k+1}, \dots, c_n$): hits $S_{k+1} \times \dots \times S_n$ with probability $\approx 2^{-(n-k)} = 2^{-(1-R)n}$.

---

## 2. Exact Quantum Fourier Interference & Degree-Invariant Error Mass

Because $C \subseteq \mathbb{F}_{2^m}^n$ is an $\mathbb{F}_{2^m}$-linear subspace and $\mathrm{Tr}_{\mathbb{F}_{2^m}/\mathbb{F}_2}(\lambda s) = 0 \;\forall \lambda \in \mathbb{F}_{2^m} \implies s = 0$, the $\mathbb{F}_{2^m}$-Euclidean dual $C^\perp = \{u \in \mathbb{F}_q^n : \sum_{i=1}^n u_i c_i = 0 \;\forall c \in C\}$ and the $\mathbb{F}_2$-trace dual $C^{\perp_{\mathrm{Tr}}} = \{u \in \mathbb{F}_q^n : \bigoplus_{i=1}^n \mathrm{Tr}(u_i c_i) = 0 \;\forall c \in C\}$ **coincide identically**, and $C^\perp = \mathrm{GRS}_{\mathbb{F}_q}[n, n - k, \mathbf{v}]$ is an explicit Generalized Reed–Solomon code of minimum distance $d(C^\perp) = k + 1$ with public Lagrange multipliers $v_i = \prod_{j \neq i} (\alpha_i - \alpha_j)^{-1}$.

### 2.1 Coherent State Pipeline & Shift-Invariant Uncomputation

1. **Coordinate state preparation**: Independently on each coordinate $i \in \{1, \dots, n\}$, prepare $|\psi_i\rangle = |S_i|^{-1/2} \sum_{z \in S_i} |z\rangle$ in expected $q / |S_i| \approx 2$ trials.
2. **Coordinate-wise $\mathrm{QFT}_{\mathbb{F}_{2^m}}$**: Apply $U_{\mathrm{QFT}} |z\rangle = q^{-1/2} \sum_{y \in \mathbb{F}_q} (-1)^{\mathrm{Tr}(z y)} |y\rangle$ (real involutive $\{H, \mathrm{CNOT}\}$ circuit in polynomial basis). By `hashWalsh_zero`, `hashWalsh_parseval`, and `hashWalsh_nonzero_error_mass` in `lean/PvPCore/TotalSearchMQ.lean`:
   $$|\langle 0 | \hat{\psi}_i \rangle|^2 = \frac{|S_i|}{q}, \qquad \sum_{e_i \in \mathbb{F}_q^\times} |\langle e_i | \hat{\psi}_i \rangle|^2 = 1 - \frac{|S_i|}{q}.$$
   **Theorem (Degree-Invariance of Quantum Error Weight, `hashWalsh_nonzero_error_mass`)**: Both the zero-frequency weight $|S_i|/q$ and the total nonzero symbol-error weight $1 - |S_i|/q$ depend **exclusively on the support cardinality $|S_i|$** and are **100% invariant to the $\mathbb{F}_2$-algebraic degree $\deg_{\mathbb{F}_2}(h_i) \in \{1, 2, \dots, m - 1\}$**.
3. **Coherent dual-code coupling & decoding**: Couple $|C^\perp\rangle = |C^\perp|^{-1/2} \sum_{u \in C^\perp} |u\rangle$ via bitwise XOR $|u\rangle |e\rangle \mapsto |u\rangle |u \oplus e\rangle$, and run an unambiguous decoder $D_{C^\perp}$ (bounded-distance Berlekamp–Welch at radius $t_{\mathrm{BW}} = \lfloor k/2 \rfloor$, unambiguous Sudan bivariate list decoding at $t_{\mathrm{Sudan}} = n - \lfloor\sqrt{n(n - k - 1)}\rfloor - 1$, or coset-leader syndrome decoding when $k/n > \frac{1}{2} + \frac{1}{m}$). Whenever $e \in \mathcal{E}_{\mathrm{good}}$ ($D_{C^\perp}(u \oplus e) = u$ for all $u \in C^\perp$), all coset states $|u \oplus e\rangle$ are pairwise orthonormal, register 1 uncomputes to $|0^n\rangle$ with exact probability $P_{\mathrm{uncompute}} = \sum_{e \in \mathcal{E}_{\mathrm{good}}} |\hat{\Psi}(e)|^2$, and applying $(U_{\mathrm{QFT}}^{-1})^{\otimes n}$ produces:
   $$\Omega(x) = \frac{1}{\sqrt{q^n |C^\perp| P_{\mathrm{uncompute}}}} \left(\sum_{u \in C^\perp} (-1)^{\mathrm{Tr}(u \cdot x)}\right) \left(\sum_{e \in \mathcal{E}_{\mathrm{good}}} \hat{\Psi}(e) (-1)^{\mathrm{Tr}(e \cdot x)}\right).$$

**Theorem (100% Primal-Code Purity & Constructive Amplification, `yzPostQftAmp_factorizes`, `yzPostQftAmp_vanishes_outside_code`, `yzPostQftAmp_on_primal_codeword`)**:
- For **every** non-codeword $x \notin C$ (violating some $u_0 \in C^\perp$ with $\mathrm{Tr}(u_0 \cdot x) = 1$), the shift involution $u \mapsto u \oplus u_0$ negates every summand and forces $\Omega(x) = 0$ **identically**—regardless of whether $\mathcal{E}_{\mathrm{good}}$ truncates the error tail!
- For **every** primal codeword $c \in C$ with balanced hashes ($|S_i| = q/2$) and bounded-distance radius $t$, if $c$ violates $r(c) = |\{i : h_i(c_i) = 0\}|$ hash constraints, the post-$\mathrm{QFT}^{-1}$ amplitude is governed by the **cumulative Krawtchouk sum**:
  $$\Psi_{\mathrm{BD}}(c) = (2 q)^{-n/2} \sum_{w=0}^t K_w\big(r(c);\, n\big), \qquad K_w(r; n) = \sum_{j} (-1)^j \binom{r}{j} \binom{n - r}{w - j}.$$
  On valid witnesses ($r(c) = 0$, i.e. $c \in C \cap (S_1 \times \dots \times S_n)$), all $\sum_{w=0}^t \binom{n}{w}$ error pathways interfere **100% constructively**, yielding conditional single-shot witness fidelity $\Pr[c \in C \cap S \mid \mathrm{ok} = 1] \approx P_{\mathrm{uncompute}} \to 1$ once $k/n > \frac{1}{2} + \frac{1}{m}$.

### 2.2 Finite-Scale Parameter & Sampling Comparison (`m = 3, 4, 5`)

| Field $\mathbb{F}_{2^m}$ | $\mathrm{RS}[n, k]$ | $N_{\mathrm{vars}} = k m$ | $\mathbb{E}[\text{witnesses}]$ | Classical Codeword $2^{-n}$ | Classical Product $q^{-(n-k)}$ | Classical Lagrange $2^{-(n-k)}$ | $t_{\mathrm{BW}} = \lfloor k/2 \rfloor$ | $P_{\mathrm{uncompute}}^{\mathrm{BW}}$ (all $\deg h_i$) |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| $\mathbb{F}_8$ ($m=3$) | $[6, 4]$ | $12$ | $64$ | $0.015625$ | $1.56 \times 10^{-2}$ | $0.2500$ | $2$ | $0.343750$ |
| $\mathbb{F}_8$ ($m=3$) | $[7, 5]$ | $15$ | $256$ | $0.007812$ | $1.56 \times 10^{-2}$ | $0.2500$ | $2$ | $0.226562$ |
| $\mathbb{F}_{16}$ ($m=4$) | $[5, 4]$ | $16$ | $2{,}048$ | $0.031250$ | $6.25 \times 10^{-2}$ | $0.5000$ | $2$ | $0.500000$ |
| $\mathbb{F}_{16}$ ($m=4$) | $[10, 8]$ | $32$ | $4.19 \times 10^6$ | $0.000977$ | $3.91 \times 10^{-3}$ | $0.2500$ | $4$ ($t_{\mathrm{Sudan}}=5$) | $0.376953$ ($0.623$ Sudan) |
| $\mathbb{F}_{32}$ ($m=5$) | $[10, 8]$ | $40$ | $1.07 \times 10^9$ | $0.000977$ | $9.77 \times 10^{-4}$ | $0.2500$ | $4$ ($t_{\mathrm{Sudan}}=5$) | $0.376953$ ($0.623$ Sudan) |
| $\mathbb{F}_{32}$ ($m=5$) | $[14, 10]$ | $50$ | $6.87 \times 10^{10}$ | $0.000061$ | $9.54 \times 10^{-7}$ | $0.0625$ | $5$ ($t_{\mathrm{Sudan}}=6$) | $0.211975$ ($0.395$ Sudan) |

---

## 3. The Underdetermined MQ (`Kipnis–Patarin`) Degree Phase Transition

Why cannot a white-box Yamakawa–Zhandry construction simply instantiate $h_1, \dots, h_n$ with shallow degree-1 or degree-2 Boolean circuits?

Parameterize the message polynomial $P(T) = \sum_{j=0}^{k-1} f_j T^j \in \mathbb{F}_{2^m}[T]_{<k}$ by $N = k \cdot m$ Boolean variables $x \in \mathbb{F}_2^{k m}$. Because addition in $\mathbb{F}_{2^m}$ is bitwise XOR and multiplication by the **public** scalar $\alpha_i^j \in \mathbb{F}_{2^m}$ is an $\mathbb{F}_2$-linear matrix $M_{\alpha_i^j} \in \mathbb{F}_2^{m \times m}$, each coordinate evaluation map $L_i : \mathbb{F}_2^{k m} \to \mathbb{F}_2^m$, $x \mapsto P_x(\alpha_i)$, is **purely $\mathbb{F}_2$-linear** (`IsQuadratic.comp_linear`). Consequently, the witness condition $h_i(P_x(\alpha_i)) = 1$ ($i = 1, \dots, n$) is an **underdetermined system of $n$ polynomial equations in $N = k m \gg n$ Boolean variables** of degree $\deg_{\mathbb{F}_2}(g_i) = \deg_{\mathbb{F}_2}(h_i) = d$.

### 3.1 Shallow Collapse at $d = 1$ and $d = 2$ (Deterministic Polynomial Time $\mathsf{P}$)

- **$d = 1$ (Affine hashes)**: $g_1(x) = \dots = g_n(x) = 1$ is a system of $n$ affine linear equations in $k m$ variables over $\mathbb{F}_2$, solved deterministically in $O((k m)^2 n)$ operations by $\mathbb{F}_2$ Gaussian elimination.
- **$d = 2$ (Quadratic hashes — Common-Isotropic-Subspace Linearization)**:
  For any quadratic polynomial $Q_r : \mathbb{F}_2^N \to \mathbb{F}_2$ ($r = 1, \dots, n$), its second discrete derivative (bilinear polarization)
  $$B_r(u, w) := Q_r(u \oplus w) \oplus Q_r(u) \oplus Q_r(w) \oplus Q_r(0)$$
  is symmetric, alternating ($B_r(u, u) = 0$), $\mathbb{F}_2$-bilinear (`IsQuadratic`), and **shift-invariant** across every affine basepoint $x_0 \in \mathbb{F}_2^N$ (`IsQuadratic.B_shift_invariant`).
  - **Theorem (Simultaneous Isotropic Subspace Linearization, `quadratic_linearizes_on_isotropic_span` & `simultaneous_quadratic_system_linearizes`)**:
    For *any* tuple $v_1, \dots, v_s \in \mathbb{F}_2^N$ that is strictly upper-triangularly $B_r$-orthogonal ($B_r(v_j, v_k) = 0$ for all $1 \le j < k \le s$ and $1 \le r \le n$; diagonal self-isotropy $j = k$ is unneeded because scalars $c_j \in \{0, 1\}$ do not repeat), **every** $Q_r$ collapses identically on every coset $x_0 \oplus \mathrm{span}(v_1, \dots, v_s)$ to an exact affine $\mathbb{F}_2$-linear form:
    $$Q_r\!\left(x_0 \oplus \bigoplus_{j=1}^s c_j v_j\right) = Q_r(x_0) \oplus \bigoplus_{j=1}^s c_j \Big(Q_r(x_0 \oplus v_j) \oplus Q_r(x_0)\Big).$$
  - **Theorem (Guaranteed Deterministic $N \ge n^2$ Common Isotropic Subspace, `exists_common_isotropic_subspace_f2` & `exists_n_dim_isotropic_subspace_of_sq_le`)**:
    Whereas Kipnis–Patarin (1999) recovers a *planted* Oil subspace at $N \ge 2n$ and generic isotropic $n$-planes exist on the Grassmannian $\mathrm{Gr}(n, N)$ once $n(N - n) \ge n\binom{n}{2} \iff N \ge \frac{n(n+1)}{2}$, **sequential polar-hyperplane Gaussian elimination** constructs an explicit $s$-dimensional linearly independent common isotropic subspace in deterministic $O(s^2 n N^2)$ operations **without any planted trapdoor** whenever $(s - 1)(n + 1) < N$—and in particular an **$n$-dimensional** common isotropic subspace whenever **$N \ge n^2$**!
  - **Theorem (Reed–Solomon Root-Pinned Threshold Reduction $m \ge 4(n - k)$, `reed_solomon_pinned_isotropic_subspace`)**:
    Exploiting the Reed–Solomon structure directly, for any rate $k/n \ge 1/2$ (`n ≤ 2k`, `k < n`), deterministically pinning $r = 2k - n$ coordinates $c_1^* \in S_1, \dots, c_r^* \in S_r$ leaves $n' = 2(n - k)$ quadratic equations on an affine polynomial subspace of dimension $N' = (n - k) m$ bits. Whenever **$m \ge 4(n - k)$**, we have $(n')^2 = 4(n - k)^2 \le (n - k) m = N'$ unconditionally—collapsing the entire degree-2 white-box Yamakawa–Zhandry system to deterministic $\mathbb{F}_2$ linear algebra even at arbitrarily large block lengths $n$ where raw $k m \ll n^2$!

### 3.2 High-Degree Survival at $d \ge 3$ and $d = m - 1$ (`Tr(λ z^{2^m - 2})`)

Why does Common-Isotropic-Subspace Linearization fail sharply once $\deg_{\mathbb{F}_2}(h_i) \ge 3$ (and maximally at finite-field inversion $h_i(z) = \mathrm{Tr}(\lambda_i (z \oplus \sigma_i)^{2^m - 2}) \oplus \beta_i$ of exact balanced degree $d = m - 1$)?

1. **Exact 3rd-Derivative Obstruction (`IsQuadratic_iff_T3_zero`)**:
   `IsQuadratic Q` holds **if and only if** the trilinear polarization
   $$T_3(Q; u, v, w) := B_{Q(u \oplus \cdot)}(v, w) \oplus B_Q(v, w)$$
   vanishes identically. Once $d \ge 3$, $T_3 \not\equiv 0$: $B_{Q(x_0 \oplus \cdot)}$ rotates with the basepoint $x_0$, and vanishing of 2-body polarizations $B_Q(v_j, v_k) = 0$ at a basepoint **fails to kill cubic and higher multilinear cross-terms** $\bigoplus_{j < k < \ell} T_3(Q; v_j, v_k, v_\ell)\, c_j c_k c_\ell \oplus \cdots$ on $\mathrm{span}(v_1, \dots, v_s)$.
2. **Certified Counterexample for All Degrees $d \ge 3$ (`cubicAnd3_pairwise_isotropic_yet_non_affine` & `high_degree_andAll_isotropic_yet_non_affine`)**:
   For $Q(x) = x_0 \land x_1 \land \dots \land x_{d-1}$ ($d \ge 3$), **every pair** of standard basis vectors $e_j, e_k$ satisfies $B_Q(e_j, e_k) = 0$ (because $0, e_j, e_k, e_j \oplus e_k$ all have Hamming weight $\le 2 < d$), so a 2-body isotropic solver accepts the full space $\mathbb{F}_2^d$—yet at $c = (1, \dots, 1)$, $Q(e_0 \oplus \dots \oplus e_{d-1}) = 1$ while the affine formula predicts $0$.
3. **Collapse of Multi-Basepoint Global Flat Subspaces**:
   Demanding $B_{g_i(z \oplus \cdot)}(v_1, w) = 0$ across **all** basepoints $z \in \mathbb{F}_2^{k m}$ simultaneously imposes $(n - k + 1)$ independent APN/inversion derivative conditions on every nonzero codeword $\delta = L(v_1) \in C \setminus \{0\}$, collapsing the global flat radical to the trivial 1-dimensional line $\mathrm{span}(v_1)$, while Macaulay degree-$d$ relinearization requires $\sum_{j=0}^d \binom{k m}{j}$ monomial columns—exponential as $d = m - 1$ grows.

---

## 4. Machine-Checked Theorem Ledger (`lean/PvPCore/TotalSearchMQ.lean`)

Every declaration in `lean/PvPCore/TotalSearchMQ.lean` (1,866 lines, zero external imports) compiles cleanly under `lake env lean PvPCore/TotalSearchMQ.lean` with **0 errors, 0 warnings, 0 `Classical.choice`, and 0 `sorryAx`** (depending at most on `[propext, Quot.sound]` from `funext`, with algebraic core and kernel witnesses depending on **zero axioms**):

| Theorem / Definition | Statement & Significance | Axiom Footprint |
|---|---|---|
| `quadratic_affine_on_isotropic_pair` | $B_Q(u, w) = 0 \implies Q(u \oplus w) = Q(u) \oplus Q(w) \oplus Q(0)$ | *none* |
| `IsQuadratic.comp_linear` | Reed–Solomon $\mathbb{F}_2$-linear evaluation pullbacks preserve `IsQuadratic` | *none* |
| `IsQuadratic_iff_T3_zero` | `IsQuadratic Q` $\iff$ trilinear polarization $T_3(Q; u, v, w) \equiv 0$ | `[Quot.sound]` |
| `IsQuadratic.B_shift_invariant` | $B_{Q(x_0 \oplus \cdot)}(u, w) = B_Q(u, w)$ for all basepoints $x_0 \in \mathbb{F}_2^N$ | `[Quot.sound]` |
| `IsQuadratic.eval_linComb` | Exact Gauss–Taylor expansion of $Q(\bigoplus_j c_j v_j)$ on arbitrary tuples $v$ | `[propext, Quot.sound]` |
| `IsQuadratic_iff_exists_evalQuadForm` | `IsQuadratic Q` $\iff$ $Q$ equals a syntactic degree-$\le 2$ ANF `evalQuadForm` | `[propext, Quot.sound]` |
| `quadratic_linearizes_on_isotropic_span` | Pairwise $B_Q$-orthogonal $v_1, \dots, v_s$ reduces $Q(\mathrm{linComb}\, c\, v)$ to exact affine parity | `[propext, Quot.sound]` |
| `quadratic_linearizes_on_isotropic_coset` | Single common isotropic tuple linearizes $Q$ simultaneously on *every* affine coset $x_0 \oplus W$ | `[propext, Quot.sound]` |
| `simultaneous_quadratic_system_linearizes` | $n$ quadratic equations on $\mathrm{span}(v)$ $\iff$ exact $n \times s$ $\mathbb{F}_2$ linear system $A c = b$ | `[propext, Quot.sound]` |
| `exists_nonzero_kernel_f2` | Computable $\mathbb{F}_2$ Gaussian elimination builds nonzero kernel vectors for $r < c$ | `[propext, Quot.sound]` |
| `exists_common_isotropic_subspace_f2` | For $(s - 1)(n + 1) < N$, builds $s$ $\mathbb{F}_2$-independent vectors simultaneously linearizing $Q_1, \dots, Q_n$ | `[propext, Quot.sound]` |
| `exists_n_dim_isotropic_subspace_of_sq_le` | For $N \ge n^2 \ge 1$, guarantees an $n$-dimensional common isotropic linearization subspace | `[propext, Quot.sound]` |
| `reed_solomon_pinned_isotropic_subspace` | For $\mathrm{RS}_{\mathbb{F}_{2^m}}[n, k]$ with $k/n \ge 1/2$ and $m \ge 4(n-k)$, root-pinning $r = 2k - n$ points triggers guaranteed isotropic linearization even when $k m \ll n^2$ | `[propext, Quot.sound]` |
| `cubicAnd3_pairwise_isotropic_yet_non_affine` | Explicit $d = 3$ obstruction: $e_0, e_1, e_2$ are pairwise $B$-isotropic yet $Q(e_0 \oplus e_1 \oplus e_2) = 1 \neq 0$ | *none* |
| `high_degree_andAll_isotropic_yet_non_affine` | Generalizes the 2-body isotropic linearization obstruction to **every** degree $d \ge 3$ | `[propext, Quot.sound]` |
| `dual_subspace_walsh_vanishes_of_violator` | Shift involution $u \mapsto u \oplus u_0$ proves $\sum_{u \in C^\perp} (-1)^{\langle u, x \rangle} = 0$ whenever $x \notin C$ | `[propext, Quot.sound]` |
| `yzPostQftAmp_vanishes_outside_code` | Coherent Yamakawa–Zhandry post-$\mathrm{QFT}^{-1}$ amplitude is **identically $0$** outside $C$ for any decodable error set $\mathcal{E}_{\mathrm{good}}$ | `[propext, Quot.sound]` |
| `yzPostQftAmp_on_primal_codeword` | Constructive $|C^\perp|$ amplification on every primal codeword $c \in C$ | `[propext, Quot.sound]` |
| `walshTransformInt_parseval` | Exact Parseval identity $\sum_e (W f)(e)^2 = 2^m \sum_z f(z)^2$ on $\{0, 1\}^m$ | `[propext, Quot.sound]` |
| `hashWalsh_nonzero_error_mass` | Nonzero coordinate QFT error weight equals $\|S\|(2^m - \|S\|)$, **100% independent of $\deg_{\mathbb{F}_2}(h)$** | `[propext, Quot.sound]` |
| `concrete_mq_2x4_isotropic_witness` | Kernel-executed $2 \times 4$ non-affine MQ witness solved via its 2D common isotropic subspace | *none* |
| `concrete_yz_parity4_interference_witness` | Kernel-executed $[4, 3]$ code witness verifying exact `0` outside $C$ and constructive witness peak | *none* |
