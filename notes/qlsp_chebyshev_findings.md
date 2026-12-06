# Blueprint 3: White-Box `QLSP` (HHL) Krylov Structure vs. Symbolic Chebyshev Contraction

**Code:** `src/pvp_core/qlsp_chebyshev.py`  
**Verification Suite:** `tests/test_qlsp_chebyshev.py`

---

## Executive Summary

We investigate the exact computational boundary between white-box symbolic Chebyshev inversion and `PromiseBQP`-complete sparse matrix inversion (`QLSP` / HHL) in the full-rank regime where $\|A\|_{\mathrm{op}} = 1$, $\|A^{-1}\|_{\mathrm{op}} = \kappa \le \mathrm{poly}(n)$, and $\|A\|_F = \Theta(2^{n/2})$ (strictly outside Ewin Tang's low-Frobenius dequantization regime).

Theorems 1–3 below are proved; the truncation results (item 3) are experiments with one heuristic (computational-basis or Pauli top-$M$ truncation of the Chebyshev recurrence) across $n = 6 \dots 12$ qubits:

1. **Exact Polynomial Krylov Collapse of `PromiseBQP`-Complete HHL Matrices (Theorems 1–2):**  
   For **every** $n$-qubit $T$-gate quantum circuit $U = U_T \cdots U_1$ over $\{\mathrm{Toffoli}, H\}$ and **every** orthogonal readout projector $\Pi_{\mathrm{read}}$ (both rank-1 $|0^n\rangle\langle 0^n|$ and single-qubit $|1\rangle\langle 1|_0 \otimes I_{n-1}$), the exact Krylov subspace $\mathcal{K}(A_{\mathrm{FK}}, e_0) = \mathrm{span}\{A_{\mathrm{FK}}^k e_0 : k \ge 0\}$ of the $(T+1)2^n \times (T+1)2^n$ Feynman-Kitaev / HHL clock matrix has dimension **at most $2(T+1)$** — completely independent of $2^n$:
   - $\dim \mathcal{K}(A_{\mathrm{FK}}, e_0) = T + 1$ when $p = \|\Pi_{\mathrm{read}} U |0^n\rangle\|^2 \in \{0, 1\}$,
   - $\dim \mathcal{K}(A_{\mathrm{FK}}, e_0) = 2(T + 1)$ **identically** whenever $0 < p < 1$,
   - This bound **persists** even when the Feynman-Kitaev input penalty $H_{\mathrm{in}} = \beta |0\rangle\langle 0| \otimes (I - |0^n\rangle\langle 0^n|)$ is turned on (via Jordan's two-projector lemma), and extends as $\le 4(T+1)$ to the linear-overlap $\kappa = \Theta(T)$ Hermitianized Dirac matrix encoding $\langle 0^n | U | 0^n \rangle$ directly.

2. **Exact Closed-Form Lanczos Tridiagonalization & The Single-Scalar Quantum Bottleneck (Theorems 2–3):**  
   In both the $\kappa = \Theta(T)$ hopping clock matrix $A_{\mathrm{hop}}$ and the $\kappa = \Theta(T^2)$ Feynman-Kitaev Laplacian $A_{\mathrm{FK}}^{(2)}$, **every single entry** of the $(2T+2)\times(2T+2)$ Lanczos tridiagonal matrix $T_{\mathrm{Lanczos}}$ is a circuit-independent constant except the single $2\times 2$ center block at $(T, T+1)$:
   $$\frac{\gamma}{c} \begin{pmatrix} p & \sqrt{p(1-p)} \\ \sqrt{p(1-p)} & 1 - p \end{pmatrix}.$$
   Correspondingly, the Hankel moments $\mu_m = \langle e_0 | A_{\mathrm{hop}}^m | e_0 \rangle$ are **identically independent of $U$** for all $m \le 2T$ (and exact zero for odd $m \le 2T$), splitting at $m = 2T+1$ by exactly $\frac{\gamma}{c^{2T+1}} p$ (verified both in exact $\mathbb{Z}[1/\sqrt{2}]$ `DyadicMat` arithmetic and to $10^{-26}$ at $T=41$). Thus polynomial Krylov dimension does **not** collapse `PromiseBQP` to `P`: Lanczos requires only $2(T+1)$ iterations, but its basis vector $q_t = |t\rangle \otimes V_t |0^n\rangle$ is the full $2^n$-amplitude quantum state, and the single scalar $\alpha_T = \frac{\gamma}{c} p$ IS the `PromiseBQP`-complete overlap itself.

3. **Three-Regime Phase Diagram for White-Box Symbolic Chebyshev Truncation ($n = 6 \dots 12$):**
   - **Regime I — Generic Gapped Frustrated 2-Local Pauli Hamiltonians** ($A = \alpha I + \beta H_{\mathrm{local}}$, $\kappa \in \{4, 8, 16\}$): Despite full rank $\|A\|_F = \Theta(2^{n/2})$, **computational-basis top-$M$ Chebyshev truncation succeeds with tiny budget** ($M = 64$, i.e. $1.56\%$ of $2^{12}$, achieves $0.52\%$ relative error at $n=12, \kappa=16$ for bulk-energy $|0^n\rangle$, and $M = 256$ achieves $0.57\%$ even when $|0^n\rangle$ is aligned near the spectral gap edge $\lambda_{\min} = 1/\kappa$). Local Lieb-Robinson / Green's-function decay keeps $A^{-1}|0^n\rangle$ concentrated in a low-Hamming-weight ball around $|0^n\rangle$. **Pauli-propagation truncation is $10\times\text{--}100\times$ worse** at equal budget because operator space ($4^n$) wastes capacity tracking off-origin $Z$-strings and global operator growth.
   - **Regime II — Bipartite Signed-Pauli Expander Walk `QLSP` Matrices** ($A = \alpha Z_0 + \beta X_0 \otimes M$, indefinite spectrum in $[-1, -1/\kappa]\cup[1/\kappa, 1]$): Rapid delocalization across $2^n$ vertices ($|w_k(x)| \sim 2^{-n/2}$) defeats **both** state-space and Pauli-space truncation. At $n = 12, \kappa = 16$, keeping $M = 1024$ states ($25\%$ of $2^{12}$) still yields $38.4\%$ error (despite $91.5\%$ per-step L2 mass retention!), and Pauli top-$M_p = 1024$ blows up to $116.1\%$ error. Over $n = 6 \dots 12$ the budget this heuristic needs grows roughly like a constant fraction of $2^n$; $M = \Theta(2^n)$ is an extrapolation for this one heuristic, not a lower bound.
   - **Regime III — HHL Loschmidt-Echo Clock Matrices** ($A_{\mathrm{hop}}$ on $U = V^\dagger V = I$, $p = 1$, exact Krylov dim $= T+1$): These instances are $V^\dagger V$ echoes whose answer $p = 1$ is known in advance, so they test the truncation heuristic, not the hardness of the problem. Even though both $|0\rangle|0^n\rangle$ and $|T\rangle U|0^n\rangle = |T\rangle|0^n\rangle$ are 1-sparse, the Chebyshev wavepacket must traverse midpoint slices where $|V_t 0^n\rangle$ disperses to $\sim 2^{-n/2}$. On non-Clifford CCZ-hypergraph echoes at $n = 10$ ($2^{10}=1024$, $T=55$, $\kappa=51.23$, $d=863$), even giving **per-slice** budget $M_s = 512$ ($50\%$ of $2^{10}$ on every clock slice — $28{,}672$ states!) triggers catastrophic Chebyshev-Green's-function blowup ($2260.8\%$ relative error, $\hat{y} = -23.57$ vs $-0.9985$), and $M_s = 768$ ($75\%$ per slice!) still has $25.4\%$ error.

---

## 1. Exact Mathematical Proofs

### 1.1 Real Symmetric Pauli Algebra & Exact Commuting-Pair Chebyshev Recurrence

Define the real $n$-qubit signed bit-flip/phase basis operators for $x_m, z_m \in \{0, \dots, 2^n - 1\}$:
$$E(x_m, z_m) |x\rangle := (-1)^{\mathrm{popcount}(x \ \& \ z_m)} |x \oplus x_m\rangle.$$
Their multiplication and transpose rules are closed over $\mathbb{R}$:
$$E(x_1, z_1) E(x_2, z_2) = (-1)^{\mathrm{popcount}(x_2 \ \& \ z_1)} E(x_1 \oplus x_2, z_1 \oplus z_2), \qquad E(x_m, z_m)^T = (-1)^{\mathrm{popcount}(x_m \ \& \ z_m)} E(x_m, z_m).$$

**Proposition 1 (Real Symmetry & Exact Frobenius Norm).**  
$E(x_m, z_m)$ is real symmetric (and involutory, $E^2 = I$) if and only if $\mathrm{popcount}(x_m \ \& \ z_m) \equiv 0 \pmod 2$. Any linear combination $A = \sum_{r=1}^m c_r E(x_r, z_r)$ of distinct real symmetric Paulis satisfies:
$$\|A\|_F = \sqrt{\mathrm{Tr}(A^T A)} = 2^{n/2} \sqrt{\sum_{r=1}^m c_r^2}.$$
Hence whenever $\sum_r c_r^2 = \Theta(1)$ (as in all well-conditioned gapped QLSP instances with $\|A\|_{\mathrm{op}} = 1$), $\|A\|_F = \Theta(2^{n/2})$ grows exponentially in $n$.

**Theorem 4 (Exact Commuting-Pair Pauli Chebyshev Recurrence).**  
Let $A = \sum_r c_r P_r$ be a real symmetric Pauli sum. Because $O_k := T_k(A)$ is a real polynomial in $A$, $O_k$ is real symmetric and commutes with $A$: $2 A O_k = A O_k + O_k A$. For any two real symmetric Paulis $P_r, Q_s$, their anticommutator satisfies:
$$P_r Q_s + Q_s P_r = \begin{cases} 2 (-1)^{\mathrm{popcount}(x_s \ \& \ z_r)} E(x_r \oplus x_s, z_r \oplus z_s) & \text{if } [P_r, Q_s] = 0, \\ 0 & \text{if } \{P_r, Q_s\} = 0. \end{cases}$$
Moreover, when $[P_r, Q_s] = 0$, $\mathrm{popcount}((x_r \oplus x_s) \ \& \ (z_r \oplus z_s)) \equiv 0 \pmod 2$, so the product remains real symmetric. Thus the symmetrized recurrence $O_{k+1} = A O_k + O_k A - O_{k-1}$ only ever combines commuting Pauli pairs, maintains exact real symmetry under truncation, and is **100% exact** when untruncated, with readout $\langle 0^n | O_k | 0^n \rangle = \sum_{x_s = 0} d_s^{(k)}$. (Verified to $< 10^{-12}$ against dense $T_k(A)|0^n\rangle$ in `test_real_pauli_engine_and_commuting_recurrence`.)

---

### 1.2 Feynman-Kitaev / HHL Clock Constructions

Given an $n$-qubit $T$-gate real orthogonal circuit $U = U_T \cdots U_1$ (with $U_t \in \{\mathrm{Toffoli}, H, X, Z, \mathrm{CNOT}, I\}$ and prefix unitaries $V_0 = I$, $V_t = U_t \cdots U_1$, $V_T = U$) and an orthogonal readout projector $\Pi_{\mathrm{read}}$ ($\Pi_{\mathrm{read}}^\dagger = \Pi_{\mathrm{read}} = \Pi_{\mathrm{read}}^2$), define the acceptance probability $p := \|\Pi_{\mathrm{read}} U |0^n\rangle\|^2 = \langle 0^n | U^\dagger \Pi_{\mathrm{read}} U | 0^n \rangle$ and amplitude $\alpha := \langle 0^n | U | 0^n \rangle$.

We construct three white-box symmetric $O(1)$-sparse HHL clock matrices normalized to $\|A\|_{\mathrm{op}} = 1$:

1. **Discrete-Dirac Hopping Clock ($A_{\mathrm{hop}}$, odd $T$, even $L = T+1$, $\dim = (T+1)2^n$, $\kappa = \Theta(T)$):**
   $$A_{\mathrm{hop}} = \frac{1}{c} \left[ \sum_{t=0}^{T-1} \Big( |t+1\rangle\langle t| \otimes U_{t+1} + |t\rangle\langle t+1| \otimes U_{t+1}^\dagger \Big) + \gamma \, |T\rangle\langle T| \otimes \Pi_{\mathrm{read}} \right].$$
   Since $L = T+1$ is even, the path adjacency matrix $P_L$ is invertible with $(P_L^{-1})_{0,0} = (P_L^{-1})_{T,T} = 0$, $(P_L^{-1})_{0,T} = (-1)^{(T-1)/2}$, $\|P_L^{-1}\|_{\mathrm{op}} = \frac{1}{2\sin(\pi / (2L+2))} \approx \frac{L+1}{\pi}$, and $\|P_L^{-1} |T\rangle\|_2^2 = L/2$. By Sherman-Morrison on the $\widetilde{\Pi} = +1$ and $\widetilde{\Pi} = 0$ sectors:
   $$(A_{\mathrm{hop}}^{-1} e_0)_0 = - c \gamma \, p, \qquad \kappa(A_{\mathrm{hop}}) = \Theta(T).$$
   For $\gamma = 1/2$, $c \approx 2.04$, giving an $O(1)$ signal $-1.02 \, p$ with $\kappa \approx 0.91 T$ and row sparsity $\le 4$.

2. **Feynman-Kitaev Laplacian Clock ($A_{\mathrm{FK}}^{(2)}$, any $T \ge 1$, $\dim = (T+1)2^n$, $\kappa = \Theta(T^2)$):**
   $$A_{\mathrm{FK}}^{(2)} = \frac{1}{c} \Big( \mu I + H_{\mathrm{prop}} + \beta_{\mathrm{in}} H_{\mathrm{in}} + \gamma \, |T\rangle\langle T| \otimes \Pi_{\mathrm{read}} \Big),$$
   where $H_{\mathrm{prop}} = \sum_{t=0}^{T-1} (|t\rangle\langle t| \otimes I + |t+1\rangle\langle t+1| \otimes I - |t+1\rangle\langle t| \otimes U_{t+1} - |t\rangle\langle t+1| \otimes U_{t+1}^\dagger)$, $H_{\mathrm{in}} = |0\rangle\langle 0| \otimes (I - |0^n\rangle\langle 0^n|)$, and $\mu = (T+1)^{-2}$. For $\beta_{\mathrm{in}} = 0$ and $G := (\mu I + L_{T+1})^{-1}$:
   $$(A_{\mathrm{FK}}^{(2)-1} e_0)_0 = c G_{0,0} - c \frac{\gamma G_{0,T}^2}{1 + \gamma G_{T,T}} \, p, \qquad \kappa(A_{\mathrm{FK}}^{(2)}) = \Theta(T^2).$$

3. **Linear-Overlap Hermitianized Dirac Clock ($\mathcal{A}_{\mathrm{Dirac, lin}}$, any $T \ge 1$, $\dim = 2(T+1)2^n$, $\kappa = \Theta(T)$):**
   Let $B = I - \sum_{t=0}^{T-1} |t+1\rangle\langle t| \otimes U_{t+1}$ and $D_{\mathrm{lin}} = \gamma (|T\rangle\langle 0| + |0\rangle\langle T|) \otimes |0^n\rangle\langle 0^n|$. Set:
   $$\mathcal{A}_{\mathrm{Dirac, lin}} = \frac{1}{c} \begin{pmatrix} 0 & B \\ B^\dagger & -D_{\mathrm{lin}} \end{pmatrix} \implies \mathcal{A}_{\mathrm{Dirac, lin}}^{-1} = c \begin{pmatrix} (B^\dagger)^{-1} D_{\mathrm{lin}} B^{-1} & (B^\dagger)^{-1} \\ B^{-1} & 0 \end{pmatrix}.$$
   Since $B^{-1} |0, 0^n\rangle = \sum_{t=0}^T |t\rangle \otimes V_t |0^n\rangle$, evaluating $\langle e_0 | \mathcal{A}_{\mathrm{Dirac, lin}}^{-1} | e_0 \rangle$ directly yields:
   $$(\mathcal{A}_{\mathrm{Dirac, lin}}^{-1} e_0)_0 = 2 c \gamma \, \langle 0^n | U | 0^n \rangle = 2 c \gamma \, \alpha, \qquad \kappa(\mathcal{A}_{\mathrm{Dirac, lin}}) = \Theta(T)$$
   (using $\|(B^\dagger)^{-1} D_{\mathrm{lin}} B^{-1}\|_{\mathrm{op}} \le 2 \gamma \sqrt{T+1} = O(\sqrt{T})$ while $\|B^{-1}\|_{\mathrm{op}} \approx \frac{2}{\pi}(T+1)$).

---

### 1.3 Theorem 1: Exact Polynomial Krylov Collapse ($\dim \mathcal{K} \le 2(T+1)$)

**Theorem 1.** *Let $A \in \{A_{\mathrm{hop}}, A_{\mathrm{FK}}^{(2)}\}$ (with $\beta_{\mathrm{in}} = 0$) and $e_0 = |0\rangle \otimes |0^n\rangle$. Then for every circuit $U = U_T \cdots U_1$ and every orthogonal projector $\Pi_{\mathrm{read}}$:*
$$\dim \mathcal{K}(A, e_0) = \begin{cases} T + 1 & \text{if } p \in \{0, 1\}, \\ 2(T + 1) & \text{if } 0 < p < 1. \end{cases}$$

**Proof.**  
Conjugate by the clock-controlled history unitary $W = \sum_{t=0}^T |t\rangle\langle t| \otimes V_t$. Because $V_0 = I$ and $V_{t+1}^\dagger U_{t+1} V_t = I$, we have $W^\dagger e_0 = e_0$ and:
$$\widetilde{A} := W^\dagger A W = \frac{1}{c} \Big( M_{\mathrm{clock}} \otimes I_{2^n} + \gamma \, |T\rangle\langle T| \otimes \widetilde{\Pi} \Big), \qquad \widetilde{\Pi} := U^\dagger \Pi_{\mathrm{read}} U,$$
where $M_{\mathrm{clock}} = P_{T+1}$ (hopping) or $\mu I + L_{T+1}$ (Laplacian). Since $\Pi_{\mathrm{read}}$ is an orthogonal projector, $\widetilde{\Pi}^2 = \widetilde{\Pi} = \widetilde{\Pi}^\dagger$. Define the at-most-2-dimensional data subspace:
$$\mathcal{S}_{\mathrm{data}} := \mathrm{span}\big\{ |0^n\rangle, \; \widetilde{\Pi} |0^n\rangle \big\}.$$
- If $p = 0$, $\widetilde{\Pi}|0^n\rangle = 0$; if $p = 1$, $\widetilde{\Pi}|0^n\rangle = |0^n\rangle$. In both cases $\dim \mathcal{S}_{\mathrm{data}} = 1$, and $\widetilde{A}|_{\mathbb{C}^{T+1} \otimes \mathcal{S}_{\mathrm{data}}}$ is the unreduced $(T+1)\times(T+1)$ Jacobi matrix $\widetilde{A}_- = \frac{1}{c} M_{\mathrm{clock}}$ (for $p=0$) or $\widetilde{A}_+ = \frac{1}{c}(M_{\mathrm{clock}} + \gamma |T\rangle\langle T|)$ (for $p=1$). Every unreduced symmetric tridiagonal matrix has simple eigenvalues and cyclic first basis vector $|0\rangle$, so $\dim \mathcal{K}(A, e_0) = T+1$.
- If $0 < p < 1$, the orthonormal vectors $|u_+\rangle := \widetilde{\Pi}|0^n\rangle / \sqrt{p}$ and $|u_-\rangle := (I - \widetilde{\Pi})|0^n\rangle / \sqrt{1-p}$ span $\mathcal{S}_{\mathrm{data}}$, satisfy $\widetilde{\Pi}|u_+\rangle = |u_+\rangle$, $\widetilde{\Pi}|u_-\rangle = 0$, and decompose $|0^n\rangle = \sqrt{p}|u_+\rangle + \sqrt{1-p}|u_-\rangle$. Therefore $\mathcal{V} = \mathbb{C}^{T+1} \otimes \mathcal{S}_{\mathrm{data}}$ is $\widetilde{A}$-invariant and $\widetilde{A}|_{\mathcal{V}}$ block-diagonalizes completely:
  $$\widetilde{A}|_{\mathcal{V}} = \widetilde{A}_+ \oplus \widetilde{A}_-, \qquad W^\dagger e_0 = \sqrt{p} (|0\rangle \otimes |u_+\rangle) + \sqrt{1-p} (|0\rangle \otimes |u_-\rangle).$$
  Hence $\dim \mathcal{K}(A, e_0) \le 2(T+1)$. Furthermore, because $|T\rangle$ has strictly nonzero overlap with every eigenvector of the unreduced tridiagonal matrix $M_{\mathrm{clock}}$ (the last component of any eigenvector of an unreduced Jacobi matrix cannot vanish without forcing the entire eigenvector to vanish by recurrence), the rank-1 perturbation $\widetilde{A}_+ = \widetilde{A}_- + \frac{\gamma}{c}|T\rangle\langle T|$ causes **strict Sturm interlacing** of eigenvalues: $\operatorname{spec}(\widetilde{A}_+) \cap \operatorname{spec}(\widetilde{A}_-) = \emptyset$. Therefore all $2(T+1)$ eigenvalues of $\widetilde{A}_+ \oplus \widetilde{A}_-$ are distinct and have strictly nonzero overlap with $W^\dagger e_0$, forcing $\dim \mathcal{K}(A, e_0) = \mathbf{2(T+1)}$ identically. $\blacksquare$

**Corollary 1a (Persistence under Input Penalty $H_{\mathrm{in}}$, Jordan's Two-Projector Lemma).**  
When $\beta_{\mathrm{in}} > 0$, $W^\dagger H_{\mathrm{in}} W = |0\rangle\langle 0| \otimes (I - \Pi_0)$ where $\Pi_0 = |0^n\rangle\langle 0^n|$. Because $\Pi_0$ is rank-1, $\Pi_0(\widetilde{\Pi}|0^n\rangle) = p |0^n\rangle \in \mathcal{S}_{\mathrm{data}}$, so $\mathcal{S}_{\mathrm{data}}$ remains invariant under **both** $\Pi_0$ and $\widetilde{\Pi}$! Consequently $\mathbb{C}^{T+1} \otimes \mathcal{S}_{\mathrm{data}}$ is still $\widetilde{A}$-invariant and $\dim \mathcal{K}(A_{\mathrm{FK}}^{(2)}, e_0) \le 2(T+1)$ for all $\beta_{\mathrm{in}} \ge 0$. $\blacksquare$

**Corollary 1b (Dirac Linear-Overlap Clock Matrix).**  
Conjugating $\mathcal{A}_{\mathrm{Dirac, lin}}$ by $\mathrm{diag}(W, W)$ transforms $D_{\mathrm{lin}}$ into $\gamma(|T\rangle\langle 0| \otimes U^\dagger |0^n\rangle\langle 0^n| + |0\rangle\langle T| \otimes |0^n\rangle\langle 0^n| U)$. The 2-dimensional data subspace $\mathcal{S}_{\mathrm{lin}} = \mathrm{span}\{|0^n\rangle, U^\dagger |0^n\rangle\}$ is invariant under both $U^\dagger |0^n\rangle\langle 0^n|$ and $|0^n\rangle\langle 0^n| U$, so $\mathcal{K}(\mathcal{A}_{\mathrm{Dirac, lin}}, e_0) \subseteq \mathbb{C}^2 \otimes \mathbb{C}^{T+1} \otimes \mathcal{S}_{\mathrm{lin}}$ has dimension $\le 4(T+1)$ (and $\le 2(T+1)$ when $|\alpha| = 1$). $\blacksquare$

---

### 1.4 Theorems 2 & 3: Closed-Form Lanczos Tridiagonalization & Hankel Moment Circuit-Blindness

**Theorem 2 (Exact Lanczos Tridiagonal Matrix of $A_{\mathrm{hop}}$).**  
For $0 < p < 1$, running exact Lanczos on $(A_{\mathrm{hop}}, e_0)$ produces orthonormal basis vectors:
$$q_t = |t\rangle \otimes V_t |0^n\rangle \quad (0 \le t \le T), \qquad q_{T+1+s} = |T-s\rangle \otimes V_{T-s}\big(\sqrt{1-p}|u_+\rangle - \sqrt{p}|u_-\rangle\big) \quad (0 \le s \le T),$$
with zero residual at $j = 2T+1$, and exact $(2T+2)\times(2T+2)$ Lanczos tridiagonal matrix:
$$T_{\mathrm{Lanczos}}(A_{\mathrm{hop}}) = \frac{1}{c} \begin{pmatrix}
0 & 1 & & & & & \\
1 & \ddots & 1 & & & & \\
& 1 & \mathbf{\gamma p} & \mathbf{\gamma\sqrt{p(1-p)}} & & & \\
& & \mathbf{\gamma\sqrt{p(1-p)}} & \mathbf{\gamma(1-p)} & 1 & & \\
& & & 1 & \ddots & 1 & \\
& & & & 1 & 0 &
\end{pmatrix}.$$
(For $A_{\mathrm{FK}}^{(2)}$ with $\beta_{\mathrm{in}} = 0$, the identical basis — up to alternating signs $(-1)^j$ — yields the exact same center $2\times 2$ coupling shifted by the Laplacian diagonal $\frac{1}{c}(\mu+1, \mu+2, \dots, \mu+1)$.)

**Proof.** Direct substitution: for $0 \le t < T$, $A_{\mathrm{hop}} q_t = \frac{1}{c} q_{t-1} + \frac{1}{c} q_{t+1}$ gives $\alpha_t = 0, \beta_{t+1} = 1/c$. At $t = T$, writing $|\psi_T\rangle = \sqrt{p} V_T|u_+\rangle + \sqrt{1-p} V_T|u_-\rangle$ and $|\psi_T^\perp\rangle = \sqrt{1-p} V_T|u_+\rangle - \sqrt{p} V_T|u_-\rangle$, we have $\Pi_{\mathrm{read}}|\psi_T\rangle = \sqrt{p} V_T|u_+\rangle = p|\psi_T\rangle + \sqrt{p(1-p)}|\psi_T^\perp\rangle$, giving $\alpha_T = \frac{\gamma}{c} p$, $\beta_{T+1} = \frac{\gamma}{c}\sqrt{p(1-p)}$, and $q_{T+1} = |T\rangle \otimes |\psi_T^\perp\rangle$. At $j = T+1$, $\Pi_{\mathrm{read}}|\psi_T^\perp\rangle = \sqrt{1-p} V_T|u_+\rangle = \sqrt{p(1-p)}|\psi_T\rangle + (1-p)|\psi_T^\perp\rangle$, giving $\alpha_{T+1} = \frac{\gamma}{c}(1-p)$ and launching the orthogonal return wave $q_{T+1+s} = |T-s\rangle \otimes V_{T-s}|\psi_0^\perp\rangle$ (orthogonal to $q_{T-s}$ at every slice $t = T-s$ since $\langle 0^n | \psi_0^\perp \rangle = 0$), which reflects cleanly off $t = 0$ with $r_{2T+1} = 0$. $\blacksquare$

**Theorem 3 (Exact Hankel Moment Circuit-Blindness).**  
For all $m \ge 0$, the Hankel moment $\mu_m := \langle e_0 | A_{\mathrm{hop}}^m | e_0 \rangle = p (\widetilde{A}_+^m)_{0,0} + (1-p)(\widetilde{A}_-^m)_{0,0}$ satisfies:
1. **Complete circuit blindness for $m \le 2T$:** Every walk from $t=0$ to $t=0$ visiting the self-loop at $t=T$ has length $\ge 2T+1$. Hence $(\widetilde{A}_+^m)_{0,0} = (\widetilde{A}_-^m)_{0,0}$ for all $m \le 2T$, so $\mu_0, \dots, \mu_{2T}$ are **identically independent of $U$** (and $\mu_{2r+1} = 0$ for all $2r+1 \le 2T$ since $P_{T+1}$ is bipartite).
2. **Exponentially attenuated first circuit-dependent moment at $m = 2T+1$:** The unique length-$(2T+1)$ walk from $0$ to $0$ using the readout self-loop is $0 \to 1 \to \dots \to T \xrightarrow{\gamma} T \to \dots \to 0$, giving:
   $$\mu_{2T+1} = \frac{\gamma}{c^{2T+1}} \, p \approx \gamma \, 2^{-(2T+1)} p.$$

**Why Polynomial Krylov Dimension Does Not Collapse `PromiseBQP` to `P`:**
- **Lanczos:** Lanczos needs only $2(T+1) = O(T)$ steps, yet the entire $2^n$-path quantum interference probability $p = \|\Pi_{\mathrm{read}} U |0^n\rangle\|^2$ is distilled into the single inner product $\alpha_T = \langle q_T | A_{\mathrm{hop}} | q_T \rangle = \frac{\gamma}{c} p$ (and $\beta_{T+1} = \frac{\gamma}{c}\sqrt{p(1-p)}$). Forming $q_t = |t\rangle \otimes V_t |0^n\rangle$ literally requires simulating the full $2^n$-amplitude quantum state through midpoint slices where amplitudes disperse to $\sim 2^{-n/2}$.
- **Monomial attenuation (a normalization effect):** $\mu_{2T+1} = \gamma c^{-(2T+1)} p$ is exponentially small only because $A_{\mathrm{hop}}$ is normalized to $\|A\|_{\mathrm{op}} = 1$ with $c \approx 2$; $(c A_{\mathrm{hop}})^{2T+1}_{0,0} = \gamma p$. This is not by itself an obstruction to Monte Carlo estimation; the real difficulty for path-sampling estimators is the sign problem of the $2^n$-path sum.
- **Chebyshev truncation:** The odd Chebyshev polynomial $p(A) = \sum_{j=0}^{j_0} c_j T_{2j+1}(A)$ of degree $d = O(\kappa \log(\kappa/\varepsilon)) = O(T \log(T/\varepsilon))$ (Childs–Kothari–Somma) overcomes the $2^{-2T}$ monomial attenuation via the $2^{k-1}$ Chebyshev leading coefficient — **at the exact price** of requiring phase-coherent cancellations across all $2^n$ midpoint basis states of size $\sim 2^{-n/2}$. In the experiments of §2, top-$M$ basis truncation well below $2^n$ breaks this cancellation and gives either signal extinction (small $M$) or $10\times\text{--}140\times$ Chebyshev-Green's-function blowup (intermediate $M$). This is an observation about that heuristic.

---

## 2. Quantitative Experimental Tables ($n = 6 \dots 12$ Qubits)

All Chebyshev contractions use the exact Childs-Kothari-Somma (2017, Lemma 14) odd polynomial $p(x) = \sum_{j=0}^{j_0} c_j T_{2j+1}(x)$ approximating $1/x$ on $[-1, -1/\kappa]\cup[1/\kappa, 1]$ (`cks_odd_chebyshev_coeffs`), verified to match exact dense $(A^{-1} e_0)_0$ within the specified polynomial tolerance $\varepsilon$ when untruncated.

### Table 1A: Generic Gapped Frustrated 2-Local Pauli Hamiltonians ($A = \alpha I + \beta H_{\mathrm{local}}$, Bulk $|0^n\rangle$)

Target $\varepsilon = 2\times 10^{-3}$; exact $\|A\|_{\mathrm{op}} = 1$, exact $\kappa \in \{4, 8, 16\}$ (degrees $d = 59, 131, 283$).

| $n$ ($N=2^n$) | $\kappa$ | $\|A\|_F$ | Exact $(A^{-1}e_0)_0$ | Max Eff. Supp | State $M=16$ | State $M=64$ | State $M=256$ | State $M=1024$ | Pauli $M_p=64$ | Pauli $M_p=256$ | Pauli $M_p=1024$ | Pauli $W\le 2$ | Pauli $W\le 4$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 6 (64) | 4 | 5.33 | +1.9796 | 28.6 | 1.36% | 0.00% | — | — | 6.18% | 6.30% | 0.07% | 2.63% | 0.21% |
| 6 (64) | 16 | 4.76 | +2.8024 | 29.6 | 3.59% | 0.00% | — | — | 87.30% | 4.26% | 11.37% | 7.79% | 0.91% |
| 8 (256) | 4 | 9.64 | +1.5307 | 81.2 | 0.10% | 0.15% | 0.00% | — | 4.16% | 6.09% | 2.74% | 1.37% | 0.23% |
| 8 (256) | 16 | 8.22 | +1.8061 | 94.9 | 6.05% | 0.75% | 0.00% | — | 17.45% | 18.02% | 4.52% | 3.78% | 1.35% |
| 10 (1024) | 4 | 20.88 | +1.2571 | 40.7 | 0.18% | 0.13% | 0.01% | 0.00% | 2.78% | 4.61% | 7.77% | 0.63% | 1.19% |
| 10 (1024) | 16 | 18.32 | +1.3495 | 224.0 | 7.33% | 1.53% | 0.22% | 0.00% | 8.17% | 1.44% | 15.12% | 0.71% | 6.56% |
| 12 (4096) | 4 | 40.03 | +2.1834 | 568.4 | 0.17% | 0.04% | 0.01% | 0.01% | 2.83% | 10.57% | 3.24% | 5.48% | 0.11% |
| 12 (4096) | 8 | 36.25 | +2.7726 | 736.3 | 0.19% | 1.07% | 0.37% | 0.06% | 10.89% | 10.02% | 3.53% | 10.23% | 1.08% |
| 12 (4096) | 16 | 34.41 | +3.2353 | 848.9 | **2.75%** | **0.52%** | **0.37%** | **0.43%** | 25.25% | 13.92% | 8.99% | 14.29% | 1.57% |

### Table 1B: Edge-Aligned Frustrated 2-Local Pauli Hamiltonians ($|0^n\rangle$ Near $\lambda_{\min} = 1/\kappa$)

Testing whether local-Hamiltonian easiness was merely due to bulk concentration of $|0^n\rangle$: here $|0^n\rangle$ sits near the gap edge so $(A^{-1} e_0)_0 \sim \kappa/2$.

| $n$ ($N=2^n$) | $\kappa$ | $\|A\|_F$ | Exact $(A^{-1}e_0)_0$ | Max Eff. Supp | State $M=16$ | State $M=64$ | State $M=256$ | State $M=1024$ | Pauli $M_p=64$ | Pauli $M_p=256$ | Pauli $M_p=1024$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 8 (256) | 16 | 9.04 | +8.3563 | 53.6 | 21.18% | 3.57% | 0.00% | — | 57.53% | 49.31% | 15.22% |
| 10 (1024) | 16 | 17.47 | +8.0191 | 138.2 | 6.70% | 2.35% | 0.40% | 0.00% | 62.68% | 60.26% | 8.45% |
| 12 (4096) | 4 | 40.86 | +3.1408 | 226.4 | 0.87% | 0.27% | 0.03% | 0.01% | 13.17% | 18.20% | 5.92% |
| 12 (4096) | 8 | 37.23 | +5.2644 | 231.2 | 4.64% | 0.61% | 0.12% | 0.04% | 38.52% | 44.08% | 23.84% |
| 12 (4096) | 16 | 35.47 | +8.7133 | 233.5 | 14.14% | 3.81% | **0.57%** | **0.08%** | 59.18% | 54.36% | 22.95% |

**Structural Finding (Local Hamiltonians):** Even at the gap edge ($\kappa = 16$, $(A^{-1}e_0)_0 = 8.71$), 2-local coupling strength $\beta = \Theta(1/n)$ and locality keep the resolvent concentrated near $|0^n\rangle$ (`max_eff_supp = 233.5 / 4096 = 5.7%`), so computational-basis state truncation reaches $< 0.6\%$ error at $M = 256$ ($6.25\%$ of $2^{12}$). Conversely, Pauli-propagation lags by $10\times\text{--}100\times$ at equal budget because tracking operator $T_k(A)$ in $4^n$-dimensional Pauli space cannot exploit $|0^n\rangle$'s stabilizer collapse $Z_i|0^n\rangle = +|0^n\rangle$.

---

### Table 2: Bipartite Signed-Pauli Expander Walk vs. Hypercube Walk `QLSP` Matrices

Indefinite spectrum in $[-1, -1/\kappa] \cup [1/\kappa, 1]$ with $A = \alpha Z_0 + \beta X_0 \otimes M$, $\|A\|_{\mathrm{op}} = 1$, $\|A\|_F = \Theta(2^{n/2})$. Relative errors shown.

| Family | $n$ ($N$) | $\kappa$ | $\|A\|_F$ | Exact $(A^{-1}e_0)_0$ | Max Eff. Supp | State $M=32$ | State $M=128$ | State $M=256$ | State $M=512$ | State $M=1024$ | State $M=2048$ | Pauli $M_p=256$ | Pauli $M_p=1024$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Expander (NC) | 6 (64) | 15.53 | 4.89 | +1.1990 | 19.6 | 36.5% | — | — | — | — | — | 158.8% | 0.0% |
| Expander (NC) | 8 (256) | 15.43 | 9.40 | +1.5232 | 73.0 | 44.9% | 1.9% | 0.0% | — | — | — | 151.0% | 63.9% |
| Expander (NC) | 10 (1024) | 7.98 | 18.06 | +1.6750 | 277.4 | 75.3% | 44.1% | 8.9% | 0.4% | 0.0% | — | 70.1% | 41.0% |
| Expander (NC) | 10 (1024) | 15.87 | 17.83 | +1.8524 | 237.0 | 81.9% | 93.5% | **54.9%** | **16.3%** | 0.0% | — | 126.5% | **129.9%** |
| Expander (NC) | 12 (4096) | 4.00 | 37.81 | +1.3983 | 1128.1 | 9.2% | 11.6% | 9.4% | 2.5% | 2.9% | 0.0% | 29.7% | 9.6% |
| Expander (NC) | 12 (4096) | 8.00 | 36.01 | +1.4917 | 947.9 | 57.4% | 29.2% | 33.6% | 0.2% | 0.9% | 0.5% | 107.2% | 55.6% |
| Expander (NC) | 12 (4096) | 15.98 | 35.54 | +1.5894 | 851.9 | 78.8% | 139.4% | 78.1% | 29.4% | **38.4%** | **5.5%** | 187.9% | **116.1%** |
| Hypercube (Comm.) | 9 (512) | 16.00 | — | +4.8497 | 109.8 | 74.7% | 9.2% | 0.0%* | 0.0%* | — | — | 0.0%* | 0.0%* |
| Hypercube (Comm.) | 11 (2048) | 16.00 | — | +4.6303 | 365.4 | 45.5% | 71.9% | 40.3% | 18.7% | 0.0%* | 0.0%* | 119.7% | 0.0%* |

*\*For the commuting bipartite hypercube walk, parity conservation restricts the reachable computational subspace (and commuting Pauli algebra) to exactly $2^{n-1} = N/2$ terms, explaining the sharp drop to $0.0\%$ at $M = N/2$. For the non-commuting signed-Pauli expander, Pauli space expands to $\Theta(4^{n-1})$ so Pauli top-$M_p = 1024$ fails catastrophically ($116.1\%$) at $n = 12, \kappa = 16$, while state space requires $M \gtrsim 0.5 \cdot 2^n$ (even retaining $91.5\%$ per-step L2 mass at $M=1024$ leaves $38.4\%$ error).*

---

### Table 3: Exact Krylov Collapse, Tridiagonal Agreement & Hankel Moment Circuit-Blindness on HHL Clock Matrices

Verified via full-reorthogonalization Lanczos (`analyze_krylov_structure`, $\gamma = 0.5$) across hopping ($\kappa = \Theta(T)$), Laplacian ($\kappa = \Theta(T^2)$, $\beta_{\mathrm{in}} \in \{0, 1\}$), and linear-overlap Dirac ($\kappa = \Theta(T)$) modes.

| $n$ | $T$ | Total Dim | Circuit & Mode | $p$ (or $\alpha$) | Exact Krylov Dim / Bound | $\kappa$ | $\|T_{\mathrm{Lanczos}} - T_{\mathrm{theory}}\|_\infty$ | $|(A^{-1}e_0)_0\text{ err}|$ | Term. Res. |
|---:|---:|---:|---|---:|---:|---:|---:|---:|---:|
| 4 | 17 | 288 | `echo(I)`, hopping | $p = 1.00000$ | **18** / 36 | 16.77 | $1.1 \times 10^{-16}$ | $2.0 \times 10^{-15}$ | $3.9 \times 10^{-48}$ |
| 4 | 17 | 288 | `chaotic`, hopping | $p = 0.25000$ | **36** / 36 | 16.77 | $1.1 \times 10^{-16}$ | $7.8 \times 10^{-16}$ | $1.3 \times 10^{-47}$ |
| 6 | 47 | 3,072 | `CCZ-echo(I)`, hopping | $p = 1.00000$ | **48** / 96 | 43.99 | $1.1 \times 10^{-16}$ | $< 10^{-14}$ | $< 10^{-45}$ |
| 6 | 47 | 3,072 | `CCZ-echo(H0)`, hopping | $p = 0.12500$ | **96** / 96 | 43.99 | $5.9 \times 10^{-16}$ | $< 10^{-14}$ | $< 10^{-15}$ |
| 6 | 47 | 3,072 | `CCZ-echo(H0)`, Laplacian ($\beta_{\mathrm{in}}=0$) | $p = 0.12500$ | **96** / 96 | 9,207.2 | $< 10^{-15}$ | $1.2 \times 10^{-10}$ | $< 10^{-15}$ |
| 6 | 47 | 3,072 | `CCZ-echo(H0)`, Laplacian ($\beta_{\mathrm{in}}=1$) | $p = 0.12500$ | **96** / 96 | ~9,208 | (coupled Jordan) | $2.5 \times 10^{-11}$ | $< 10^{-15}$ |
| 6 | 47 | 6,144 | `CCZ-echo(H0)`, Dirac-linear | $\alpha = +0.35355$ | **192** / 192 | 62.8 | — | $1.1 \times 10^{-15}$ | $< 10^{-14}$ |
| 8 | 33 | 8,704 | `chaotic`, hopping (`qubit0`) | $p = 0.28125$ | **68** / 68 | 31.31 | $2.2 \times 10^{-16}$ | $1.7 \times 10^{-16}$ | $< 10^{-15}$ |
| 8 | 51 | 13,312 | `CCZ-echo(H0)`, hopping | $p = 0.03125$ | **104** / 104 | 47.61 | $3.3 \times 10^{-16}$ | $< 10^{-14}$ | $< 10^{-15}$ |
| 8 | 51 | 26,624 | `CCZ-echo(H0)`, Dirac-linear | $\alpha = +0.17678$ | **208** / 208 | 67.8 | — | $1.1 \times 10^{-16}$ | $< 10^{-14}$ |
| 10 | 41 | 43,008 | `echo(I)`, hopping | $p = 1.00000$ | **42** / 84 | 38.56 | $3.3 \times 10^{-16}$ | $4.6 \times 10^{-15}$ | $7.7 \times 10^{-48}$ |
| 10 | 41 | 43,008 | `chaotic`, hopping (`all_zero`) | $p = 0.00391$ | **84** / 84 | 38.56 | $1.2 \times 10^{-15}$ | $7.4 \times 10^{-18}$ | $5.0 \times 10^{-16}$ |
| 10 | 55 | 57,344 | `CCZ-echo(H0)`, Laplacian ($\beta_{\mathrm{in}}=1$) | $p = 0.03125$ | **112** / 112 | ~12,535 | (coupled Jordan) | $2.1 \times 10^{-10}$ | $< 10^{-15}$ |
| 10 | 55 | 114,688 | `CCZ-echo(H0)`, Dirac-linear | $\alpha = +0.17678$ | **224** / 224 | 72.9 | — | $7.8 \times 10^{-16}$ | $< 10^{-14}$ |
| 12 | 45 | **188,416** | `echo(I)` / `echo(H0)`, hopping | $1.0$ / $0.5$ | **46** / **92** | 42.18 | $1.3 \times 10^{-15}$ | $< 10^{-14}$ | $< 10^{-15}$ |

**Exact Hankel Moment Circuit-Blindness Verification (`echo(I)` vs `chaotic`):**

| $n$ | $T$ | $\max_{m \le 2T} |\mu_m^{\mathrm{echo}} - \mu_m^{\mathrm{chaotic}}|$ | First Split $m = 2T+1$ | Actual $\Delta\mu_{2T+1}$ | Exact Theory $\frac{\gamma}{c^{2T+1}} \Delta p$ |
|---:|---:|---:|---:|---:|---:|
| 4 | 17 | $0.00 \times 10^{0}$ | 35 | $1.685538 \times 10^{-11}$ | $1.685538 \times 10^{-11}$ |
| 6 | 25 | $0.00 \times 10^{0}$ | 51 | $2.297914 \times 10^{-16}$ | $2.297914 \times 10^{-16}$ |
| 8 | 33 | $0.00 \times 10^{0}$ | 67 | $4.306300 \times 10^{-21}$ | $4.306300 \times 10^{-21}$ |
| 10 | 41 | $0.00 \times 10^{0}$ | 83 | $6.364454 \times 10^{-26}$ | $6.364454 \times 10^{-26}$ |

In addition, at $n = 3, T = 5$, `test_dyadic_exact_hhl_hopping_and_moments` verifies **exact zero-rounding `Dyadic` equality** over $\mathbb{Z}[1/\sqrt{2}]$: all odd moments of $c A_{\mathrm{hop}}$ vanish identically for $m \le 10$, and $(c A_{\mathrm{hop}})^{11}_{0,0} = \gamma \cdot p = \mathrm{Dyadic}(1, 0, 4) = 1/16$ identically.

---

### Table 4: $2^{-n/2}$ Midpoint Dispersion on HHL Loschmidt Echo (`YES`, $p = 1$)

These are $V^\dagger V$ echoes with $p = 1$ known in advance; they measure how top-$M$ truncation behaves, not how hard the instances are. Every instance below has **1-sparse** endpoints ($|0\rangle|0^n\rangle$ and $|T\rangle U|0^n\rangle = |T\rangle|0^n\rangle$), exact Krylov dimension $T+1$, and exact $(A_{\mathrm{hop}}^{-1} e_0)_0 \approx -0.998$. Even when given a generous **per-clock-slice** top-$M_s$ budget (retaining $f \cdot 2^n$ states on *every* clock slice, eliminating clock starvation completely!), computational-basis top-$M$ Chebyshev contraction fails until $f \to 100\%$:

#### 4A. Non-Clifford CCZ-Hypergraph Echo ($U = V^\dagger V = I$, $\varepsilon = 10^{-2}$, `peak_eff = 2^n`, `min_slice_max_amp = 2^{-n/2}`)

| $n$ ($2^n$) | $T$ | $\kappa$ | Cheb Deg $d$ | Exact $(A^{-1}e_0)_0$ | $f=6.2\%$ | $f=12.5\%$ | $f=25.0\%$ | $f=50.0\%$ | $f=75.0\%$ | $f=100\%$ | Global $M_g=1024$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 6 (64) | 47 | 43.99 | 727 | $-0.9980$ | 99.7% ($-0.003$) | 118.6% ($+0.186$) | 158.6% ($-2.581$) | **3823.1%** ($+37.16$) | **88.7%** ($-1.883$) | 0.0% | 31.2% |
| 8 (256) | 51 | 47.61 | 795 | $-0.9983$ | 99.7% ($-0.003$) | 161.7% ($+0.616$) | **1486.6%** ($+13.84$) | **13894.0%** ($-139.7$) | **12.0%** ($-0.879$) | 0.0% | 17.9% |
| 10 (1024) | 55 | 51.23 | 863 | $-0.9985$ | 120.3% ($+0.203$) | **883.5%** ($+7.824$) | **7141.7%** ($+70.31$) | **2260.8%** ($-23.57$) | **25.4%** ($-0.745$) | 0.0% | **100.0%** ($+0.000$) |

#### 4B. Scaling to $n = 12$ ($2^{12} = 4096$, Total Dim $= 188{,}416$, $T = 45$, $\kappa = 42.18$, $d = 695$)

| $n$ ($2^n$) | Exact $(A^{-1}e_0)_0$ | $M_s=128$ ($3.1\%$) | $M_s=256$ ($6.2\%$) | $M_s=512$ ($12.5\%$) | $M_s=1024$ ($25\%$) | $M_s=2048$ ($50\%$) | $M_s=4096$ ($100\%$) |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 12 (4096) | $-0.9979$ | 100.0% ($+0.0003$) | 101.5% ($+0.015$) | 117.6% ($+0.176$) | **293.6%** ($+1.932$) | **59.6%** ($-0.404$) | **0.0%** ($-0.9977$) |

**Mechanism of the Two-Phase Failure:**
1. **Extinction Phase ($f \lesssim 6\%$):** At midpoint slices where $|V_t 0^n\rangle$ has amplitudes $\sim 2^{-n/2}$, truncation clips the wavepacket before it reaches clock $t = T$. The readout reflection $|T\rangle\langle T| \otimes \Pi_{\mathrm{read}}$ is never excited, so the estimator outputs $\approx 0.000$ ($100\%$ error — completely indistinguishable from a `NO` instance with $p = 0$!).
2. **Chebyshev-Green's-Function Instability Phase ($12.5\% \lesssim f \lesssim 75\%$):** Partial amplitude survives the midpoint, but the per-step truncation residual $\delta_k$ destroys the exact cancellation between $2 A_{\mathrm{hop}} w_k$ and $-w_{k-1}$. Under the 3-term recurrence, each dropped residual $\delta_j$ propagates through the Chebyshev second-kind kernel $U_{k-j}(A_{\mathrm{hop}})$ (whose norm grows linearly as $k - j + 1 \le d \approx 800$) and gets summed against alternating CKS coefficients $c_j \sim \pm 4$, amplifying truncation error by $10\times\text{--}140\times$!

---

## 3. Structural Conclusions

1. **Low Krylov Dimension $\neq$ Classical Tractability:**  
   Unlike low-Frobenius matrices (where Tang's sample-and-query dequantization succeeds via low effective rank), the `PromiseBQP`-complete HHL clock matrix $A_{\mathrm{FK}}$ ALREADY has **polynomial Krylov dimension $\le 2(T+1)$** — yet stays `PromiseBQP`-complete because its Krylov vectors $q_t = |t\rangle \otimes V_t |0^n\rangle$ are maximally delocalized quantum states whose single scalar overlap $p = \langle q_T | (|T\rangle\langle T| \otimes \Pi_{\mathrm{read}}) | q_T \rangle$ encodes the entire quantum computation.
2. **Sharp Separation Within Full-Rank ($\|A\|_F = \Theta(2^{n/2})$) `QLSP`:**  
   Full Frobenius norm alone does not make white-box `QLSP` classically hard: gapped 2-local Pauli Hamiltonians with $\kappa = O(1)$ remain classically tractable via computational-basis top-$M$ Chebyshev contraction (even near the spectral edge $\lambda_{\min} = 1/\kappa$) due to local Green's-function decay. Top-$M$ Chebyshev truncation needs budgets that grow with $2^n$ over the tested range once the walk delocalizes coherently across $2^n$ states at amplitudes $\sim 2^{-n/2}$ (non-commuting bipartite expanders and HHL clock-echo circuits), where the Chebyshev recurrence's $O(\kappa \log(\kappa/\varepsilon))$ degree amplifies pruning error into either signal extinction or $10\times\text{--}140\times$ oscillatory blowup. This is evidence about one heuristic, not a classical lower bound.
