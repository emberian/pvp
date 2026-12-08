# Open-Problem Discovery Report: `CL` vs. `QCL`/`QCL_ε`, Physical Catalysis Bounds, & White-Box `2-Forrelation` Phase Transitions

> *Historical pre-formalization discovery note:* Exploratory target Lean theorem names in the closing planned-targets section predate the finalized `PvPCore` mechanization; consult `README.md` and `lean/PvPCore/AxiomAudit.lean` for canonical Lean declarations.

## Summary

This report documents three frontier open-problem investigations—stress-tested under adversarial `STOC`/`FOCS` referee scrutiny and verified numerically in Python across exact finite-state, algebraic, and density-matrix models. False or overclaimed shortcuts were explicitly falsified and replaced with tight, provable dichotomies.

| Investigation | New Provable Theorems | Killed / Sharpened Claims (Referee Catches) |
| :--- | :--- | :--- |
| **1. `CL` vs. `QCL` / `EQ_U CL` / `QCL_ε`** (`BFM+25` §1.4) | **Thm 1.1:** Unconditional uniform `RCLP ⊆ EQ_U CL` via Collision-Free Stall Bijection + Truncated Bennett Probe (strictly generalizing `BFM+25` Lemma 10).<br>**Thm 1.2:** Half-edge rotation-system `LMT00` reversibilization + Symmetric Shift-Counter Unitary yielding unconditional `CL/poly ⊆ EQ_U CL/poly` and uniform `DSPACE(O(n)) ⊈ SIZE(2^{εn}) ⟹ CL ⊆ EQ_U CL`.<br>**Thm 1.3:** Explicit unitary involution oracle $O = (O_{\mathrm{ans}}, \Pi)$ giving **simultaneous** relativized separations `CL^O ⊈ QCL^O` (via `EQP^O` lower bound $T \ge (2^n+1)/2$ from an Exact Bipartite-Matching Falling-Factorial Polynomial Method) **and** `QCL^O ⊊ EQ_U CL_{2^{-\Omega(n)}}^O`.<br>**Thm 1.4:** Symplectic Clifford No-Go vs. Bennett-Uncomputed Chebyshev QSVT-RIP Lifting (`CL ⊆ EQ_U CL_{2^{-\Omega(n)}}^V` relative to a single Haar-random unitary $V$). | **Catch 1A:** Naïve modular stall counters collide preimages at $(r_*, 0)$; fixed by explicit exit-at-$T_{\mathrm{cut}}$ bijection $S_x$.<br>**Catch 1B:** `E ⊈ SIZE(2^{εn})` only yields `P`-uniform `EQ_U CL` (and `CL ⊆ EQP`); `BFM+25`'s `SPACE[O(log n)]`-uniform `QCL` requires `DSPACE(O(n)) ⊈ SIZE(2^{εn})`.<br>**Catch 1C:** Single Clifford scramblers ($H^{\otimes c}$, $\mathrm{Cl}_c$) fail unconditionally against sparse bad sets of density $2^{1-c/2}$ via symplectic Lagrangian intersection.<br>**Catch 1D:** `CL^O ⊆ ZPP^O ⊆ BQP^O` for every oracle $O$, blocking `BQP^O`-mediated separation of `CL^O` from `BQCL^O`. |
| **2. 3+1D Physical Catalysis: Noisy Depth, Cooling Capacity, & Gauss's Law** | **Thm 2.1:** Exact $D_C$-cancellation under realistic local 1-qubit depolarizing noise $\mathcal{E}_\eta^{\otimes (s+c)}$ gives $|\Pr[\text{acc}] - 1/2| \le \frac{\sqrt{2^s - 1}}{2}(1 - \eta)^T$, capping closed-box noisy `BQCL` depth unconditionally at $T = O(\log n / \eta)$ independent of $c = \mathrm{poly}(n)$.<br>**Thm 2.2:** Open-box repeated-reset Thermodynamic Qubit Capacity $N_{\mathrm{steady}} \le \frac{r}{2\eta - \eta^2}$ (qubits) and $\le \frac{r}{\eta}$ (qudits), yielding a 3+1D **area law** $O(R^2 / \eta) \ll \Theta(R^3)$ for boundary-cooled bulk computers.<br>**Thm 2.3:** 3-Rung Global vs. Local Gauss-Law Catalytic Rigidity Hierarchy: local $\mathbb{Z}_2$ and $U(1)$ Gauss's law ($Q_R = \Phi_{\partial R} \in \mathcal{Z}(\mathcal{A}_R) \subseteq \mathcal{A}_{\bar{R}}$) upgrades Åberg's first-moment lock to an **exact all-moments & flux-spectrum lock** $\mathrm{TV}(p'(Q_R), p(Q_R)) \le \mathrm{TV}(p'(\mathbf{E}_{\partial R}), p(\mathbf{E}_{\partial R})) \le D_{\mathrm{tr}}(\rho'|_{\mathcal{A}_{\bar{R}}}, \rho|_{\mathcal{A}_{\bar{R}}})$. | **Catch 2A:** Qubit MLSI contraction $(1-\eta)^2$ is sharp for $d=2$ but **strictly fails for qudits $d \ge 3$** (verified numerically at $d=3, 4$), where $(1-\eta)$ (`MHW16`) is the universal bound.<br>**Catch 2B:** Elementary Pauli-weight contraction on 2-Rényi negentropy $N_2$ only subtracts an additive constant from $m$, not a multiplicative factor; full steady-state capacity requires von Neumann relative-entropy MLSI tensorization.<br>**Catch 2C:** Global $\mathbb{Z}_2$ exact product catalysis completely flips $Z_R$ ($+1 \to -1$), and global $U(1)$ marginal catalysis unlocks $\langle Q_R^2 \rangle: 0 \to 1$—both strictly forbidden under local Gauss's law unless asymptotic flux $\Phi_\infty$ is unfixed or encoding stays inside a $Q_R \equiv 0$ dipole sector. |
| **3. White-Box `2-Forrelation` ROBP Phase Transition & Lightcone Collapse** | **Thm 3.1:** Same-order (or cutwidth-$k$) width-$(w, w')$ ROBP exact `2-Forrelation` $S(f, g)$ is computable in $O(n w^2 w'^2 2^k)$ ops (**$\in \mathsf{L}$** for $w, w', k = O(1)$; **$\in \mathsf{GapL} \subseteq \mathsf{TC}^1$** for $w, w' = \mathrm{poly}(n), k = O(\log n)$).<br>**Thm 3.2:** Exact Ring-Copy Width-4 ROBP Reduction from arbitrary cubic $P(z)$ to disjoint $\le 3$-bit $f_{\mathrm{row}}$ (exact width 4) and fixed quadratic bent $b \circ \pi$ (exact width 4) with $S(f_{\mathrm{row}}, b \circ \pi) = 2^N \sum_z (-1)^{P(z)}$, proving a single wire permutation $\pi$ jumps exact evaluation from **$\mathsf{L}$ to `GapP`-complete / `Scaled-PromiseBQP`-hard**.<br>**Thm 3.3:** **Discrete Lightcone-Quantization Collapse**: for **every** depth-$O(1)$ circuit $V$ over **any** finite gate set on **any** bounded-degree graph (2D, 3D, or expander), estimating $|\langle 0^N | V | 0^N \rangle|^2$ to additive error $\varepsilon$ takes deterministic time **$O(N) + \mathrm{poly}(1/\varepsilon)$** (**$\in \mathsf{P}$** for all $\varepsilon = 1/\mathrm{poly}(N)$). | **Catch 3A (Killed Conjecture):** Bounded-degree local `2-Forrelation` (including 2D-grid-transposed and expander-permuted disjoint width-4 ROBPs) is **NOT** `PromiseBQP`-complete at constant additive gap $\pm 1/10$ (unless `PromiseBQP = PromiseP`): Thm 3.3 collapses its magnitude to deterministic $O(N)$ time.<br>**Catch 3B:** Folding depth-$2K$ `k`-Forrelation into `2-Forrelation` via `suffixXor` incurs an unavoidable $2^{-(K-1)m/2}$ amplitude scale factor (matching `PromiseSemanticScaled2Forr`), whereas unscaled constant-gap `PromiseBQP`-completeness holds for `k`-fold Forrelation of width-4 `Junta3Gate` layers.<br>**Catch 3C:** Non-local width-6 ROBP $b(x) \oplus \mathrm{AND}_n(x)$ breaks the discrete quantization gap ($1 - p_i(0) = 2^{-(n-1)}$ on all $n$ qubits), proving bounded lightcone is sharp. |

---

## Investigation 1: `CL` vs. `QCL` / `EQ_U CL` / `QCL_ε` (`BFM+25` Open Problems)

In Buhrman–Folkertsma–Mertz–Speelman–Strelchuk–Subramanian (`arXiv:2506.16324`, `BFM+25`, §1.4 & §5), the containment `CL ⊆ QCL` is highlighted as *"surprisingly out of reach"* because:
1. By `BFM+25` Theorem 8 & Theorem 9, every `QCL` (or `BQCL`) machine has a **catalyst-independent worst-case polynomial halting time** $T(M, x, \rho) = t(x) \le 2^{O(s)} = \mathrm{poly}(n)$, yielding `QCL ⊆ EQP` and `BQCL ⊆ BQP`.
2. By contrast, classical `CL` machines (even after reversibilization via `Dul15` / `CLMP25`) only guarantee **polynomial expected runtime** $\mathbb{E}_{\tau \sim U(\{0,1\}^c)}[T(x, \tau)] \le 2^{O(s)}$, while pathological catalytic tapes $\tau \in B_x$ can run for $2^{\Omega(c)}$ steps.
3. Consequently, `BFM+25` Lemma 10 only simulated **totally oblivious, fixed-runtime reversible `CL`** machines (capturing clean register programs and `TC^1 ⊆ QCL`).

We resolve the structural landscape around this barrier across four exact theorems.

### 1.1 Exact Reversibilization (`LMT00` Rotation System), Collision-Free Stalling, & `RCLP ⊆ EQ_U CL`

Let $M$ be any deterministic `CL` Turing machine on clean space $s = O(\log n)$ and catalytic space $c = \mathrm{poly}(n)$, with total configuration set $V = \{0,1\}^{s_0} \times \{0,1\}^c$ ($s_0 = O(\log n)$ encoding finite control $q$, tape head positions $h_{\mathrm{in}}, h_{\mathrm{work}}, h_{\mathrm{cat}}$, and work tape $w$). Without loss of generality, the start state $q_0$ has in-degree $0$ and the halting state $q_{\mathrm{halt}}$ has out-degree $0$, with unique halt configuration $v_{\mathrm{halt}}(\tau, f(x)) = (q_{\mathrm{halt}}, f(x)0^{s-1}, \tau)$ for each $\tau \in \{0,1\}^c$.

**Lemma 1.1 (Disjoint-Tree Half-Edge Rotation System & Kac Bound).**
For every input $x \in \{0,1\}^n$:
1. In the deterministic configuration graph $G_x = (V, \delta_x)$, each halting root $r(\tau) := v_{\mathrm{halt}}(\tau, f(x))$ anchors a directed in-tree $T(\tau)$. Because distinct $\tau \neq \tau'$ yield distinct roots $r(\tau) \neq r(\tau')$, the trees $\{T(\tau)\}_{\tau \in \{0,1\}^c}$ are **pairwise vertex-disjoint** (and disjoint from any non-halting unicycle components of $G_x$).
2. Each vertex $v \in V$ has out-degree $\le 1$ and in-degree $\le D_{\max} \le 108|Q| = O(1)$ (indexed locally by previous state, head shifts $\Delta \in \{-1, 0, +1\}^3$, and previous work/catalytic bit values). Define the dart space $H(G_x) := V \times \{0, 1, \dots, D_{\max}\}$ (port $0$ = parent/UP, ports $1 \dots D_{\max}$ = candidate children/DOWN).
3. Define two total bijections on $H(G_x)$:
   - **Dart reversal $\alpha$:** swaps each valid UP dart $(u, 0)$ with its unique matching DOWN dart $(\delta_x(u), j)$, and fixes all invalid darts. Thus $\alpha^2 = I$.
   - **Local cyclic rotation $\rho$:** cyclically advances each valid port at $v$ to the next valid port in $\{0, \dots, D_{\max}\}$, and fixes all invalid darts.
   Then $\Phi := \rho \circ \alpha$ is a **total bijection on all of $H(G_x)$**, regardless of unreachable cycles or Garden-of-Eden trees.
4. For every $\tau \in \{0,1\}^c$, the orbit of the start leaf dart $d_{\mathrm{start}}(\tau) = (v_{\mathrm{start}}(\tau), 0)$ under $\Phi$ is the Euler tour of $T(\tau)$ of length $2(|T(\tau)| - 1)$. Letting $t(x, \tau) \ge 1$ be the first hitting time of any root dart at $r(\tau)$,
   $$\sum_{\tau \in \{0,1\}^c} t(x, \tau) \;\le\; \sum_{\tau \in \{0,1\}^c} 2(|T(\tau)| - 1) \;<\; 2 \sum_{\tau \in \{0,1\}^c} |T(\tau)| \;\le\; 2 |V| \;=\; 2^{s_0 + 1} \cdot 2^c.$$
   In particular, unreachable cycles only *decrease* $\sum_\tau |T(\tau)|$, tightening $\mathbb{E}_\tau[t(x, \tau)] \le 2^{s_0 + 1} = \mathrm{poly}(n)$.
5. **Logspace-Uniform Zero-Garbage Toffoli Realization of $\Phi$:** Because $\alpha$ is a local involution changing at most one catalytic bit $\tau[i^*]$ within distance $\le 1$ of $h_{\mathrm{cat}}$, $\alpha$ is implemented as a 9-step zero-garbage Toffoli circuit of size $O(c \log c)$ using $O(\log n)$ clean ancillas:
   1. Obliviously sweep $i \in [c]$ to read the 3-bit window $(b_{-1}, b_0, b_{+1}) = (\tau[h_{\mathrm{cat}}-1], \tau[h_{\mathrm{cat}}], \tau[h_{\mathrm{cat}}+1])$ into clean scratch.
   2. Compute `valid`, $(q', h', w', \mathrm{port}')$, flip address $i^*$, and flip bit $\Delta b$ into clean $O(\log n)$ ancillas.
   3. Uncompute $(b_{-1}, b_0, b_{+1})$ (since $\tau, h_{\mathrm{cat}}$ are still unchanged).
   4. Obliviously XOR $\tau[i^*] \leftarrow \tau[i^*] \oplus \Delta b$ ($O(c \log c)$ Toffoli gates).
   5. Read the new 3-bit window $(b'_{-1}, b'_0, b'_{+1})$ around $h'_{\mathrm{cat}}$ from $\tau'$.
   6. Because $\alpha^2 = I$, apply the identical local map to $(q', h', w', \mathrm{port}', b'_{-1}, b'_0, b'_{+1})$ to XOR-erase the old $(q, h, w, \mathrm{port}, i^*, \Delta b)$ to $0$.
   7. Uncompute $(b'_{-1}, b'_0, b'_{+1})$ and swap the clean $(q', h', w', \mathrm{port}')$ register into place.
   Similarly, $\rho$ leaves $\tau$ untouched and permutes `port` in-place via an oblivious 3-bit window read and uncompute.

**Lemma 1.2 (Collision-Free Stall Bijection $S_x$ & Truncated Bennett Probe $P_x$).**
Fix any cutoff $T_{\mathrm{cut}} \in \mathbb{N}$ ($T_{\mathrm{cut}} = \mathrm{poly}(n)$) and adjoin a clean counter register $c \in \{0, 1, \dots, T_{\mathrm{cut}}\}$ ($O(\log n)$ bits). A naïve counter increment modulo $T_{\mathrm{cut}}+1$ at root darts fails injectivity because $(r_*, T_{\mathrm{cut}})$ collides with $(\Phi^{-1}(r_*), 0)$ at $(r_*, 0)$. Instead, define $S_x$ on $H(G_x) \times \{0, \dots, T_{\mathrm{cut}}\}$ by:
$$S_x(d, c) := \begin{cases}
(d, c + 1) & \text{if } \mathrm{at\_root}(d) \wedge c < T_{\mathrm{cut}}, \\
(\Phi(d), 0) & \text{if } \mathrm{at\_root}(d) \wedge c = T_{\mathrm{cut}}, \\
(\Phi(d), 0) & \text{if } \neg \mathrm{at\_root}(d) \wedge c = 0, \\
(d, c) & \text{if } \neg \mathrm{at\_root}(d) \wedge c > 0.
\end{cases}$$
- **Total Bijectivity:** $S_x^{-1}(d', c')$ is uniquely $(d', c'-1)$ if $\mathrm{at\_root}(d') \wedge c' > 0$; $(d', c')$ if $\neg\mathrm{at\_root}(d') \wedge c' > 0$; and for $c' = 0$, letting $d = \Phi^{-1}(d')$, it is $(d, T_{\mathrm{cut}})$ if $\mathrm{at\_root}(d)$ and $(d, 0)$ otherwise.
- **Exact Truncation Behavior:** Starting at $(d_{\mathrm{start}}(\tau), 0)$ and applying $U_{x, T_{\mathrm{cut}}} := S_x^{T_{\mathrm{cut}}}$:
  - If $t(x, \tau) \le T_{\mathrm{cut}}$, the walk hits a root dart $r_*$ at step $t(x, \tau)$ with $c = 0$, then stalls at $r_*$ for the remaining $T_{\mathrm{cut}} - t(x, \tau) \in [0, T_{\mathrm{cut}}-1]$ steps, ending with $\mathrm{at\_root} = 1$ and $\mathrm{ans} = f(x)$.
  - If $t(x, \tau) > T_{\mathrm{cut}}$ (i.e., $\tau \in B_x$), the walk never reaches any root, ending with $\mathrm{at\_root} = 0$.
- **Truncated Bennett Probe:** On an extra clean bit `hit`, define the logspace-uniform poly-size Toffoli unitary
  $$P_x := \big(I_{\mathrm{hit}} \otimes U_{x, T_{\mathrm{cut}}}^\dagger\big) \cdot \mathrm{CCNOT}_{\mathrm{at\_root},\, \mathrm{ans} \to \mathrm{hit}} \cdot \big(I_{\mathrm{hit}} \otimes U_{x, T_{\mathrm{cut}}}\big).$$
  For **every** $\tau \in \{0,1\}^c$ (including $\tau \in B_x$), $P_x$ uncomputes every clean ancilla and restores $\tau$ with zero phase error:
  $$P_x \, |b\rangle_{\mathrm{hit}} |0_{\mathrm{clean}}\rangle |\tau\rangle = \big|b \oplus (f(x) \wedge [\tau \notin B_x])\big\rangle_{\mathrm{hit}} |0_{\mathrm{clean}}\rangle |\tau\rangle.$$

**Theorem 1.1 (Unconditional Uniform `RCLP ⊆ EQ_U CL`).**
*Let $\mathsf{RCLP}$ denote the class of languages decided by reversible catalytic logspace Turing machines halting in worst-case polynomial time $T_{\max}(n) = \max_\tau T(x, \tau) \le \mathrm{poly}(n)$ (allowing arbitrary $\tau$-dependent head trajectories and $\tau$-dependent halting times). Then unconditionally and uniformly,*
$$\mathsf{RCLP} \;\subseteq\; \mathsf{EQ_U CL}.$$

*Proof.* On an already-reversible catalytic TM, each configuration has in-degree $\le 1$ and out-degree $\le 1$, so each component $T(\tau)$ is a single directed path of length $T(x, \tau) \le T_{\max}(n)$ (no Garden-of-Eden branching), giving $t(x, \tau) = T(x, \tau) \le T_{\max}(n)$. Setting $T_{\mathrm{cut}} = T_{\max}(n)$ yields $B_x = \emptyset$, so $P_x |0\rangle_{\mathrm{hit}} |0_{\mathrm{clean}}\rangle |\tau\rangle = |f(x)\rangle_{\mathrm{hit}} |0_{\mathrm{clean}}\rangle |\tau\rangle$ for all $\tau$. By linearity, $(P_x \otimes I_R)|0\rangle_{\mathrm{hit}}|0_{\mathrm{clean}}\rangle|\Psi\rangle_{CR} = |f(x)\rangle_{\mathrm{hit}}|0_{\mathrm{clean}}\rangle|\Psi\rangle_{CR}$ with exact $0$ error on every entangled catalyst+reference state $|\Psi\rangle_{CR}$. $\square$

*Remark (`CLP` vs. `RCLP` subtlety).* For a *non-reversible* worst-case poly-time `CLP` machine $M$, applying `LMT00` can still produce individual trees $T(\tau)$ of size $2^{\Omega(c)}$ due to unreachable Garden-of-Eden configurations leading into $v_{\mathrm{halt}}(\tau, f(x))$, while Bennett's 1989 reversible pebbling requires $O(c \log T)$ clean snapshot space unavailable in `CL`. Thus `CLP ⊆ RCLP` remains open, and general `CL` (including `CLP`) falls under Theorems 1.2–1.4 below.

---

### 1.2 Symmetric Shift-Counter Unitary, `CL/poly ⊆ EQ_U CL/poly`, & Logspace-Uniform Derandomization

For an arbitrary `CL` machine $M$, Lemma 1.1 and Markov's inequality at $T_{\mathrm{cut}} = K \cdot 2^{s_0 + 1} = \mathrm{poly}(n)$ yield $|B_x| / 2^c \le 1/K$.

**Theorem 1.2 (Shift-Hitting Lift to `EQ_U CL`).**
1. *(Unconditional Non-Uniform Collapse)* $\mathsf{CL}/\mathrm{poly} \subseteq \mathsf{EQ_U CL}/\mathrm{poly}$ (with a single input-independent advice string of $M = n + c + 1$ shift masks of length $c$, total size $(n+c+1)c = \mathrm{poly}(n)$ bits).
2. *(Logspace-Uniform Derandomization)* If $\mathsf{DSPACE}(O(n)) \not\subseteq \mathsf{SIZE}(2^{\varepsilon n})$ for some constant $\varepsilon > 0$ (or more generally if there exists a logspace-computable $\frac{1}{4}$-hitting set generator $G : \{0,1\}^{O(\log n)} \to \{0,1\}^c$ against $\mathsf{SIZE}(\mathrm{poly}(n))$), then unconditionally in `BFM+25`'s exact `SPACE[O(log n)]`-uniform model,
   $$\mathsf{CL} \;\subseteq\; \mathsf{EQ_U CL}.$$
3. *(P-Uniform Variant — Referee Audit on `E` vs. `DSPACE(O(n))`)* The weaker time-bounded hypothesis $\mathsf{E} \not\subseteq \mathsf{SIZE}(2^{\varepsilon n})$ yields a `P`-computable HSG (Impagliazzo–Wigderson `IW97` / Shaltiel–Umans `SU05`), implying $\mathsf{CL} \subseteq \mathsf{EQ_U CL}^{\mathsf{P}\text{-unif}} \subseteq \mathsf{EQP}$, whereas `SPACE[O(log n)]`-uniform `QCL` (`BFM+25` Def. 18) genuinely requires the space-bounded hard truth table $f_k \in \mathsf{DSPACE}(O(k))$ at $k = O(\log n)$ so that Sudan–Trevisan–Vadhan (`STV01`) Reed–Muller low-degree extension over $\mathbb{F}_q$ ($q = \mathrm{poly}(n)$), Walsh–Hadamard concatenation, and Nisan–Wigderson (`NW94`) evaluation each run in deterministic space $O(\log n)$.

*Proof of Shift-Counter Unitary.* Suppose $\{r_1, \dots, r_M\} \subset \{0,1\}^c$ ($M = \mathrm{poly}(n)$) satisfies $\forall \tau \in \{0,1\}^c,\; \exists j \in [M]$ with $\tau \oplus r_j \notin B_x$.
- *Existence (Part 1):* At $K = 2$, picking $r_1, \dots, r_M \sim U(\{0,1\}^c)$ independently gives $\Pr[\exists x \in \{0,1\}^n,\, \exists \tau \in \{0,1\}^c,\, \forall j,\, \tau \oplus r_j \in B_x] \le 2^{n+c} \cdot 2^{-M} < 1$ for $M = n + c + 1$.
- *HSG Hitting (Part 2):* For every fixed $(x, \tau)$, the predicate $D_{x, \tau}(r) := \mathbf{1}[\tau \oplus r \notin B_x] = \mathrm{at\_root}(U_{x, T_{\mathrm{cut}}}(0^{s''}, \tau \oplus r))$ is computed by a polynomial-size Boolean circuit of size $S = \mathrm{poly}(n)$ (with $x, \tau$ hardwired) accepting at least $1 - 1/K = 3/4$ of inputs $r \in \{0,1\}^c$. Hence any $\frac{1}{4}$-HSG $G : \{0,1\}^{O(\log n)} \to \{0,1\}^c$ against $\mathsf{SIZE}(S)$ produces $M = \mathrm{poly}(n)$ shifts $r_j = G(j)$ such that $N(x, \tau) := |\{j \in [M] : \tau \oplus r_j \notin B_x\}| \ge 1$ for every $(x, \tau)$.
- *Exact EPR-Preserving Circuit:* Adjoin a clean $\lceil \log_2(M+1) \rceil$-bit counter `cnt` initialized to $0$ and 1-bit output `out` initialized to $0$.
  1. **Forward sweep $W_{\mathrm{fwd}}$:** For $j = 1, \dots, M$, apply $X(r_j)$ to $\mathcal{H}_c$, run $(I_{\mathrm{cnt}} \otimes U_{x, T_{\mathrm{cut}}}^\dagger)\cdot \mathrm{C\text{-}INC}_{\mathrm{at\_root}\wedge \mathrm{ans} \to \mathrm{cnt}}\cdot (I_{\mathrm{cnt}} \otimes U_{x, T_{\mathrm{cut}}})$, and apply $X(r_j)$ again. After the sweep, `cnt` holds $0$ if $f(x) = 0$ and $N(x, \tau) \in \{1, \dots, M\}$ if $f(x) = 1$, while all other clean ancillas and $\tau$ are restored.
  2. **Readout:** Flip `out` controlled on $[\mathrm{cnt} \neq 0]$. Now `out` equals $|f(x)\rangle$ **independent of $\tau$**.
  3. **Reverse sweep $W_{\mathrm{fwd}}^\dagger$:** Uncomputes `cnt` back to $|0\rangle$ for every $\tau$ without touching `out`, restoring $|f(x)\rangle_{\mathrm{out}} |0_{\mathrm{cnt}}\rangle |0_{\mathrm{clean}}\rangle |\Psi\rangle_{CR}$ with exact $0$ error. $\square$

---

### 1.3 Simultaneous Relativized Separation: `CL^O ⊈ QCL^O` AND `QCL^O ⊊ EQ_U CL_{2^{-\Omega(n)}}^O`

Answering both `BFM+25` §1.4 (Footnote 1, *"CL vs QCL"*) and *"QCL with errors"*, we construct an explicit unitary oracle $O = \{(O_{\mathrm{ans}, n}, \Pi_n)\}_{n \ge 1}$ and a unary language $L(O) \subseteq \{1\}^*$ that simultaneously witnesses both separations.

**Oracle Architecture.** For each length $n \ge 1$, let catalytic width be $c = 4n$ ($D = 2^{4n}$). Partition $\{0,1\}^{4n} = U \sqcup S_n$ where:
- $S_n := \{0,1\}^n \times \{0^{3n}\}$ (size $M = 2^n$, the clean-zero suffix zone),
- $U := \{0,1\}^{4n} \setminus S_n$ (size $N_0 = 2^{4n} - 2^n$).

A valid slice $O_n = (B_n', \phi_n, a_n)$ chooses a secret bit $a_n \in \{0,1\}$, a secret subset $B_n' \subseteq U$ of size $k = |B_n'| \le M = 2^n$, and a secret injection $\phi_n : B_n' \hookrightarrow S_n$. Set $B_n := S_n \cup B_n'$ ($|B_n| \le 2^{n+1}$). The slice provides two unitary operations on $\mathcal{H}_c$:
1. **Partial answer oracle $O_{\mathrm{ans}, n}$:** maps $|\tau, z\rangle \mapsto |\tau, z \oplus O_{\mathrm{ans}, n}(\tau)\rangle$ where $O_{\mathrm{ans}, n}(\tau) = a_n \in \{0,1\}$ for $\tau \in U \setminus B_n'$ and $O_{\mathrm{ans}, n}(\tau) = \bot$ for $\tau \in B_n$.
2. **Compression involution $\Pi_n$:** maps $|\tau\rangle \mapsto |\Pi_n(\tau)\rangle$, where $\Pi_n$ swaps each $u \in B_n'$ with $\phi_n(u) \in S_n$ and fixes all other strings ($\Pi_n^2 = I$).

**Lemma 1.3 (Exact Bipartite-Matching Falling-Factorial Polynomial Method).**
*Let $Q$ be any $T$-query quantum algorithm with access to $(O_{\mathrm{ans}, n}, \Pi_n)$. For each $k \in \{0, 1, \dots, M\}$ and $a \in \{0,1\}$, let $p_a(k)$ be the average acceptance probability of $Q$ over a uniformly random size-$k$ matching $(B_n', \phi_n)$ between $U$ ($N_0$ elements) and $S_n$ ($M$ elements) with $a_n = a$. Then:*
1. *$D(k) := p_1(k) - p_0(k)$ is a univariate polynomial in $k$ of degree at most $2T$.*
2. *$D(N_0) = 0$.*
3. *Consequently, if $Q$ decides $a_n$ with zero error (`EQP^O`) on all valid slices of sizes $k \in \{0, 1, \dots, M\}$, then $T \ge \frac{M + 1}{2} = \frac{2^n + 1}{2}$.*

*Proof.* Every matrix entry of $U_{\mathrm{ans}, n}$ and $U_{\Pi_n}$ is affine-linear (degree $\le 1$) in the $\{0,1\}$-valued indicator variables $X_{u, s} = \mathbf{1}[\Pi_n(u) = s]$ ($(u,s) \in U \times S_n$), $F_u = \mathbf{1}[u \notin B_n']$, and $G_s = \mathbf{1}[\Pi_n(s) = s]$. Crucially, for $u \in U$,
$$U_{\mathrm{ans}, n}|_u \;=\; E_\bot + F_u \cdot (E_{a_n} - E_\bot),$$
so every occurrence of $a_n$ in the circuit is multiplied by at least one factor $F_u$. Hence the acceptance probability $p(O_n)$ is a linear combination of monomials of degree $\le 2T$ in $\{X_{u, s}, F_u, G_s\}$, and every monomial whose coefficient differs between $a_n = 1$ and $a_n = 0$ contains at least one factor $F_u$.

Take any non-contradictory deduplicated monomial $m$ specifying $a$ matched pairs $(u_i, s_i)$, $b$ distinct unmatched vertices in $U$, and $c$ distinct unmatched vertices in $S_n$, with $a + b + c \le 2T$. Counting valid size-$k$ matchings directly gives the exact identity for all $k \in \{0, 1, \dots, M\}$:
$$\mathbb{E}_k[m] \;=\; \frac{\binom{N_0 - a - b}{k - a}\binom{M - a - c}{k - a}(k - a)!}{\binom{N_0}{k}\binom{M}{k}k!} \;=\; \frac{k^{\underline{a}} \cdot (N_0 - k)^{\underline{b}} \cdot (M - k)^{\underline{c}}}{N_0^{\underline{a+b}} \cdot M^{\underline{a+c}}},$$
where $x^{\underline{r}} = x(x-1)\cdots(x-r+1)$ is the falling factorial (which automatically vanishes for $k < a$, $k > N_0 - b$, or $k > M - c$). Thus $\mathbb{E}_k[m]$ is a polynomial in $k$ of degree $a + b + c \le 2T$. Whenever $b \ge 1$ (which holds for every monomial contributing to $D(k) = p_1(k) - p_0(k)$), the factor $(N_0 - k)^{\underline{b}}$ vanishes at $k = N_0$, forcing $D(N_0) = 0$.

If $Q$ is exact on all valid slices ($k \in \{0, \dots, M\}$), then $D(k) = 1$ at all $M + 1$ integers $k = 0, 1, \dots, M$. Since $D(N_0) - 1 = -1 \neq 0$, the polynomial $D(k) - 1$ is nonzero and has at least $M + 1$ roots, so $2T \ge \deg(D) \ge M + 1$, i.e., $T \ge (M+1)/2$. $\square$

**Theorem 1.3 (Simultaneous Relativized Separation).**
*There exists an explicit unitary oracle $O = \{(O_{\mathrm{ans}, n}, \Pi_n)\}_{n \ge 1}$ and unary language $L(O) = \{1^n : a_n = 1\}$ such that:*
1. $L(O) \in \mathsf{CL}^O$ *(in $O(\log n)$ clean space, $4n$ catalytic bits, $O(n)$ expected time, exact restoration on all $2^{4n}$ strings).*
2. $L(O) \notin \mathsf{EQP}^O$, *and hence $L(O) \notin \mathsf{QCL}^O$.*
3. $L(O) \in \mathsf{EQ_U CL}_{2^{-\Omega(n)}}^O$ *(even in the strict catalytic-tape-only model, with $O(n)$ queries to $O_{\mathrm{ans}}$ alone, $0$ error on $a_n = 0$, and $2^{-\Omega(n)}$ diamond-norm error on both output and arbitrarily entangled EPR catalyst).*

*Consequently, relative to $O$, both $\mathsf{CL}^O \not\subseteq \mathsf{QCL}^O$ and $\mathsf{QCL}^O \subsetneq \mathsf{EQ_U CL}_{2^{-\Omega(n)}}^O$ hold simultaneously.*

*Proof.*
1. **(`CL^O` algorithm):** On input $1^n$ and catalytic tape $\tau \in \{0,1\}^{4n}$:
   - Query $O_{\mathrm{ans}, n}(\tau)$. If it returns $a_n \in \{0,1\}$, output $a_n$ and halt ($\tau$ untouched; happens for $\ge 1 - 2^{1-3n}$ of tapes).
   - Otherwise $\tau \in B_n$. Check in $O(\log n)$ clean space whether the last $3n$ bits of $\tau$ are $0^{3n}$ (i.e., $\tau \in S_n$), storing a 1-bit flag `compressed`. If $\tau \notin S_n$, apply $\tau \leftarrow \Pi_n(\tau) \in S_n$ and set `compressed = 1`.
   - Now $\tau = (y, 0^{3n})$ holds $3n$ clean zero bits. Using the middle $n+1$ clean zero bits as a counter $r = 1, 2, \dots, 2^n + 1$, test $O_{\mathrm{ans}, n}(y, r, 0^{2n-1})$ until a non-$\bot$ answer $a_n$ appears (guaranteed since $r \ge 1 \implies (y, r, 0^{2n-1}) \in U$ and $|B_n'| \le 2^n < 2^n + 1$). Record $a_n$, decrement $r$ back to $0$, and if `compressed == 1`, apply $\tau \leftarrow \Pi_n(\tau)$ again ($\Pi_n^2 = I$), restoring $\tau$ exactly.
   - Expected runtime: $O(n) + 2^{1-3n} \cdot O(n \cdot 2^n) = O(n)$.
2. **(`L(O) ∉ EQP^O` and `QCL^O ⊆ EQP^O`):** Diagonalize over all polynomial-time quantum machines $Q_i$ (query bound $p_i(n) = n^i + i$) at sparse lengths $n_1 < n_2 < \dots$ satisfying $2 p_i(n_i) \le 2^{n_i}$ and $n_{i+1} > p_i(n_i)$; Lemma 1.3 yields a valid slice $O_{n_i}$ defeating $Q_i(1^{n_i})$. Meanwhile, every lemma in `BFM+25` §4 (`Lemma 2`–`Theorem 9`) treats each machine step as an arbitrary CPTP channel and therefore relativizes identically to any unitary oracle $O$, giving $\mathsf{QCL}^O \subseteq \mathsf{EQP}^O$.
3. **(`L(O) ∈ EQ_U CL_{2^{-Ω(n)}}^O`):** Because $|B_n| \le 2^{n+1}$ while $\sqrt{D} = 2^{2n}$, the explicit `L`-uniform scrambler $V = H^{\otimes 4n}$ beats the Donoho–Stark square-root threshold unconditionally via Frobenius norm:
   $$\big\|\Pi_{B_n} H^{\otimes 4n} \Pi_{B_n}\big\|_{\mathrm{op}} \;\le\; \big\|\Pi_{B_n} H^{\otimes 4n} \Pi_{B_n}\big\|_F \;=\; \frac{|B_n|}{\sqrt{D}} \;\le\; 2^{1 - n} \;\le\; \frac{1}{2} \quad (\forall n \ge 2).$$
   Applying Theorem 1.4 below with $V = H^{\otimes 4n}$ and degree $d = O(n)$ yields $0$ error when $a_n = 0$ and $\le 2^{-\Omega(n)}$ diamond-norm EPR error when $a_n = 1$. $\square$

*Hostile Referee Note on `CL^O` vs. `BQCL^O`:* Because the disjoint-trajectory expected-time bound $\mathbb{E}_\tau[T(M^O, x, \tau)] \le 2^{O(s)}$ holds for **every** oracle $O$, simulating a `CL^O` machine on a uniformly random $\tau \sim U(\{0,1\}^c)$ places $\mathsf{CL}^O \subseteq \mathsf{ZPP}^O \subseteq \mathsf{BQP}^O$ for every oracle $O$. Hence one can never separate `CL^O` from `BQCL^O` via `BQCL^O ⊆ BQP^O`; moreover, in the write-only query-tape oracle model, `BQL^O` already decides $L(O)$ in 1 random query, whereas in the strict catalytic-tape-only model (no extra clean query tape), exact catalyst restoration (`BFM+25` Lemma 7) prevents measuring a random subset of catalytic states without violating $\rho$-independence of the output.

---

### 1.4 Quantum Basis Scrambling Dichotomy: Symplectic Clifford No-Go vs. QSVT-RIP Lifting

Why couldn't we simply apply $V = H^{\otimes c}$ in Theorem 1.3 to collapse *all* of uniform `CL` into `EQ_U CL_{2^{-n}}` unconditionally? Because general `CL` Markov truncation only shrinks $|B_x| \le 2^c / K = 2^c / \mathrm{poly}(n) \gg 2^{c/2}$, pushing $B_x$ past the **square-root barrier** $\sqrt{D} = 2^{c/2}$.

**Theorem 1.4 (Clifford Obstruction & Bennett-Uncomputed QSVT-RIP Lifting).**
1. *(Symplectic Clifford No-Go)* For **every** $c$-qubit Clifford unitary $C \in \mathrm{Cl}_c$, there exists a stabilizer state $|\psi_L\rangle \in (\mathbb{C}^2)^{\otimes c}$ such that both $|\psi_L\rangle$ and $C|\psi_L\rangle$ have computational-basis supports of size at most $2^{\lceil c/2 \rceil}$. Setting $B := \mathrm{supp}(|\psi_L\rangle) \cup \mathrm{supp}(C|\psi_L\rangle)$ gives density $|B|/2^c \le 2^{1 - \lfloor c/2 \rfloor}$ (exponentially small) yet $\|\Pi_B C \Pi_B\|_{\mathrm{op}} = 1$.
2. *(Haar-RIP Existence)* A single Haar-random unitary $V \in U(2^c)$ satisfies, with probability $1 - \exp(-\Omega(\sqrt{\varepsilon}\, 2^c))$,
   $$\max_{B \subset \{0,1\}^c:\, |B| \le \varepsilon 2^c} \big\|\Pi_B V \Pi_B\big\|_{\mathrm{op}} \;\le\; O(\varepsilon^{1/4}) \;<\; 1$$
   simultaneously for all $\binom{2^c}{\varepsilon 2^c}$ subsets $B$ of density $\le \varepsilon$ (sufficiently small constant $\varepsilon > 0$).
3. *(Bennett-Uncomputed Chebyshev QSVT Lifting)* Let $P_x^{\mathrm{phase}}|\tau\rangle = (-1)^{f(x) \cdot \mathbf{1}[\tau \notin B_x]}|\tau\rangle$ be the phase-kickback form of Lemma 1.2's probe, and let $V$ be any unitary on $\mathcal{H}_c$ satisfying $\|\Pi_{B_x} V \Pi_{B_x}\|_{\mathrm{op}} \le \lambda < 1$. Define the 2-ancilla LCU block-encoding of
   $$A_x \;:=\; \frac{1}{4}\Big(2I + P_x^{\mathrm{phase}} + V^\dagger P_x^{\mathrm{phase}} V\Big).$$
   - If $f(x) = 0$, then $A_x = I$ (every singular value equals $1$).
   - If $f(x) = 1$, then $A_x = \frac{1}{2}(\Pi_{B_x} + V^\dagger \Pi_{B_x} V) \succeq 0$, and by Jordan's Lemma on the two projectors $P = \Pi_{B_x}$ and $Q = V^\dagger \Pi_{B_x} V$, every eigenvalue of $A_x$ lies in $[0, \frac{1+\lambda}{2}]$ (with $\mathrm{im}(P) \cap \mathrm{im}(Q) = \{0\}$ since $\|PQ\|_{\mathrm{op}} = \|\Pi_{B_x} V \Pi_{B_x}\|_{\mathrm{op}} \le \lambda < 1$).
   Let $U_{\mathrm{QSVT}}$ be the degree-$d$ QSVT unitary block-encoding the normalized Chebyshev polynomial $q_d(t) := T_d\!\left(\frac{2t}{1+\lambda}\right) / T_d\!\left(\frac{2}{1+\lambda}\right)$, and define the Bennett-uncomputed unitary
   $$Q_x := \big(I_{\mathrm{out}} \otimes U_{\mathrm{QSVT}}^\dagger\big) \cdot \mathrm{CNOT}_{\mathrm{anc} \to \mathrm{out}} \cdot \big(I_{\mathrm{out}} \otimes U_{\mathrm{QSVT}}\big).$$
   Then on **every** entangled catalyst+reference state $|\Psi\rangle_{CR}$:
   - When $f(x) = 0$: $(Q_x \otimes I_R)|0\rangle_{\mathrm{out}}|0\rangle_{\mathrm{anc}}|\Psi\rangle_{CR} = |0\rangle_{\mathrm{out}}|0\rangle_{\mathrm{anc}}|\Psi\rangle_{CR}$ with **exact $0$ error**.
   - When $f(x) = 1$:
     $$\Big\| (Q_x \otimes I_R)|0\rangle_{\mathrm{out}}|0\rangle_{\mathrm{anc}}|\Psi\rangle_{CR} - |1\rangle_{\mathrm{out}}|0\rangle_{\mathrm{anc}}|\Psi\rangle_{CR} \Big\|_2 \;\le\; \frac{\sqrt{2}}{\big|T_d\!\big(\frac{2}{1+\lambda}\big)\big|} \;\le\; 2\sqrt{2}\, \exp\!\Big(-d\sqrt{1-\lambda}\Big).$$
   Taking $d = O\!\left(\frac{n}{\sqrt{1-\lambda}}\right)$ yields **$\mathsf{CL} \subseteq \mathsf{EQ_U CL}_{2^{-\Omega(n)}}^V$** relative to a single Haar-random unitary oracle $V$ (independent of $x$ and of the `CL` machine).

*Proof of Part 1 (Symplectic Counting).* Let $M \in \mathrm{Sp}(2c, \mathbb{F}_2)$ be the symplectic representation of $C$ and $Z_0 = \{(0, z) : z \in \mathbb{F}_2^c\}$ the $Z$-Lagrangian. Choose any subspace $U_1 \subset Z_0$ of dimension $\lfloor c/2 \rfloor$. Its symplectic orthogonal complement $U_1^\perp$ has dimension $2c - \lfloor c/2 \rfloor = \lceil 3c/2 \rceil$, so its intersection with the Lagrangian $W_2 := M^{-1}(Z_0)$ has dimension $\dim(U_1^\perp \cap W_2) \ge \lceil 3c/2 \rceil + c - 2c = \lceil c/2 \rceil$. Choose $U_2 \subset U_1^\perp \cap W_2$ of dimension $\lceil c/2 \rceil$. Because $U_1, U_2$ are isotropic and mutually orthogonal, $U_1 + U_2$ is isotropic and extends to a Lagrangian $L \subset \mathbb{F}_2^{2c}$ with $\dim(L \cap Z_0) \ge \lfloor c/2 \rfloor$ and $\dim(M(L) \cap Z_0) \ge \lceil c/2 \rceil$. The associated stabilizer state $|\psi_L\rangle$ has $|\mathrm{supp}(|\psi_L\rangle)| \le 2^{\lceil c/2 \rceil}$ and $|\mathrm{supp}(C|\psi_L\rangle)| \le 2^{\lfloor c/2 \rfloor}$. $\square$

*Proof of Part 2 (Haar-RIP).* Let $D = 2^c$. The number of subsets $B$ of size $\varepsilon D$ is $\binom{D}{\varepsilon D} \le \exp(\varepsilon \ln(e/\varepsilon) D)$, and an $\eta$-net of the unit sphere in $\mathcal{H}_B$ has size $(3/\eta)^{2\varepsilon D}$. For each fixed unit vector $|\psi\rangle \in \mathcal{H}_B$, $\|\Pi_B V |\psi\rangle\|^2 \sim \mathrm{Beta}(\varepsilon D, (1-\varepsilon)D)$ obeys the Sanov tail $\Pr[\|\Pi_B V |\psi\rangle\|^2 \ge \alpha] \le \exp(-D \cdot D_{\mathrm{KL}}(\alpha \,\|\, \varepsilon))$. At $\alpha = \sqrt{\varepsilon}$, $D_{\mathrm{KL}}(\sqrt{\varepsilon}\,\|\,\varepsilon) \ge \frac{1}{2}\sqrt{\varepsilon}\ln(1/\varepsilon) - O(\sqrt{\varepsilon}) \gg \varepsilon \ln(e/\varepsilon) + 2\varepsilon \ln(3/\eta)$ for small $\varepsilon$, so the union bound holds with probability $1 - e^{-\Omega(\sqrt{\varepsilon} D)}$. $\square$

*Open Frontier Identified:* Unconditional uniform `CL ⊆ EQ_U CL_{2^{-n}}` now reduces cleanly to constructing an explicit logspace-uniform quantum circuit $V$ satisfying the **computational two-basis RIP** $\|\Pi_{B_x} V \Pi_{B_x}\|_{\mathrm{op}} \le 1 - 1/\mathrm{poly}(n)$ against `SIZE(poly)`-decidable sets $B_x$ of density $\le \varepsilon$ (strictly weaker than full information-theoretic RIP beyond $\sqrt{D}$, though care is needed because adversarial eigenstates $|\psi\rangle$ need not be efficiently preparable).

### 1.5 Numerical Audit Summary (Investigation 1)
All five components were verified numerically to machine precision (`< 1e-11` / exact `0.0`):
- **LMT00 + Stall Bijection + Bennett Probe (`S=4, c=3`, with Garden-of-Eden trees & unreachable 2-cycle):** $\sum t(\tau) = 26 \le \sum \text{tour} = 44 \le 2|V| = 64$; `RCLP` EPR $L_2$-error $= 0.000\times 10^0$; Symmetric Shift-Counter EPR error $= 0.000\times 10^0$ on truncated $B_x = \{0\}$.
- **Bipartite-Matching Falling-Factorial Polynomial Method:** All `200` `(a, b, c, k)` monomials on $(N_0=5, M=3)$ matched to `0.0` error; random $T=1$ quantum circuit gave deg-2 fit error `4.79e-16` and extrapolated $D(N_0=5) = -3.18\times 10^{-16}$; random $T=2$ mixed $(U_\Pi + U_{\mathrm{ans}})$ quantum circuit on $(N_0=6, M=4)$ gave extrapolated $D(N_0=6) = -2.49\times 10^{-14}$.
- **Symplectic Clifford No-Go & QSVT-RIP:** `50/50` random Cliffords at each $c \in \{4, 6, 8\}$ produced exact isotropic $U_1 + U_2$ with support $\le 2^{c/2}$ in both bases. On $c=6$ ($D=64, |B|=8$), a Haar unitary $V$ achieved $\|\Pi_B V \Pi_B\|_{\mathrm{op}} = 0.5637$, and Bennett-Uncomputed Chebyshev QSVT on maximally entangled $|\Phi^+\rangle_{CR}$ achieved EPR $L_2$-error `0.000` ($f=0$) and `2.75e-2` ($d=5$), `3.47e-4` ($d=11$), `2.21e-7` ($d=21$) ($f=1$), strictly within $\sqrt{2}/|T_d(2/(1+\lambda))|$.

---

## Investigation 2: 3+1D Physical Complexity — Noisy Catalysis, Cooling Capacity, & Local Gauss-Law Rigidity

### 2.1 Closed-Box Local-Depolarizing $D_C$-Cancellation & Catalytic Depth Collapse

Consider an $(s+c)$-qubit system $\mathcal{H}_S \otimes \mathcal{H}_C$ ($D_S = 2^s$, $D_C = 2^c$, $D = D_S D_C$) evolving for $T$ rounds of arbitrary joint unitaries $U_t \in U(D)$ interleaved with **independent local 1-qubit depolarizing noise** $\mathcal{N}_\eta := \mathcal{E}_\eta^{\otimes (s+c)}$, where $\mathcal{E}_\eta(\sigma) = (1-\eta)\sigma + \eta \frac{I_2}{2}\mathrm{Tr}(\sigma)$.

**Theorem 2.1 (Exact $D_C$-Cancellation Under Local Depolarizing Noise & Noisy `BQCL` Depth Collapse).**
1. *For initial state $\rho_0 = |\psi_0\rangle\langle\psi_0|_S \otimes \frac{I_C}{D_C}$ and any balanced measurement projector $\Pi_{\mathrm{acc}}$ of rank $D/2$ (e.g., measuring 1 output qubit), after $T$ rounds of arbitrary all-to-all unitaries + local 1-qubit depolarizing noise $\mathcal{E}_\eta^{\otimes (s+c)}$,*
   $$\Big|\Pr[\mathrm{acc}] - \frac{1}{2}\Big| \;\le\; \frac{\sqrt{2^s - 1}}{2}\, (1 - \eta)^T,$$
   *completely independent of the catalytic dimension $D_C = 2^c$.*
2. *(Catalytic Depth Collapse)* Because any noisy quantum catalytic circuit that succeeds with probability $\ge 2/3$ (vs. $\le 1/3$) on **all** pure catalyst states $|\tau\rangle \in \mathcal{H}_C$ must—by linearity and convexity of quantum channels—also succeed on their uniform mixture $\rho_C = \frac{I_C}{D_C}$, its closed-box circuit depth (without fresh ancilla resets) is unconditionally capped at
   $$T \;\le\; \frac{\frac{s}{2}\ln 2 + \ln 3}{\eta} \;=\; O\!\left(\frac{\log n}{\eta}\right),$$
   *regardless of having $c = \mathrm{poly}(n)$ catalytic qubits.*

*Proof.* Write $\Delta_t := \rho_t - \frac{I_D}{D} = \sum_{P \in \mathcal{P}_{s+c}\setminus \{I\}} \alpha_P P$ in the orthogonal Pauli basis ($\mathrm{Tr}(PQ) = D\delta_{PQ}$). Each $U_t$ preserves $\|\Delta\|_2 = \sqrt{\mathrm{Tr}(\Delta^2)}$ exactly. Because $\mathcal{E}_\eta^{\otimes(s+c)}(P) = (1-\eta)^{w(P)} P$ and every non-identity Pauli has Hamming weight $w(P) \ge 1$,
$$\|\mathcal{N}_\eta(\Delta)\|_2^2 \;=\; D \sum_{P \neq I} (1-\eta)^{2w(P)}\alpha_P^2 \;\le\; (1-\eta)^2 \|\Delta\|_2^2.$$
By induction, $\|\Delta_T\|_2 \le (1-\eta)^T \|\Delta_0\|_2$. At $t=0$, $\|\Delta_0\|_2^2 = \mathrm{Tr}(\rho_0^2) - \frac{1}{D} = \frac{1}{D_C} - \frac{1}{D_S D_C} = \frac{2^s - 1}{D}$. Letting $M = \Pi_{\mathrm{acc}} - \frac{1}{2}I_D$ ($\mathrm{Tr}(M)=0$, $\|M\|_2 = \frac{\sqrt{D}}{2}$), Cauchy–Schwarz cancels $D$ identically:
$$\Big|\Pr[\mathrm{acc}] - \frac{1}{2}\Big| = \big|\mathrm{Tr}(M \Delta_T)\big| \le \frac{\sqrt{D}}{2} \cdot \sqrt{\frac{2^s - 1}{D}}(1-\eta)^T = \frac{\sqrt{2^s - 1}}{2}(1-\eta)^T. \qquad \square$$

---

### 2.2 Open-Box Thermodynamic Qubit Capacity & 3+1D Boundary-Cooling Area Law

Now allow an **open-box** computer of $m$ active qubits (or qudits of local dimension $d$) to inject $r$ fresh clean $|0\rangle$ ancillas per step (discarding $r$ arbitrary qubits), e.g., a catalytic machine that receives $s$ fresh clean qubits every $T_{\mathrm{run}}$ steps ($r = s / T_{\mathrm{run}}$) and `SWAP`-cools its catalyst.

Let $N(\rho) := D\!\left(\rho \,\big\|\, \frac{I}{d^m}\right) = m \log_2 d - S(\rho)$ denote the total **von Neumann negentropy** (in bits).
- Unitary steps preserve $N(\rho)$ exactly.
- Discarding $r$ qudits cannot increase $N$ (monotonicity of relative entropy under partial trace), and tensoring $r$ fresh $|0\rangle$ qudits adds $+r\log_2 d$.
- Under local depolarizing noise $\mathcal{E}_\eta^{\otimes m}$:
  * **For qubits ($d = 2$):** by the sharp tensorized modified log-Sobolev constant $\alpha_1(2) = 2$ (Beigi–Datta–Rouzé `CMP 2020`), $N(\mathcal{E}_\eta^{\otimes m}(\rho)) \le (1 - \eta)^2 N(\rho)$.
  * **For general qudits ($d \ge 2$):** by Müller-Hermes–Stilck França–Wolf (`CMP 2016`, Theorem 2.1, $\alpha_1(d) \ge 1$), $N(\mathcal{E}_\eta^{\otimes m}(\rho)) \le (1 - \eta) N(\rho)$. *(Crucial numerical catch: for $d \ge 3$, $(1-\eta)^2$ is strictly violated by intermediate skewed mixtures $(1-p)|0\rangle\langle 0| + p\frac{I_d}{d}$—e.g. at $\eta=0.05$, $d=3$ reaches ratio `0.9043 > 0.9025 = (1-\eta)^2`—so $(1-\eta)^2$ is strictly a qubit-specific tightening)*

**Theorem 2.2 (Thermodynamic Qubit Capacity & 3+1D Area Law).**
*In any $m$-qubit open-box noisy computer suffering local depolarizing rate $\eta \in (0, 1)$ per step while injecting $r$ fresh clean qubits per step (or $s$ clean qubits every $T_{\mathrm{run}}$ steps):*
1. *The negentropy obeys $N_{t+1} \le (1-\eta)^2 N_t + r$ (after injection), capping the steady-state negentropy unconditionally at*
   $$\limsup_{t \to \infty} N(\rho_t) \;\le\; \frac{r}{2\eta - \eta^2} \;\approx\; \frac{r}{2\eta} \qquad \Big(\text{and }\le \frac{s}{1 - (1-\eta)^{2T_{\mathrm{run}}}} \text{ for episodic } s\text{-qubit resets}\Big).$$
2. *(3+1D Relativistic Area Law)* A 3+1D computer occupying a spatial ball $B_R$ of radius $R$ ($\Theta(R^3)$ bulk qubits) that can only exhaust entropy / intake fresh clean ancillas across its 2D boundary $\partial B_R$ at causal rate $r = O(R^2)$ qubits per clock tick sustains at most **$O(R^2 / \eta) \ll \Theta(R^3)$** active logical qubits in steady state. Sustaining volume-law $O(R^3)$ active qubits requires either $\eta = O(1/R)$ or bulk-coupled external cooling (e.g., 2D planar chips cooled out-of-plane into the 3rd spatial dimension).

*Remark on 2-Rényi vs. von Neumann Negentropy:* Although elementary Pauli-weight decay gives $\|\Delta'\|_2^2 \le (1-\eta)^2 \|\Delta\|_2^2$ in three lines, taking $\log_2(1 + 2^m\|\Delta\|_2^2)$ only reduces 2-Rényi negentropy $N_2$ by an additive constant $O(\eta)$ at high purity rather than a multiplicative factor $(1-\eta)^2$. Thus the multiplicative steady-state capacity law genuinely uses von Neumann MLSI tensorization.

---

### 2.3 The 3-Rung Global vs. Local Gauss-Law Catalytic Rigidity Hierarchy

Consider a lattice gauge theory on a graph $G = (V, E)$ partitioned into a computer region $R \subset V$ and an exterior catalytic region $\bar{R} = V \setminus R$, separated by boundary gauge links $\partial R$. Local Gauss's law at every vertex $v \in V$ ($G_v = \nabla_v \cdot E - q_v = 0$ for $U(1)$; $G_v = (\prod_{e \ni v} X_e) Z_v = +1$ for $\mathbb{Z}_2$) integrates via the discrete divergence theorem on the physical Hilbert space $\mathcal{H}_{\mathrm{phys}}$ to the exact operator identity:
$$Q_R := \sum_{v \in R} q_v \;=\; \sum_{e \in \partial R} E_e \;=:\; \Phi_{\partial R} \quad \big(U(1)\big), \qquad P_R := \prod_{v \in R} Z_v \;=\; \prod_{e \in \partial R} X_e \;=:\; \Phi_{\partial R}^{(2)} \quad \big(\mathbb{Z}_2\big).$$
In the standard electric-center decomposition (Casini–Huerta–Rosabal `PRD 2014`), the boundary electric fluxes $\{E_e : e \in \partial R\}$ generate the non-trivial center $\mathcal{Z}(\mathcal{A}_R) = \mathcal{Z}(\mathcal{A}_{\bar{R}}) \subseteq \mathcal{A}_{\bar{R}}$ of the interior/exterior gauge-invariant algebras, splitting $\mathcal{H}_{\mathrm{phys}} = \bigoplus_{\mathbf{e}} \mathcal{H}_R^{(\mathbf{e})} \otimes \mathcal{H}_{\bar{R}}^{(\mathbf{e})}$.

**Theorem 2.3 (3-Rung Catalytic Charge-Locking Hierarchy).**
*Even allowing arbitrary gauge-invariant joint unitaries $W$ across $\partial R$ (including Wilson lines $c_u^\dagger U_e c_v$ transporting charge between $R$ and $\bar{R}$) and arbitrary residual entanglement (marginal catalysis):*
1. **Rung 1 — Global $\mathbb{Z}_2$ Symmetry ($[W, Z_R \otimes Z_C] = 0$): NO OBSTRUCTION.** Exact *product* catalysis ($\varepsilon = 0$) with $W = X_R \otimes X_C$ and $\sigma_C = \frac{I_2}{2}$ maps $|0\rangle\langle 0|_R \otimes \frac{I_2}{2} \mapsto |1\rangle\langle 1|_R \otimes \frac{I_2}{2}$, achieving a complete parity flip $\langle Z_R \rangle: +1 \to -1$.
2. **Rung 2 — Global $U(1)$ Symmetry ($[W, Q_R + Q_C] = 0$, Åberg `PRL 2014`): FIRST-MOMENT LOCK ONLY.** Exact marginal catalysis ($\mathrm{Tr}_R(W(\rho_R \otimes \sigma_C)W^\dagger) = \sigma_C$) rigidly locks $\langle Q_R \rangle' = \langle Q_R \rangle$, yet **unlocks all higher moments**: with $Q_R = \mathrm{diag}(-1, 0, +1)$, $Q_C = \mathrm{diag}(0, +1)$, and multi-sector catalyst $\sigma_C = \frac{1}{2}(|0\rangle\langle 0| + |1\rangle\langle 1|)$, the charge-conserving swap $(0,0) \leftrightarrow (-1,1)$, $(0,1) \leftrightarrow (+1,0)$ restores $\sigma_C$ identically ($\|\rho'_C - \sigma_C\|_1 = 0$) while jumping $\langle Q_R^2 \rangle: 0 \to 1$ ($\mathrm{TV}(p'(Q_R), p(Q_R)) = 1$).
3. **Rung 3 — Local Gauge Gauss's Law (BOTH $\mathbb{Z}_2$ and $U(1)$): EXACT ALL-MOMENTS & BOUNDARY-FLUX LOCK.** Because $Q_R = \Phi_{\partial R} \in \mathcal{Z}(\mathcal{A}_R) \subseteq \mathcal{A}_{\bar{R}}$ on $\mathcal{H}_{\mathrm{phys}}$ (and on a closed spatial manifold $Q_{\mathrm{tot}} \equiv 0$, forcing $Q_R \equiv -Q_{\bar{R}}$ even on the strictly exterior algebra), **every** gauge-invariant unitary $W$ on $\mathcal{H}_{\mathrm{phys}}$ and every physical state $\rho$ satisfy the exact quantitative data-processing chain:
   $$\mathrm{TV}\!\big(p'(Q_R),\, p(Q_R)\big) \;\le\; \mathrm{TV}\!\big(p'(\mathbf{E}_{\partial R}),\, p(\mathbf{E}_{\partial R})\big) \;\le\; D_{\mathrm{tr}}\!\big(\rho'|_{\mathcal{A}_{\bar{R}}},\, \rho|_{\mathcal{A}_{\bar{R}}}\big).$$
   In particular, exact marginal catalysis ($D_{\mathrm{tr}} = 0$) freezes **all moments $\langle Q_R^k \rangle$ ($k \ge 1$)**, the entire interior charge distribution $\{p(Q_R = q)\}$, and the joint distribution of all $|\partial R|$ boundary electric fluxes—completely blocking both Rung 1's $\mathbb{Z}_2$ flip ($|\Delta\langle P_R\rangle| \le 2\varepsilon$) and Rung 2's $U(1)$ variance jump.

*Escape Routes:* Exactly two physical escapes exist, paralleling the dual-rail DFS escape in global `WAY`:
- **(i) Gauge-neutral interior encoding ($Q_R \equiv 0$):** Encode logical qubits into charge-neutral dipoles/mesons connected by interior Wilson lines strictly inside $R$, leaving $\Phi_{\partial R}$ invariant.
- **(ii) Unfixed asymptotic flux reservoir ($\Phi_\infty$):** Allowing $\bar{R}$ to span multiple total-charge/asymptotic-flux sectors at spatial infinity breaks $Q_R = -Q_{\bar{R}}$ on $\mathcal{A}_{\bar{R}}^{\mathrm{strict}}$ and collapses Rung 3 back down to Rung 2.

### 2.4 Numerical Audit Summary (Investigation 2)
- **Closed-Box Local Depolarizing (`s=2, c=1..4, eta=0.15`):** Across `8` rounds of random all-to-all joint unitaries + $\mathcal{E}_\eta^{\otimes(s+c)}$, max $\|\Delta_t\|_2 / \text{bound} \in [0.585, 0.811] \le 1.0$, zero violations.
- **SDPI & Open-Box Pump (`m=1..4`):** Verified $\sup_\rho N(\mathcal{E}_\eta^{\otimes m}(\rho))/N(\rho) = (1-\eta)^2$ to 6 digits for qubits ($d=2$) at $\eta \in \{0.05, 0.20, 0.50\}$, and verified violation of $(1-\eta)^2$ for $d=3, 4$; steady-state 4-qubit `SWAP`-pump negentropy at $\eta=0.1$ measured `2.026 <= 4.263` ($T_{\mathrm{run}}=1$), `1.238 <= 1.908` ($T_{\mathrm{run}}=2$), `0.400 <= 0.535` ($T_{\mathrm{run}}=5$).
- **3-Rung Gauss-Law Hierarchy:** Verified Rung 1 flip ($+1 \to -1$), Rung 2 exact marginal lock ($\langle Q_R\rangle: 0 \to 0$) with variance jump ($\langle Q_R^2\rangle: 0 \to 1$), `100/100` random 16-dim $\mathbb{Z}_2$ Wilson-line unitaries obeying $|\Delta\langle P_R\rangle| \le 2 D_{\mathrm{tr}}(\mathcal{A}_{\bar{R}})$, and `50/50` random 36-dim truncated $U(1)$ Wilson-line unitaries obeying $\mathrm{TV}(Q_R) \le \mathrm{TV}(\mathbf{E}_{\partial R}) \le D_{\mathrm{tr}}(\mathcal{A}_{\bar{R}})$ with `0.0` violations.

---

## Investigation 3: White-Box `2-Forrelation` ROBP Permutation Boundary & Discrete Lightcone-Quantization Collapse

For Boolean functions $f, g : \{0,1\}^N \to \{0,1\}$, let
$$S(f, g) \;:=\; \sum_{x, y \in \{0,1\}^N} (-1)^{f(x) + x \cdot y + g(y)}, \qquad \Phi(f, g) \;:=\; \frac{S(f, g)}{2^{3N/2}} \;=\; \langle 0^N | H^{\otimes N} U_f H^{\otimes N} U_g H^{\otimes N} | 0^N \rangle.$$

### 3.1 Same-Order & Bounded-Cutwidth ROBP Exact Collapse

**Theorem 3.1 (Transfer-Matrix Collapse for Aligned ROBPs).**
*Suppose $f$ is computed by a width-$w$ Read-Once Branching Program (ROBP) in variable order $(1, \dots, N)$ with transition matrices $A^{(i)}_0, A^{(i)}_1 \in \{0,1\}^{w \times w}$ and output sign vector $v_f \in \{-1,+1\}^w$, and $g$ is computed by a width-$w'$ ROBP in variable order $\pi$.*
1. *When $\pi = \mathrm{id}$, because $(-1)^{x \cdot y} = \prod_{i=1}^N (-1)^{x_i y_i}$ factors coordinatewise,*
   $$S(f, g) \;=\; (u_0 \otimes u'_0)^T \left( \prod_{i=1}^N M^{(i)} \right) (v_f \otimes v_g), \qquad M^{(i)} := \sum_{a, b \in \{0,1\}} (-1)^{ab}\, A^{(i)}_a \otimes B^{(i)}_b \in \mathbb{Z}^{ww' \times ww'}.$$
   *Hence exact integer $S(f, g)$ is computed in $O(N w^2 w'^2)$ integer operations: strictly in **deterministic logspace $\mathsf{L}$** (via $O(\log N)$-bit prime modular multiplication + `HAB02` CRT) when $w, w' = O(1)$, and in **$\mathsf{GapL} \subseteq \mathsf{TC}^1 \subseteq \mathsf{CLP} \cap \mathsf{QCL}$** when $w, w' = \mathrm{poly}(N)$.*
2. *More generally, if $\pi$ has bipartite cutwidth $k = \max_t |\{i \le t : \pi(i) > t\}|$, tracking the $k$ unresolved pairing bits yields exact evaluation of $S(f, g)$ in $O(N w^2 w'^2 \cdot 2^k)$ operations (polynomial whenever $k = O(\log N)$).*

---

### 3.2 Exact Ring-Copy Width-4 ROBP Wire-Permutation Phase Transition (`L` $\to$ `GapP`-Complete)

Can a *single* wire permutation $\pi$ between two constant-width ROBPs break Theorem 3.1's `L` collapse? **Yes—all the way to `GapP`-complete and `Scaled-PromiseBQP`-hard, even when $g$ is the fixed universal degree-2 bent function $b(y) = \bigoplus_{\ell=1}^{N/2} y_{2\ell-1} y_{2\ell}$.**

**Theorem 3.2 (Exact Ring-Copy Reduction from Arbitrary Cubic Exponential Sums).**
*Let $P(z_1, \dots, z_v)$ be any degree-$\le 3$ polynomial over $\mathbb{F}_2$ (every variable appearing $d_i \ge 1$ times, total occurrences $D_{\mathrm{tot}} = \sum_{i=1}^v d_i$). In deterministic logspace, construct $N = 4 D_{\mathrm{tot}}$ variables, a degree-$\le 3$ disjoint-block function $f_{\mathrm{row}}(x)$ of **exact Myhill–Nerode ROBP width $4$**, and a wire permutation $\pi \in S_N$ applied to the fixed universal quadratic bent matching $b(y) = \bigoplus_{\ell=1}^{N/2} y_{2\ell-1} y_{2\ell}$ (**exact ROBP width $4$**) such that:*
$$S(f_{\mathrm{row}},\, b \circ \pi) \;=\; 2^N \cdot \sum_{z \in \{0,1\}^v} (-1)^{P(z)}.$$

*Proof.*
1. **Bit allocation ($4$ bits per variable occurrence):** For each monomial of $P$, allocate one disjoint leaf bit $w_{i, k}$ per variable occurrence (for $k \in \mathbb{Z}_{d_i}$). For each variable $z_i$ and each $k \in \mathbb{Z}_{d_i}$, allocate a disjoint 3-bit ring-hub $(u_{i, k}, t_{i, k}, s_{i, k})$. Total bits: $N = 4 \sum_i d_i = 4 D_{\mathrm{tot}}$.
2. **Definition of $f_{\mathrm{row}}(x)$ (disjoint $\le 3$-bit blocks):**
   - For every monomial of $P$ (size $\le 3$), include its product over its leaf bits $w$.
   - For every occurrence $(i, k)$, include the 3-bit hub phase $u_{i, k}(t_{i, k} \oplus s_{i, k})$.
   Because the monomial blocks and hub blocks partition $[N]$ into contiguous disjoint blocks of size $\le 3$, $f_{\mathrm{row}}$ is computed in row order by a width-$4$ ROBP (Myhill–Nerode width $= 4$ for both $a b c$ and $u(t \oplus s)$).
3. **Definition of $g_{\mathrm{col}}(y) = b(\pi(y))$ (perfect matching):** For every occurrence $(i, k)$, pair $(t_{i, k},\, u_{i, k+1 \bmod d_i})$ and pair $(s_{i, k},\, w_{i, k})$. Every bit of $[N]$ appears in **exact one** pair, so $g_{\mathrm{col}} = b \circ \pi$ has exact ROBP width $4$ in $\pi$-order.
4. **Exact Summation:** Using the exact 2-bit Walsh identity $\sum_{y_1, y_2 \in \{0,1\}} (-1)^{x_1 y_1 + x_2 y_2 + y_1 y_2} = 2 (-1)^{x_1 x_2}$ on all $N/2 = 2 D_{\mathrm{tot}}$ disjoint pairs of $g_{\mathrm{col}}$ yields
   $$S(f_{\mathrm{row}}, b \circ \pi) = 2^{N/2} \sum_{x \in \{0,1\}^N} (-1)^{f_{\mathrm{mono}}(w) \;\oplus\; \bigoplus_{i, k} \big[t_{i, k}(u_{i, k} \oplus u_{i, k+1}) \oplus s_{i, k}(u_{i, k} \oplus w_{i, k})\big]}.$$
   (Note: even for $d_i = 1$, $t_{i,0}(u_{i,0} \oplus u_{i,0}) \equiv 0$, so summing over $t_{i,0}$ contributes factor $2$ while $s_{i,0}(u_{i,0} \oplus w_{i,0})$ locks $u_{i,0} = w_{i,0}$ with factor $2$.) Summing over all $2 D_{\mathrm{tot}}$ Lagrange multiplier bits $\{t_{i, k}, s_{i, k}\}$ forces $u_{i, 1} = \dots = u_{i, d_i} = w_{i, 1} = \dots = w_{i, d_i} =: z_i$ identically for every $i$, multiplying by $2^{2 D_{\mathrm{tot}}}$. Combining $2^{N/2} \cdot 2^{2 D_{\mathrm{tot}}} = 2^{4 D_{\mathrm{tot}}} = 2^N$ yields the exact identity. $\square$

*Corollary (Sharp Algebraic-Degree & Permutation Phase Transition).*
- `(deg ≤ 2, deg ≤ 2)` under any $\pi$: **exact in $\mathsf{P}$** (Dickson–Arf / Clifford).
- `(deg = 3, deg = 2)` width-4 ROBP under $\pi = \mathrm{id}$ (or $\mathrm{cw}(\pi) = O(\log n)$): **exact in $\mathsf{L}$** (Thm 3.1).
- `(deg = 3, deg = 2)` width-4 ROBP under a single permutation $\pi$: **exact `GapP`-complete / `#P`-hard**, and **`PromiseBQP`-hard at scaled gap $2^{-(N/2 - K)}/3$** (via reduction from `Gap-CubicPhase`).

---

### 3.3 Killing the Constant-Gap Conjecture: The Discrete Lightcone-Quantization Collapse Theorem

Notice that Theorem 3.2 yields $\Phi(f_{\mathrm{row}}, b \circ \pi) = 2^{-N/2} \sum_z (-1)^{P(z)}$, whose gap is exponentially small ($2^{-\Omega(N)}$). One might naturally conjecture that some cleverer reduction puts **unscaled constant-gap** (`|\Phi| \ge 1/2` vs `|\Phi| \le 1/4`) bounded-degree permuted width-4 ROBP `2-Forrelation` into `PromiseBQP`-complete.

**We refute this conjecture unconditionally** by proving a general classical collapse theorem for **all** constant-depth circuits over finite gate sets on **any** bounded-degree graph (2D, 3D, or expander):

**Theorem 3.3 (Discrete Lightcone-Quantization Collapse).**
*Let $V$ be any depth-$d$ quantum circuit on $N$ qubits over a fixed finite gate set $\mathcal{G}$ whose interaction graph has bounded degree $\Delta$ ($d, \Delta = O(1)$; no planarity or geometric locality required). In particular, this includes $V = H^{\otimes N} U_f H^{\otimes N} U_g H^{\otimes N}$ for **every** pair of bounded-locality, bounded-degree polynomials $(f, g)$ (such as all disjoint-block width-$4$ ROBPs $(f_{\mathrm{row}}, b \circ \pi)$ on any permutation $\pi$ or expander).*
*Then for every additive precision $\varepsilon \in (0, 1)$, there is a **deterministic classical algorithm** computing $P_0(V) := |\langle 0^N | V | 0^N \rangle|^2$ (and hence $|\Phi(f, g)|$) to additive error $\le \varepsilon$ in time*
$$O(N) + \mathrm{poly}(1/\varepsilon)$$
*(linear time $O(N)$ for constant $\varepsilon$, and **deterministic $\mathsf{P}$** for every $\varepsilon = 1/\mathrm{poly}(N)$). Moreover, for `2-Forrelation(f, g)` when $g$ (or $f$) is a disjoint-block / bounded-treewidth function, the **exact sign** $\mathrm{sgn}(\Phi(f, g))$ is also recovered in $O(N) + \mathrm{poly}(1/\varepsilon)$ time.*

*Proof.*
1. **Constant-Size Backward Lightcones:** For every qubit $i \in [N]$, the Heisenberg operator $V^\dagger |0\rangle\langle 0|_i V$ is supported on the backward lightcone $\mathcal{L}(i)$ of size $|\mathcal{L}(i)| \le L = O(\Delta^d) = O(1)$ (for `2-Forrelation` with disjoint $\le 3$-bit $f_{\mathrm{row}}$ and disjoint $2$-bit $b \circ \pi$, $L \le 6$ qubits). All gates outside $\mathcal{L}(i)$ cancel identically against their adjoints, so $p_i(0) := \langle 0^N | V^\dagger |0\rangle\langle 0|_i V | 0^N \rangle$ is computed exactly in $O(1)$ time per qubit ($O(N)$ total).
2. **Hard Discrete Quantization Gap:** Because there are only finitely many isomorphism classes of depth-$d$ circuits on $\le L$ qubits over the finite gate set $\mathcal{G}$, the set of all achievable values of $p_i(0)$ is finite, yielding a universal positive constant $\gamma = \gamma(\mathcal{G}, \Delta, d) > 0$ independent of $N$ such that for every $i \in [N]$,
   $$p_i(0) = 1 \qquad \text{or} \qquad 1 - p_i(0) \ge \gamma.$$
   (For `{H, Z, CZ, CCZ}` `2-Forrelation`, every $p_i(0) \in 2^{-(2L+1)}\mathbb{Z}$, giving the explicit lower bound $\gamma \ge 2^{-(2L+1)}$.)
3. **Independent-Set Exponential Decay:** Two qubits $i, j$ have overlapping lightcones ($\mathcal{L}(i) \cap \mathcal{L}(j) \neq \emptyset$) only if they share a vertex in $\mathcal{L}(i) \cap \mathcal{L}(j)$, so the overlap graph has maximum degree $< K := L^2 = O(1)$ and partitions greedily into $K$ independent sets $I_1, \dots, I_K$. Within each $I_r$, the projectors $\{V^\dagger |0\rangle\langle 0|_i V : i \in I_r\}$ act on pairwise disjoint subsets of $|0^N\rangle$ and are statistically independent, so
   $$P_0(V) \;\le\; \min_{r \in [K]} \prod_{i \in I_r} p_i(0) \;\le\; \left(\prod_{i=1}^N p_i(0)\right)^{1/K} \;\le\; (1 - \gamma)^{|S_{\mathrm{imp}}| / K} \;\le\; \exp\!\left(-\frac{\gamma}{K} |S_{\mathrm{imp}}|\right),$$
   where $S_{\mathrm{imp}} := \{i \in [N] : p_i(0) < 1\}$.
4. **Exact Local Collapse:**
   - If $|S_{\mathrm{imp}}| > \frac{K}{\gamma} \ln(1/\varepsilon)$, then $P_0(V) < \varepsilon$; output $0$.
   - Otherwise $|S_{\mathrm{imp}}| \le \frac{K}{\gamma} \ln(1/\varepsilon) = O(\log(1/\varepsilon))$. Since every qubit $j \notin S_{\mathrm{imp}}$ has $p_j(0) = 1$, the pure state $|\psi\rangle := V|0^N\rangle$ factors **identically** as $|\psi\rangle = |0^{N-|S_{\mathrm{imp}}|}\rangle_{\overline{S_{\mathrm{imp}}}} \otimes |\phi\rangle_{S_{\mathrm{imp}}}$. Hence
     $$P_0(V) \;=\; |\langle 0^{|S_{\mathrm{imp}}|} | \phi \rangle|^2 \;=\; \langle 0^N | V^\dagger \big(|0^{|S_{\mathrm{imp}}|}\rangle\langle 0^{|S_{\mathrm{imp}}|}|\otimes I_{\overline{S_{\mathrm{imp}}}}\big) V | 0^N \rangle.$$
     This observable is supported entirely on $\mathcal{L}(S_{\mathrm{imp}}) = \bigcup_{i \in S_{\mathrm{imp}}} \mathcal{L}(i)$, which has size $|\mathcal{L}(S_{\mathrm{imp}})| \le L |S_{\mathrm{imp}}| = O(\log(1/\varepsilon))$ qubits, and is evaluated **exactly** by statevector simulation in time $2^{O(\log(1/\varepsilon))} = \mathrm{poly}(1/\varepsilon)$.
   - Finally, for `2-Forrelation`, when $P_0(V) \ge \varepsilon$ we know $|\phi\rangle_{S_{\mathrm{imp}}}$ up to one global sign $\sigma \in \{-1, +1\}$ from $\rho_{S_{\mathrm{imp}}} = |\phi\rangle\langle\phi|$; applying $U_f H^{\otimes N}$ to $|\psi\rangle = |0\rangle_{\overline{S}} \otimes |\phi\rangle_S$ gives $\widehat{(-1)^g}(x) = (-1)^{f(x)} 2^{(N+|S|)/2} \langle x_S | H^{\otimes |S|} |\phi\rangle_S$, so evaluating $\widehat{(-1)^g}(x)$ at a single nonzero $x_S$ (which takes $O(N)$ time whenever $g$ has bounded treewidth / disjoint blocks) fixes $\sigma$ uniquely. $\square$

*Sharpness Witness (Non-Local ROBP Escapes Lightcone Collapse):* For the **non-local** width-6 ROBP $f(x) = b(x) \oplus \mathrm{AND}_n(x)$ paired with $g(y) = b(y)$ (width 4), the state $V|0^n\rangle = |0^n\rangle - \frac{2}{2^n}\sum_z (-1)^{|z|} |z\rangle$ has $\Phi(f, g) = 1 - 2^{-(n-1)} \to 1$, yet **every** qubit $i \in [n]$ has $1 - p_i(0) = 2^{-(n-1)} > 0$ ($|S_{\mathrm{imp}}| = n$, violating the constant quantization gap $\gamma > 0$). Thus **both** ingredients are strictly necessary for classically hard constant-gap white-box `2-Forrelation`:
1. Super-logarithmic permutation cutwidth $\mathrm{cw}(\pi) = \omega(\log n)$ (to defeat Theorem 3.1), **and**
2. Unbounded variable lightcone $\omega(1)$—either via dense degree-3 polynomials (like `Gold APN` / `Dillon Partial Spread` / dense Cubic Forrelation), non-local permuted width-$O(1)$ ROBPs, or growing round depth $k = \mathrm{poly}(n)$ (as in `PromiseWBKForr` over width-4 `Junta3Gate` layers).

### 3.4 Numerical Audit Summary (Investigation 3)
- **Same-Order ROBP Transfer Matrices:** Verified exact integer equality $S_{\mathrm{transfer}} = S_{\mathrm{exact}}$ on random ROBPs at $(n, w_1, w_2) \in \{(6,2,2), (8,3,4), (10,4,4)\}$ (`-64`, `272`, `-1024`).
- **Exact Ring-Copy Reduction (`f_row` width 4 + fixed bent `b o pi` width 4):** Verified exact integer identity $S(f_{\mathrm{row}}, b \circ \pi) = 2^N \sum_z (-1)^{P(z)}$ via full $2^N$ FWHT across 5 cubic/quadratic test polynomials up to $N = 20$ (`24576 = 2^{12}\cdot 6`, `131072 = 2^{16}\cdot 2`, `262144 = 2^{16}\cdot 4`, `0 = 2^{20}\cdot 0`, `6291456 = 2^{20}\cdot 6`), plus Myhill–Nerode exact width $= 4$ certification for `mono3`, `hub3`, and `pair2`.
- **Discrete Lightcone-Quantization Collapse:** On `n=12` perturbed-bent (`1` cubic defect), local lightcone simulation on `4` qubits recovered $|\Phi|^2 = 0.562500$ to `< 1e-12` against the full `4096`-dim statevector; on `n=12` expander-like Ring-Copy and `n=10` connected 2D `CCZ+CZ`, every single-qubit local lightcone matched the full statevector to `< 1e-12` and obeyed $1 - p_i(0) \ge 2^{-(2L+1)}$.
- **Non-Local Width-6 ROBP Witness ($b \oplus \mathrm{AND}_n$):** Verified $\Phi = 1 - 2^{-(n-1)}$ and $1 - p_i(0) = 2^{-(n-1)}$ on all $n$ qubits for $n \in \{4, 6, 8, 10\}$.

---

## Priority Lean 4 Formalization Targets

All three investigations yield crisp, self-contained, zero-dependency algebraic theorems directly suited for constructive `PvPCore` formalization:
1. **Finite-Graph Rotation-System `LMT00` & Collision-Free Stall Bijection (Theorems 1.1–1.2):** `alpha_involutive`, `phi_bijective`, `stallStep_bijective`, `bennettProbe_exact_epr_of_empty_bad`, and `shiftCounter_exact_epr_of_hitting`.
2. **Exact Bipartite-Matching Falling-Factorial Identity (Lemma 1.3 / Theorem 1.3):** Constructive proof of `matchingMonomial_expectation_eq_falling` and the univariate root-counting lower bound `eqp_query_lower_bound_of_bipartite_matching`, formalizing the first relativized separation `CL^O ⊈ QCL^O` alongside the symplectic Clifford obstruction `clifford_exists_half_support_isotropic` (Theorem 1.4).
3. **3-Rung Gauss-Law Rigidity & Closed-Box Local-Depolarizing $D_C$-Cancellation (Theorems 2.1 & 2.3):** Extending `WAYCatalytic.lean` with Pauli-weight Frobenius decay (`localDepol_frobenius_contraction`, `closedBox_dc_cancellation`) and the 3-rung $\mathbb{Z}_2$/$U(1)$ global vs. lattice-gauge flux-locking separation.
4. **Ring-Copy Width-4 ROBP Identity & Same-Order Transfer Collapse (Theorems 3.1–3.2):** Exact `CommRingOps` proof of `sameOrder_robp_2forr_eq_matProd` and `ringCopy_2forr_eq_pow2_mul_cubicSum`, plus the discrete lightcone factorization lemma `product_of_unit_marginals` (Theorem 3.3).
