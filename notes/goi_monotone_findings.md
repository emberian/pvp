# Repaired FinGoI Monotones, Directional Oracles (`A` vs `A^T`), and Lean 4 Theorems

This report records exact algebraic proofs, Z3 `QF_LIA` exhaustive certificates, Lean 4.36.0 mechanized proofs, concrete Order-2 query-separation witnesses, directional oracle bounds, and empirical CEGIS monotone search results for Finitary Geometry of Interaction (`FinGoI`) over exact $\mathbb{Z}[1/\sqrt{2}]$ matrices (`DyadicMat`).

All executable implementations and verification tests live in `src/pvp_core/goi_monotone.py` and `tests/test_goi_monotone.py`.

---

## 1. Exact `FinGoI` Composition Associativity & Zero-Branching Closure

For a square $(d_{\mathrm{int}} + d_{\mathrm{ext}}) \times (d_{\mathrm{int}} + d_{\mathrm{ext}})$ block matrix $U = \begin{pmatrix} U_{11} & U_{12} \\ U_{21} & U_{22} \end{pmatrix}$ and internal operator $A \in M_{d_{\mathrm{int}}}(\mathbb{Z}[1/\sqrt{2}])$ with $M = U_{11} A$ nilpotent ($M^K = 0$), exact FinGoI execution is the Schur-complement Neumann series:
$$\mathrm{Ex}(U, A) = U_{22} + U_{21} A (I - U_{11} A)^{-1} U_{12} = U_{22} + \sum_{k=0}^{K-1} U_{21} A (U_{11} A)^k U_{12}.$$
Note that $\mathrm{Tr}(M^k) = 0$ identically for all $k \ge 1$ whenever $M$ is nilpotent; signed quantum interference lives in open boundary-to-boundary paths $U_{21} A M^k U_{12}$ or external trace closures $\mathrm{Tr}(B\,\mathrm{Ex}(U, A))$.

### 1.1 Composition Associativity (`Comp(U, V)` = Redheffer Star Product)

Let $W \in M_{d_w}(R)$, $V \in M_{d_w + d_v}(R)$ wrap $W$ on its $d_w$ internal port, and $U \in M_{d_v + d_u}(R)$ wrap $\mathrm{Ex}(V, W)$ on its $d_v$ internal port. Eliminating the intermediate signals $(x_v, y_v)$ yields the **Redheffer star product** $C = \mathrm{Comp}(U, V) \in M_{d_w + d_u}(R)$ (`comp_goi_dyadic`):
With $R_{UV} = (I_{d_v} - U_{11} V_{22})^{-1}$ and $\tilde{R}_{VU} = (I_{d_v} - V_{22} U_{11})^{-1}$:
$$\mathrm{Comp}(U, V) = \begin{pmatrix}
V_{11} + V_{12} R_{UV} U_{11} V_{21} & V_{12} R_{UV} U_{12} \\
U_{21} \tilde{R}_{VU} V_{21} & U_{22} + U_{21} V_{22} R_{UV} U_{12}
\end{pmatrix}.$$

**Reduction to Single Execution (`comp_goi_via_exec`)**: $\mathrm{Comp}(U, V)$ is itself a single GoI execution $\mathrm{Ex}(M_{UV}, S_{\mathrm{swap}})$ where $M_{UV}$ is a block permutation of $U \oplus V$ acting on $(y_v, x_v, y_w, x_u)$ and $S_{\mathrm{swap}} = \begin{pmatrix} 0 & I_{d_v} \\ I_{d_v} & 0 \end{pmatrix}$ satisfies $(M_{11} S_{\mathrm{swap}})^2 = (U_{11} V_{22}) \oplus (V_{22} U_{11})$. Consequently, orthogonality and `{0, 1}` sub-permutation closure of $\mathrm{Comp}(U, V)$ follow immediately from the corresponding closure theorems for $\mathrm{Ex}$.

**Theorem 1.1 (Exact Associativity & Interference-Cancellation Obstruction)**:
1. **Ring-level associativity over $\mathbb{Z}[1/\sqrt{2}]$**: Whenever $V_{11} W$, $U_{11} V_{22}$, $U_{11}\mathrm{Ex}(V, W)$, and $C_{11} W$ are nilpotent (guaranteed automatically for any DAG-staged/causally ordered circuit, or for any nonnegative/`{0,1}` matrices where $V_{11} W$ and $U_{11}\mathrm{Ex}(V, W)$ are nilpotent),
   $$\mathrm{Ex}(U, \mathrm{Ex}(V, W)) = \mathrm{Ex}(\mathrm{Comp}(U, V), W).$$
2. **Non-redundancy of nilpotency of $U_{11} V_{22}$ over $\mathbb{Z}[1/\sqrt{2}]$** (`build_interference_cancellation_witness`): For signed/orthogonal dyadic matrices, nilpotency of $V_{11} W$ and $U_{11}\mathrm{Ex}(V, W)$ does **not** imply nilpotency of $U_{11} V_{22}$! Take $d_w = 1, d_v = 2, d_u = 2$:
   $$W = (1), \quad V = \begin{pmatrix} 0 & \frac{1}{\sqrt{2}} & \frac{1}{\sqrt{2}} \\ \frac{1}{\sqrt{2}} & -\frac{1}{2} & \frac{1}{2} \\ \frac{1}{\sqrt{2}} & \frac{1}{2} & -\frac{1}{2} \end{pmatrix} \in O(3), \quad U = P_{[0, 2, 1, 3]} \in S_4.$$
   Here $V_{11} W = 0$, $\mathrm{Ex}(V, W) = X$, $(U_{11} \mathrm{Ex}(V, W))^2 = 0$, and $\mathrm{Ex}(U, \mathrm{Ex}(V, W)) = I_2$. Yet $U_{11} V_{22} = \begin{pmatrix} -1/2 & 1/2 \\ 0 & 0 \end{pmatrix}$ has eigenvalue $-1/2 \ne 0$, so $\det(I - U_{11} V_{22}) = 3/2$ and $\mathrm{Comp}_{\mathbb{R}}(U, V) \in O(3)$ has $C_{11} = \frac{1}{3} \notin \mathbb{Z}[1/\sqrt{2}]$.
3. **Field-level associativity for contractions**: For any contractions $\|U\|_{\mathrm{op}}, \|V\|_{\mathrm{op}} \le 1$, any modulus-1 eigenvector $U_{11} V_{22} v = \lambda v$ ($|\lambda| = 1$) forces $V_{12} v = 0$ and thus $U_{11}\mathrm{Ex}(V, W) v = \lambda v$. Hence nilpotency of $V_{11} W$ and $U_{11}\mathrm{Ex}(V, W)$ always guarantees invertibility of $I - U_{11} V_{22}$ over $\mathbb{Q}(\sqrt{2})$ and $\mathbb{R}$, so $\mathrm{Ex}_{\mathbb{R}}(\mathrm{Comp}_{\mathbb{R}}(U, V), W) = \mathrm{Ex}(U, \mathrm{Ex}(V, W))$ unconditionally (verified on the witness above).

### 1.2 The Zero-Branching Theorem (`{0, 1}` Sub-Permutation Closure)

**Theorem 1.2 (Zero-Branching / Classical MASA Sub-Permutation Closure)**:
Let $U \in \{0, 1\}^{(d_{\mathrm{int}} + d_{\mathrm{ext}}) \times (d_{\mathrm{int}} + d_{\mathrm{ext}})}$ and $A \in \{0, 1\}^{d_{\mathrm{int}} \times d_{\mathrm{int}}}$ be `{0, 1}` sub-permutations (`is_classical_subperm()`: entries in `{0, 1}`, at most one `1` per row and per column). Then:
1. For **every** truncation $K \in \mathbb{N}$ (and in particular whenever $U_{11} A$ is nilpotent), $\mathrm{Ex}_K(U, A) = U_{22} + \sum_{k=0}^{K-1} U_{21} A (U_{11} A)^k U_{12}$ is a **`{0, 1}` sub-permutation**.
2. Moreover, even without assuming $U_{11} A$ is nilpotent, every connected component of the functional graph of the partial injection $U_{11} A$ is either a finite path or an isolated cycle unreachable from $U_{12}$ and unable to exit via $U_{21}$, so $U_{21} A (U_{11} A)^k U_{12} = 0$ for all $k \ge d_{\mathrm{int}}$.
3. If $U$ and $A$ are **full permutations** (bijections) with $U_{11} A$ nilpotent, then $\mathrm{Ex}(U, A)$ is a **full permutation**.
4. **Signed extension**: If $U$ and $A$ are **signed sub-permutations** with entries in $\{-1, 0, +1\}$ (the normalizer of the diagonal MASA, generated by $\{X, Z, \mathrm{CNOT}, \mathrm{CZ}, \mathrm{Toffoli}, \mathrm{CCZ}\}$), then $\mathrm{Ex}(U, A)$ is again a signed sub-permutation with $\| \mathrm{Ex}(U, A) \|_{\infty \to \infty} \le 1$ and $\mathrm{sde} = 0$.

**Proof (Disjoint Domains + Exact Transpose Duality)**:
Let $T_{-1} = U_{22}$ and $T_k = U_{21} A (U_{11} A)^k U_{12}$ for $k \ge 0$. Each $T_k$ is a product of sub-permutations, hence a sub-permutation.
- *Column uniqueness & `{0,1}` entries*: Column sums $\le 1$ of $U$ imply $\mathrm{dom}(U_{12}) \cap \mathrm{dom}(U_{22}) = \emptyset$ and $\mathrm{dom}(U_{11}) \cap \mathrm{dom}(U_{21}) = \emptyset$. If column $j \in \mathrm{dom}(T_{-1})$, then $U_{12} e_j = 0$, so $T_k e_j = 0$ for all $k \ge 0$. If column $j \in \mathrm{dom}(T_m)$ with $m \ge 0$, then $v_m = A (U_{11} A)^m U_{12} e_j = e_{s_m}$ with $s_m \in \mathrm{dom}(U_{21})$, hence $s_m \notin \mathrm{dom}(U_{11})$, so $U_{11} e_{s_m} = 0$ and $v_n = 0$ (thus $T_n e_j = 0$) for all $n > m$. Hence for each column $j$, at most one term $T_k$ ($k \ge -1$) has a nonzero entry in column $j$, establishing entries $\in \{0, 1\}$ and column sums $\le 1$.
- *Row uniqueness*: Observe exact transpose duality $\mathrm{Ex}_K(U, A)^T = \mathrm{Ex}_K(U^T, A^T)$ (since $(A^T U_{11}^T)^k A^T = A^T (U_{11}^T A^T)^k$). Applying the column property to the sub-permutations $(U^T, A^T)$ yields row sums $\le 1$ for $\mathrm{Ex}_K(U, A)$. $\blacksquare$

**Formal & Automated Certificates**:
- **Lean 4.36.0** (Section 4): Proved for **all** $(d_{\mathrm{int}}, d_{\mathrm{ext}}, K : \mathbb{N})$ (`execGoINat_isSubPerm` in `lean/PvPCore/FinGoI.lean`, axioms `[propext, Quot.sound]`).
- **Z3 `QF_LIA` exhaustive proofs** (`z3_prove_zero_branching`, `z3_prove_signed_subperm_closure`): Certified `UNSAT` (zero counterexamples across all matrices with exact unbounded integer arithmetic) for:
  - `{0, 1}` sub-permutations & full permutations: $(d_{\mathrm{int}}, d_{\mathrm{ext}}) \in \{(1, 2), (2, 2), (3, 2), (3, 3)\}$.
  - `{-1, 0, +1}` signed sub-permutations: $(d_{\mathrm{int}}, d_{\mathrm{ext}}) \in \{(2, 2), (3, 2)\}$.

---

## 2. Order-2 Conduct Separation & Directional Oracles (`A` vs `A^T`)

### 2A. Quantum Orthogonal `DyadicMat` vs Classical MASA on Forrelation & Deutsch-Jozsa

To make the quantum-vs-classical comparison completely apples-to-apples, both quantum orthogonal `DyadicMat` conducts $U$ and classical `{0, 1}` sub-permutation conducts $C$ interact with the **exact same unified `{0, 1}` reversible bit-flip oracle** $O_f |x, b\rangle = |x, b \oplus f(x)\rangle$ (and for two-function Forrelation, $O_{f, g} = O_f \oplus O_g$ on $|c, x, b\rangle$).

#### Essential Stratification Discovery (Copy Multiplicity $k$ vs Query Depth $q$)
Counting oracle copies $k$ in $O_f \otimes I_k$ **without** bounding the internal feedback nilpotency index $q$ (query depth, $(C_{11} (O_f \otimes I_m))^q = 0$) does NOT bound classical query complexity:
- **Counterexample** (`build_unstratified_parity_conduct`): A classical `{0, 1}` permutation conduct $C$ wrapping a **single copy** ($k = 1$) of $O_f$ (internal dim $2^{n+1}$, external dim $2$) loops $(x, b) \mapsto (x + 1, b)$ for $0 \le x < 2^n - 1$, computing full $2^n$-bit Parity $\bigoplus_{x \in \{0,1\}^n} f(x)$ with exact nilpotency depth $q = 2^n$.
- **Stratified Collapse Theorem**: For any classical `{0, 1}` sub-permutation conduct $C$ of **query depth $\le q$** ($(C_{11} (O_{f, g} \otimes I_m))^q = 0$, with **arbitrary** `!`-multiplexing multiplicity $m$ and **arbitrary** external/catalytic ancilla width $d_{\mathrm{ext}}$), Theorem 1.2 (Zero-Branching) guarantees that every column of $\mathrm{Ex}(C, O_{f,g} \otimes I_m)$ traces a single deterministic trajectory crossing $O_{f,g}$ at most $q$ times, i.e., a **deterministic $q$-query decision tree**. Averaging over any mixed/catalytic/DQC1 input yields a **randomized adaptive $q$-query decision tree**.

#### Concrete Finite & Asymptotic Separations

| Task | Quantum FinGoI Conduct (`DyadicMat`) | Exact Classical MASA Bound (Randomized Adaptive $q$-Query) |
| :--- | :--- | :--- |
| **$n=2$ Bent-Dual Forrelation** (8 YES $\Phi=+1$ vs 8 NO $\Phi=-1$) | **$q = 1$** (`build_1query_forrelation_conduct(2)`): exact $\langle Z_0 \rangle = \pm 1$, **`prob_gap = 1.000`** (error 0) | $q=1$: `0.000`; $q=2$: **`0.500`** ($= 2^{-n/2} < 2/3$); $q=3$: `1.000`. Needs **$q \ge 3$** for gap $\ge 2/3$. Direct Z3 check: $k=1$ copy of $O_{f,g}$ (`d_ext=2`) is `UNSAT` even at $q \le 3$! |
| **$n=2$ Self-Forrelation** (self-dual vs anti-self-dual bent) | **$q = 2$** (`build_2query_self_forrelation_conduct(2)`): exact amplitude $\Phi(f, f) = \pm 1$, error 0 | $q=1$: `0.000`; $q=2$: `1.000` (on $n=2$ single-function subset) |
| **$n=3$ High-Forrelation** (128 YES vs 128 NO, $\Phi = \pm 1/\sqrt{2}$; max $\Phi = 5\sqrt{2}/8 \approx 0.8839$ at $f = \mathrm{AND}_3$) | **$q = 1$** (`build_1query_forrelation_conduct(3)`): exact `Dyadic(0, 5, 3)` $= 5\sqrt{2}/8 \approx 0.8839 > 2/3$ | On 128-vs-128 zero-free subset: $q=1$: `0.000`; $q=2$: `0.3125`; $q=3$: **`0.6250 < 2/3`**; $q=4$: `0.8750`. Needs **$q \ge 4$** for gap $\ge 2/3$. |
| **$n=4$ Bent-Dual Forrelation** (ALL 896 YES $\Phi=+1$ vs 896 NO $\Phi=-1$) | **$q = 1$**: exact $\langle Z_0 \rangle = \pm 1$, **`prob_gap = 1.000`** (error 0) | $q=1$: `0.000`; $q=2$: **`0.250`** ($= 2^{-n/2}$); $q=3$: **`0.500 < 2/3`**; $q=4$: `0.7143` ($5/7$). Needs **$q \ge 4$** for gap $\ge 2/3$. |
| **General Even $n = 2m$ Bent-Dual** (all bent $f$) | **$q = 1$**: exact `prob_gap = 1.000` | Exact affine-invariance proof: $q=1 \implies \text{gap} = 0$; $q=2 \implies \text{gap} = \mathbf{2^{-n/2}}$ identically! |
| **General $n$-Qubit 2-Forrelation** ($N = 2^n$, Aaronson-Ambainis promise: YES $\Phi \ge 3/5$, NO $\lvert\Phi\rvert \le 1/100$) | **$q = 1$** per run (exact `DyadicMat` conduct `U_Forr`); $O(1)$ repetitions reach error $\le 1/3$ | **$q = \Omega(2^{n/2} / n)$** randomized classical queries (Aaronson-Ambainis STOC 2015) |
| **General $n$-Qubit Deutsch-Jozsa** (constant vs balanced, zero-error) | **$q = 1$** (`build_1query_deutsch_jozsa_conduct(n)`): exact $\pm 1$ vs $0$ | **$q = 2^{n-1} + 1$** deterministic classical queries ($n=2: 3$; $n=3: 5$) |

**Exact 2-Query Affine-Invariance Identity for Bent-Dual Forrelation**:
Because $\mathrm{Bent}_{2m}$ is closed under adding any affine function $f(z) \mapsto f(z) \oplus a \cdot z \oplus c$, we have $\mathbb{E}_{f \in \mathrm{Bent}_{2m}}[s_f(x) s_f(z)] = \delta_{xz}$, hence:
$$\mathbb{E}_{f \in \mathrm{Bent}_{2m}}\!\left[s_f(x)\, s_{\tilde{f}}(y)\right] = 2^{-m} \sum_z (-1)^{y \cdot z}\, \mathbb{E}[s_f(x) s_f(z)] = 2^{-m} (-1)^{x \cdot y} = 2^{-n/2} (-1)^{x \cdot y}.$$
This matches our exact DP enumeration for $n=2$ (`0.500`) and $n=4$ (`0.250`, 224/896) to machine precision.

---

### 2B. Forward-Only `A (x) I_k` vs Transpose-Enabled `A (+) A^T` (Directional Oracles)

Given an unknown orthogonal oracle $A \in O(d)$ and a fixed known orthogonal involution $B \in O(d)$, the **2-query Reflective Echo** $E_B(A) = A^T B A$ is realized identically by the exact orthogonal `DyadicMat` conduct `build_reflective_echo_conduct(B)` wrapping $A \oplus A^T$:
$$U_{\mathrm{echo}} = \begin{pmatrix} 0 & 0 & I_d \\ B & 0 & 0 \\ 0 & I_d & 0 \end{pmatrix}, \qquad (U_{11}(A \oplus A^T))^2 = 0, \qquad \mathrm{Ex}(U_{\mathrm{echo}}, A \oplus A^T) = A^T B A.$$

We establish **two complementary obstructions** separating $A \oplus A^T$ ($k = 2$) from forward-only $A \otimes I_m$:

#### Obstruction 1: Haar-Averaged Linear-Overlap Bound over $O(d)$

The quantity bounded here is the Haar-averaged linear overlap $\frac{1}{d}\mathbb{E}_{A}[\mathrm{Tr}(\mathrm{target}(A)^T \mathrm{Ex}(U, A \otimes I_m))]$, not a worst-case fidelity: a conduct can match the target well on some $A$ while the average stays small. The 4th-moment formula below was checked against Haar-$O(d)$ Monte Carlo at $d = 4, 6$.
1. **1-Query Transposition ($A \mapsto A^T$)**: Using $\mathbb{E}_{A \in O(d)}[A_{ij} A_{kl}] = \frac{1}{d}\delta_{ik}\delta_{jl}$ (which holds identically on the finite exact dyadic hyperoctahedral group $B_d = \{\pm 1\}^d \rtimes S_d$), every 1-query forward-only contractive FinGoI conduct $\mathrm{Ex}(U, A \otimes I_m) = U_{22} + \sum_{r=1}^m L_r A R_r$ satisfies:
   $$\frac{1}{d}\mathbb{E}_{A \in O(d)}\!\left[\mathrm{Tr}\bigl(A \cdot \mathrm{Ex}(U, A \otimes I_m)\bigr)\right] = \frac{1}{d^2}\sum_{r=1}^m \mathrm{Tr}(L_r^T R_r) \le \frac{1}{d^2}\sqrt{d}\sqrt{d} = \frac{1}{d}.$$
2. **2-Query Reflective Echo ($A \mapsto A^T B A$)** for any symmetric traceless orthogonal $B \in O(d)$ ($\mathrm{Tr}(B) = 0, B = B^T, B^2 = I$):
   For any 2-query forward-only contractive FinGoI conduct $\mathrm{Ex}(U, A \otimes I_m) = U_{22} + \sum_r L'_r A R'_r + \sum_{r, s=1}^m L_r A M_{rs} A R_s$ (with arbitrary multiplicity $m \ge 1$ and contractions $\|\mathcal{L}\|_{\mathrm{op}}, \|M\|_{\mathrm{op}}, \|\mathcal{R}\|_{\mathrm{op}} \le 1$):
   - Degree-0 and degree-1 terms vanish identically by $\mathrm{Tr}(B) = 0$ and $A \mapsto -A$ parity symmetry.
   - Exact $O(d)$ 4th-moment Weingarten evaluation reduces the 9 index pairings to 3 surviving contractions (`weingarten_echo_fidelity_exact`):
     $$\frac{1}{d}\mathbb{E}_{O(d)}\!\left[\mathrm{Tr}\bigl((A^T B A)^T \mathrm{Ex}(U, A \otimes I_m)\bigr)\right] = \frac{1}{d(d-1)(d+2)}\sum_{r,s=1}^m \Bigl[\mathrm{Tr}(R_s)\mathrm{Tr}(L_r B M_{rs}^T) + \mathrm{Tr}(R_s^T L_r B M_{rs}^T) - \frac{2}{d}\mathrm{Tr}(R_s^T M_{rs} B L_r^T)\Bigr].$$
   - Using $\|\vec{e}\|_2 \le d$ (where $e_s = \mathrm{Tr}(R_s)$), $\|\mathcal{L}\|_F, \|\mathcal{R}\|_F \le \sqrt{d}$, and the $m$-independent partial-transpose operator-norm bound $\|\widetilde{M}\|_{\mathrm{op}} \le d \|M\|_{\mathrm{op}} \le d$, each of the three sums has magnitude $\le d^2$, yielding the **$m$-independent bound** (`weingarten_echo_upper_bound`):
     $$\left|\frac{1}{d}\mathbb{E}_{A \in O(d)}\!\left[\mathrm{Tr}\bigl((A^T B A)^T \mathrm{Ex}(U, A \otimes I_m)\bigr)\right]\right| \le \frac{2(d + 1)}{(d - 1)(d + 2)} = O\!\left(\frac{1}{d}\right).$$
   - Concrete values: $d = 4 \implies \le \frac{5}{9} \approx 0.5556 < 2/3$; $d = 8 \implies \le \frac{9}{35} \approx 0.2571$; $d = 16 \implies \le \frac{17}{135} \approx 0.1259$ (vs exact **`1.000`** with $A \oplus A^T$).
   - **Tightness within a factor of 2**: Both the 1-copy conduct $A B A$ and the Choi-Jamiolkowski teleportation protocol `eval_cj_forward_echo` ($\mathrm{Ex}(U_{\mathrm{CJ}}, A \otimes I_{2d^2}) = \frac{1}{d} A^T B A$) achieve normalized fidelity **exactly $1/d$**.

#### Obstruction 2: Full Born-Rule Decision Separation (Reflective-Echo Sibling Parity)

The $\Omega(\sqrt{d})$ bound below is the standard BBBV hybrid argument (folklore for permutation-inversion-type tasks), applied to this task.
Because Born measurement $|\langle y | \mathrm{Ex}(U, A) | x \rangle|^2$ already puts $A^T$ on the bra side, single matrix elements $\langle x | A^T B A | y \rangle$ are measurable in 1 forward query. To defeat **all** forward-only quantum algorithms (including arbitrary Born-rule measurements and ancillas), define the **Sibling-Parity Task** on $A \in S_d \subset O(d)$ (even $d = 2^n \ge 4$) with fixed LSB-flip $B = I_{d/2} \otimes X$:
- Let $x^* = (A^T B A)(0) = A^{-1}(A(0) \oplus 1)$, promised $x^* \in \{2, \dots, d - 1\}$ (balanced: $(d-2)/2$ even vs $(d-2)/2$ odd). Decide whether $x^*$ is even (YES) or odd (NO).
- **With $A \oplus A^T$ ($k = 2$ queries)**: $\mathrm{Ex}(U_{\mathrm{echo}}, A \oplus A^T) |0\rangle = |x^*\rangle$ decides the parity with **exact probability $1.0$** (`gap = 1.0`, error $0$).
- **With forward-only $A \otimes I_m$ ($k$ queries)**: Pairing each YES permutation $A$ with $A' = A \circ (x^*, x_{\mathrm{odd}})$ changes $A$ on only 2 indices; the BBBV hybrid lemma gives (`bbbv_sibling_parity_upper_bound`):
  $$\Delta p \le 2 k \sqrt{\frac{2}{d - 2}} \implies k = \Omega(\sqrt{d}) \text{ forward queries required}$$
  (e.g., for $d = 128, k = 2$: $\Delta p \le 0.504 < 2/3$; exact 1-query permutation enumeration at $d = 6$ gives max trace distance $\le 0.500 < 2/3$).
- **With transpose-only $A^T \otimes I_m$**: Finding $y_0 = (A^T)^{-1}(0) = A(0)$ symmetrically requires $k = \Omega(\sqrt{d})$ queries. Thus the task **genuinely requires both $A$ and $A^T$**.

---

## 3. Automated CEGIS Monotone Search & $\pm 1/6$ Robustness

**Every surviving candidate scores Clifford $H^{\otimes n}$ maximally.** $H^{\otimes n}$ is classically simulable (Gottesman–Knill), yet it attains the largest `l1_row_norm` ($2^{n/2}$) and `subperm_frob_dist` / `signed_subperm_frob_dist` ($1$) values in the table. These functionals measure distance from the classical MASA normalizer (signed permutations), not quantum computational hardness, and none of them separates `P` from `PromiseBQP`.

We evaluate 10 candidate functionals across a randomized classical MASA suite (`X^n`, `{Toffoli, CNOT, X}` circuits, Bennett compute-copy-uncompute, `!`-multiplexing $C \otimes I_2$, and nilpotent GoI executions $\mathrm{Ex}(C, A)$) and adversarial $\pm 1/6$ operator-norm perturbations of $H^{\otimes 4}$ and executed 1-query Forrelation $\mathrm{Ex}(U_{\mathrm{Forr}}, O_{f,g})$ (`run_cegis_monotone_search(seed=2026)`):

| Candidate Functional | CEGIS Verdict | Classical Max (Witness) | Exact $H^{\otimes 4}$ | $\pm 1/6$ Perturbed $H^{\otimes 4}$ Min | $\pm 1/6$ Perturbed Forrelation ($n=3$) Min |
| :--- | :--- | :---: | :---: | :---: | :---: |
| `hamming_lipschitz` ($\|[D_{\mathrm{Ham}}, M]\|_{\mathrm{op}}$) | **FALSIFIED (CLASSICAL)** | `4.0000` (`X^4`) | `2.8284` | `2.3570` | `2.6198` |
| `off_diag_l1` ($\frac{1}{N}\sum_{i\ne j} |M_{ij}|$) | **FALSIFIED (CLASSICAL)** | `1.0000` (`X^2`) | `3.7500` | `3.1250` | `2.4966` |
| `nuclear_norm_normalized` ($\frac{1}{N}\|M\|_*$) | **FALSIFIED (NO SEP.)** | `1.0000` (`X^2`) | `1.0000` | `0.8333` | `0.8333` |
| `gamma2_norm` ($\gamma_2(M)$) | **FALSIFIED (NO SEP.)** | `1.0000` (`X^2`) | `1.0000` | `0.8333` | `0.8333` |
| `dyadic_sde` ($\mathrm{sde}(M)$) | **FALSIFIED (NOISE)** | `0.0000` (all) | `4.0000` | `0.0000` (discontinuous) | `0.0000` |
| **`l1_row_norm`** ($\|M\|_{\infty \to \infty}$) | **SURVIVED (empirical)** | **`1.0000`** | **`4.0000`** | **`3.3333`** ($\ge \frac{5}{6}\cdot 4$) | **`2.8957`** |
| **`avg_l1_norm`** ($\frac{1}{N}\sum_{i,j} |M_{ij}|$) | **SURVIVED (empirical)** | **`1.0000`** | **`4.0000`** | **`3.3333`** ($\ge \frac{5}{6}\cdot 4$) | **`2.7916`** |
| **`subperm_frob_dist`** ($d_F(M, \mathcal{C}_N)$) | **SURVIVED (empirical)** | **`0.0000`** | **`1.0000`** | **`0.8333`** ($\ge 5/6$) | **`0.8139`** |
| **`signed_subperm_frob_dist`** ($d_F(M, \mathcal{B}_N)$) | **SURVIVED (empirical)** | **`0.0000`** | **`1.0000`** | **`0.8333`** ($\ge 5/6$) | **`0.7940`** |
| **`subperm_trace_dist_lb`** ($d_{\mathrm{tr}}(M, \mathcal{C}_N)$) | **SURVIVED (empirical)** | **`0.0000`** | **`0.7500`** | **`0.5833`** ($\ge \frac{5}{6} - \frac{1}{4}$) | **`0.3295`** |

### Key Analytical Proofs for Falsifications and Survivors

1. **Why nuclear norm & $\gamma_2$ fail identically on all of $O(N)$**: For every $U \in O(N)$, singular values are all $1$ and row $\ell_2$-norms are all $1$, so by dual/primal bounds:
   $$1 = \frac{1}{N}\|U\|_* \le \gamma_2(U) \le \|U\|_{2 \to \infty}\|I\|_{1 \to 2} = 1 \implies \gamma_2(U) = 1 \text{ identically on } O(N).$$
   Because classicality is defined by the computational MASA $D_N$, any valid monotone must break $O(N)$-invariance while preserving $\mathcal{B}_N$-invariance (the signed-permutation normalizer of $D_N$).
2. **Why `dyadic_sde` fails**: $I_2 + 2^{-30} E_{00}$ has operator-norm distance $9.31 \times 10^{-10}$ from $I_2$, yet $\mathrm{sde}$ jumps discontinuously from $0$ to $60$.
3. **Exact $\pm \varepsilon$ Robustness of Surviving Monotones on $H^{\otimes n}$ ($N = 2^n$)**:
   - **Operator-norm / Frobenius robustness of $\ell_1$**: For $\|M - H^{\otimes n}\|_{\mathrm{op}} \le \varepsilon$, pairing each row $i$ with $u_i = \mathrm{sgn}(H^{\otimes n}_{i,:}) \in \{\pm 1\}^N$ ($\|u_i\|_2 = \sqrt{N}$) gives
     $$\|M_{i,:}\|_1 \ge \langle e_i, H^{\otimes n} u_i \rangle - \|M - H^{\otimes n}\|_{\mathrm{op}} \|u_i\|_2 \ge (1 - \varepsilon)\sqrt{N} = \tfrac{5}{6}\, 2^{n/2}.$$
     The same bound $(1 - \varepsilon)\sqrt{N}$ holds for $\bar{\ell}_1(M)$ even under normalized Frobenius error $\frac{1}{\sqrt{N}}\|M - H^{\otimes n}\|_F \le \varepsilon$.
   - **Phases-forgotten TV-distance robustness**: If row $i$ of an orthogonal $M$ satisfies $\mathrm{TV}(|M_{i,:}|^2, \mathrm{Unif}_N) \le \varepsilon$, setting $q_j = \min(M_{ij}^2, 1/N)$ yields $\|M_{i,:}\|_1 \ge \sum_j \sqrt{q_j} \ge \sqrt{N}\sum_j q_j \ge (1 - \varepsilon)\sqrt{N}$.
   - **Distance-to-$\mathcal{C}_N$ / $\mathcal{B}_N$**: Exact computation via Hungarian `linear_sum_assignment` on cost $\min(0, 1 - 2 M_{ij})$ (or $1 - 2|M_{ij}|$) gives $d_F(H^{\otimes n}, \mathcal{B}_N) = 1$ for all $n \ge 2$ and $d_{\mathrm{tr}}(H^{\otimes n}, \mathcal{C}_N) \ge 1 - 2^{-n/2}$. By the triangle inequality, both are 1-Lipschitz, staying $\ge 5/6$ and $\ge \frac{5}{6} - 2^{-n/2}$ under $\pm 1/6$ perturbations.

### The Three-Tier Approximation Hierarchy (Single-Input Lookup vs Full-Matrix vs Order-2 Conduct)

CEGIS also caught a striking concrete instance of why single-input / fixed-oracle evaluation cannot directly support a matrix monotone:
- **Tier 1 (Single-Input Evaluation $\langle 0^n | U | 0^n \rangle$ and Fixed-Oracle Collapse)**: For a fixed $n=2$ bent function $f(x_1, x_2) = x_1 x_2$, the executed 2-query Self-Forrelation matrix $M_{\mathrm{Forr}}(f, f) = H^{\otimes 2} D_f H^{\otimes 2} D_f H^{\otimes 2} = \mathrm{SWAP}\cdot\mathrm{CZ}$ is a **signed permutation** with `l1_row_norm == 1` and `d_F_signed == 0`! Moreover, for any single Boolean decision output on $|0^n\rangle$, a 1-gate classical lookup ($I$ or $X_0$) matches $\langle 0 | U | 0^n \rangle$ with overlap $1$.
- **Tier 2 (First-Order Full-Matrix Conduct Approximation $\|M - U\|_{\mathrm{op}} \le 1/6$)**: Across all $2^n$ computational inputs simultaneously, coherent unitaries like $H^{\otimes n}$ (and the unexecuted 1-query Forrelation conduct $U_{\mathrm{Forr}}$ itself, which has `l1_row_norm` $= 2^{(n+2)/2}$ and `d_F_signed == 1`) are exponentially/constantly separated from $\mathcal{C}_N$ and $\mathcal{B}_N$ under $\pm 1/6$ noise. However, a cleanly Bennett-uncomputed `PromiseBQP` decision unitary $U_{\mathrm{clean}} |x, 0\rangle = |x, L(x)\rangle$ has an end-to-end matrix inside $\mathcal{C}_{2^n}$ (polynomial quantum circuit size vs possibly exponential classical circuit size), so a first-order monotone on the *final* uncomputed matrix alone does not separate `P` from `PromiseBQP`.
- **Tier 3 (Order-2 Conduct Monotone $\Phi^{(2)}_{\mathcal{A}}(U) = \sup_{A \in \mathcal{A}} \Phi(\mathrm{Ex}(U, A))$ & Query-Stratified Separation)**: Evaluating over an oracle family $\mathcal{A} \subseteq \mathcal{C}_{d_{\mathrm{int}}}$ binds Investigations 1, 2, and 3 together: by Theorem 1.2 (Zero-Branching), every classical MASA conduct $C$ satisfies $\mathrm{l1\_row}^{(2)}_{\mathcal{A}}(C) \le 1$ and $d_F^{(2)}(C) = 0$ and collapses to a $q$-query randomized decision tree, whereas quantum conducts ($U_{\mathrm{Forr}}$, $U_{\mathrm{SF}}$) maintain $\Phi^{(2)}_{\mathcal{A}}(U) \ge 2^{n/2}$ (robust under $\pm 1/6$ noise) and achieve the Aaronson–Ambainis $q = 1$ vs $\Omega(2^{n/2}/n)$ query separation on 1-bit decision outputs. The large $\Phi^{(2)}$ value is shared by Clifford conducts such as $H^{\otimes n}$, so it is the query bound, not the monotone, that carries the separation.

---

## 4. Verified Lean 4.36.0 Proof & Blueprint Signatures

The Zero-Branching Theorem was compiled in Lean 4.36.0 with axioms `[propext, Quot.sound]` (no Mathlib dependency); the standalone sketch below calls it `subperm_execGoI`, and in `lean/PvPCore/FinGoI.lean` it is `execGoINat_isSubPerm` (all dimensions), which is the module's genuine general content. The same module's `classical_subperm_1q_blind_to_sign_oracles` and `no_classical_subperm_separates_I2_vs_Z_1q` show that diagonal $\pm 1$ phase oracles are invisible to sub-permutation GoI. That is not a classical-vs-quantum separation: a classical machine given the standard bit-flip oracle separates $I_2$ from $Z$ with one query. The blueprint signatures for the Mathlib-backed analytic theorems follow.

```lean
namespace FinGoI

abbrev Mat (R : Type) (m n : Nat) := Fin m → Fin n → R

def Mat.zero (m n : Nat) : Mat Int m n := fun _ _ => 0
def Mat.id (n : Nat) : Mat Int n n := fun i j => if i = j then 1 else 0
def Mat.add {m n : Nat} (X Y : Mat Int m n) : Mat Int m n := fun i j => X i j + Y i j
def Mat.transpose {m n : Nat} (X : Mat Int m n) : Mat Int n m := fun i j => X j i

def finSum {n : Nat} (f : Fin n → Int) : Int :=
  match n with
  | 0 => 0
  | k + 1 => finSum (fun i : Fin k => f i.castSucc) + f (Fin.last k)

def Mat.mul {m p n : Nat} (X : Mat Int m p) (Y : Mat Int p n) : Mat Int m n :=
  fun i j => finSum (fun k => X i k * Y k j)

def Mat.pow {n : Nat} (M : Mat Int n n) : Nat → Mat Int n n
  | 0 => Mat.id n
  | k + 1 => Mat.mul (Mat.pow M k) M

def inlFin {dInt dExt : Nat} (i : Fin dInt) : Fin (dInt + dExt) :=
  ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right dInt dExt)⟩

def inrFin {dInt dExt : Nat} (i : Fin dExt) : Fin (dInt + dExt) :=
  ⟨dInt + i.val, Nat.add_lt_add_left i.isLt dInt⟩

def blk11 {dInt dExt : Nat} (U : Mat Int (dInt + dExt) (dInt + dExt)) : Mat Int dInt dInt :=
  fun i j => U (inlFin i) (inlFin j)
def blk12 {dInt dExt : Nat} (U : Mat Int (dInt + dExt) (dInt + dExt)) : Mat Int dInt dExt :=
  fun i j => U (inlFin i) (inrFin j)
def blk21 {dInt dExt : Nat} (U : Mat Int (dInt + dExt) (dInt + dExt)) : Mat Int dExt dInt :=
  fun i j => U (inrFin i) (inlFin j)
def blk22 {dInt dExt : Nat} (U : Mat Int (dInt + dExt) (dInt + dExt)) : Mat Int dExt dExt :=
  fun i j => U (inrFin i) (inrFin j)

def goiLoopSum {dInt dExt : Nat} (U : Mat Int (dInt + dExt) (dInt + dExt))
    (A : Mat Int dInt dInt) : Nat → Mat Int dExt dExt
  | 0 => Mat.zero dExt dExt
  | k + 1 =>
    let term := Mat.mul (blk21 U) (Mat.mul A (Mat.mul (Mat.pow (Mat.mul (blk11 U) A) k) (blk12 U)))
    Mat.add (goiLoopSum U A k) term

def execGoI {dInt dExt : Nat} (U : Mat Int (dInt + dExt) (dInt + dExt))
    (A : Mat Int dInt dInt) (K : Nat) : Mat Int dExt dExt :=
  Mat.add (blk22 U) (goiLoopSum U A K)

structure IsSubPerm {m n : Nat} (M : Mat Int m n) : Prop where
  entries    : ∀ i j, M i j = 0 ∨ M i j = 1
  row_unique : ∀ i j₁ j₂, M i j₁ = 1 → M i j₂ = 1 → j₁ = j₂
  col_unique : ∀ i₁ i₂ j, M i₁ j = 1 → M i₂ j = 1 → i₁ = i₂

-- Verified in Lean 4.36.0 (axioms: [propext, Quot.sound]):
-- theorem execGoI_transpose {dInt dExt : Nat}
--     (U : Mat Int (dInt + dExt) (dInt + dExt)) (A : Mat Int dInt dInt) (K : Nat) :
--     (execGoI U A K).transpose = execGoI U.transpose A.transpose K
--
-- theorem subperm_execGoI {dInt dExt : Nat} {U : Mat Int (dInt + dExt) (dInt + dExt)}
--     {A : Mat Int dInt dInt} (hU : IsSubPerm U) (hA : IsSubPerm A) (K : Nat) :
--     IsSubPerm (execGoI U A K)

/-- Exact Giles-Selinger dyadic ring Z[1/sqrt(2)] representation. -/
structure Dyadic where
  a : Int
  b : Int
  k : Nat
  deriving Repr, DecidableEq

/-- Mathlib blueprint target: exact Redheffer star-product associativity under joint nilpotency. -/
def Blueprint_FinGoI_Associativity_Type
    (DyadicMat : Nat → Nat → Type)
    (execGoI_D : ∀ {dInt dExt}, DyadicMat (dInt + dExt) (dInt + dExt) → DyadicMat dInt dInt → DyadicMat dExt dExt)
    (compGoI_D : ∀ {dW dV dU}, DyadicMat (dV + dU) (dV + dU) → DyadicMat (dW + dV) (dW + dV) → DyadicMat (dW + dU) (dW + dU))
    (JointlyNilpotent : ∀ {dW dV dU}, DyadicMat (dV + dU) (dV + dU) → DyadicMat (dW + dV) (dW + dV) → DyadicMat dW dW → Prop) :
    Prop :=
  ∀ {dW dV dU} (U : DyadicMat (dV + dU) (dV + dU)) (V : DyadicMat (dW + dV) (dW + dV)) (W : DyadicMat dW dW),
    JointlyNilpotent U V W →
    execGoI_D U (execGoI_D V W) = execGoI_D (compGoI_D U V) W

/-- Mathlib blueprint target: +-epsilon operator-norm robustness of L1 row norm on H^{otimes n}. -/
def Blueprint_L1RowNorm_Robustness_Type
    (RealMat : Nat → Type)
    (Hadamard : ∀ n, RealMat n)
    (opNormDist : ∀ {n}, RealMat n → RealMat n → Float)
    (l1RowNorm : ∀ {n}, RealMat n → Float) :
    Prop :=
  ∀ (n : Nat) (M : RealMat n) (eps : Float),
    0.0 ≤ eps → eps ≤ 1.0 →
    opNormDist M (Hadamard n) ≤ eps →
    l1RowNorm M ≥ (1.0 - eps) * Float.sqrt (Float.ofNat (Nat.pow 2 n))

end FinGoI
```
