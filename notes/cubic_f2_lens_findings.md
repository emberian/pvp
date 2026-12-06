# Cubic $\mathbb{F}_2$ Phase-Hypergraphs, Symplectic Radical Polarizations & Proof Complexity of Destructive Interference

**Machine-checked Lean 4 development**: `lean/PvPCore/CubicPhase.lean` (constructive, `0` `Classical.choice`, built over `PvPCore/Algebra.lean`, `PvPCore/Tactics.lean`, `PvPCore/Dyadic.lean`, and `PvPCore/SensitivityBounds.lean`).

---

## Executive Summary

Stepping off the $2^n \times 2^n$ statevector matrix representation replaces real universal quantum circuits over $\{H, X, Z, \mathrm{CNOT}, \mathrm{CZ}, \mathrm{Toffoli}, \mathrm{CCZ}\}$ with **cubic phase-hypergraph sums over $\mathbb{F}_2$**:
$$\langle 0^n \mid U \mid 0^n \rangle \;=\; 2^{-h/2} \sum_{x \in \mathbb{F}_2^v} (-1)^{P(x)}, \qquad \deg_{\mathbb{F}_2}(P) \le 3.$$
`lean/PvPCore/CubicPhase.lean` machine-checks the algebraic structure of **Tree 1 (Cubic $\mathbb{F}_2$ Phase-Hypergraphs & Gowers $U^3$ Symplectic Slices)** and **Tree 2 (Algebraic / Reed–Muller & Involution Proof Complexity of Destructive Interference)** without `Classical.choice`:

1. **Tree 1 — Alternating Trilinear Radical Law, Gowers $U^3$ Degree-Drop & Hadamard Sandwich Phase Transition**:
   - **Alternating Trilinear Radical Theorem (`deriv2_self_zero`, `trilinear_radical_contains_dir`)**: Over $\mathbb{F}_2$, $\Delta_a \Delta_a f(x) = 0$ and $\Delta_w \Delta_a \Delta_a f(x) = 0$ identically for **every** Boolean function $f : \mathbb{F}_2^v \to \mathbb{F}_2$, direction $a$, and basepoint $x$. For any cubic phase polynomial $P$, the directional polarization $B_a(u, w) := \Delta_w \Delta_u \Delta_a P$ is independent of $x$ (`cubic_deriv3_const`) and satisfies $B_a(a, w) = 0$ for all $w$, forcing $a \in \operatorname{rad}(B_a)$ (so $\dim \operatorname{rad}(B_a) \ge 1$ for every $a \neq 0$, and $\dim \operatorname{rad}(B_a) \ge 2$ whenever $v$ is even since $\operatorname{rank}_{\mathbb{F}_2}(B_a)$ is always even).
   - **Gowers $U^3$ Degree-Drop & Squared-Amplitude Slice Identity (`cubic_deriv1_is_quadratic`, `phaseSum_sq_eq_cubeSum_deriv1`)**: Every directional derivative $\Delta_a P(x) = P(x \oplus a) \oplus P(x)$ (and homogeneous $D_a P(x) = \Delta_a P(x) \oplus \Delta_a P(0)$) of `evalCubic c0 lin quad cub` has identically zero third discrete derivative ($\deg(\Delta_a P) \le 2$), placing every directional slice in the $O(v^3)$ Clifford / Dickson–Arf quadratic class. Moreover,
     $$\left(\sum_{x \in \mathbb{F}_2^v} (-1)^{P(x)}\right)^{\!2} \;=\; \sum_{a \in \mathbb{F}_2^v} \sum_{x \in \mathbb{F}_2^v} (-1)^{\Delta_a P(x)}$$
     expresses the exact squared amplitude of any cubic circuit as an average of $2^v$ polynomial-time quadratic slices.
   - **Hadamard-Coupling Blindness (`cubic_forrelation_polarization_blind_to_hadamard`) & $h = 2n \to 3n$ Phase Transition**:
     - At **$h = 2n$ ($v = n$, 1-sandwich $H^{\otimes n} D_f H^{\otimes n}$, `one_sandwich_path_sum`)**: $\langle 0^n | U | 0^n \rangle = 2^{-n} \sum_{x \in \mathbb{F}_2^n} (-1)^{f(x)} = \mathbb{E}_x[(-1)^{f(x)}]$. Any constant additive promise gap is a constant uniform bias on $\mathbb{F}_2^n$ (estimable in $\mathsf{BPP}$ via $O(1/\varepsilon^2)$ samples, and bounded above by $\|(-1)^f\|_{U^3}$).
     - At **$h = 3n$ ($v = 2n$, 2-sandwich $H^{\otimes n} D_g H^{\otimes n} D_f H^{\otimes n}$, `two_sandwich_cubic_forrelation`)**: $\langle 0^n | U | 0^n \rangle = 2^{-3n/2} \sum_{x, y \in \mathbb{F}_2^n} (-1)^{f(x) \oplus x \cdot y \oplus g(y)} = 2^{+n/2}\,\mathbb{E}_{x, y}[(-1)^{P(x, y)}]$. Because the middle Hadamard coupling $x \cdot y$ has degree $2$, `cubic_forrelation_polarization_blind_to_hadamard` proves $\Delta^3(f(x) \oplus x \cdot y \oplus g(y)) = \Delta^3 f(x) \oplus \Delta^3 g(y)$: the trilinear hypergraph polarization $B_{(a, b)}$ is **identically blind** to the middle Hadamard layer and cannot distinguish aligned ($\Phi_{f,g} = 1$) from scrambled ($\Phi_{f,g} \approx 0$) dual pairs.
   - **Gold Cubic Bent Saturation at $k = 3$ ($n = 6$) and $k = 5$ ($n = 10$)**:
     - Using the self-dual normal bases of $\mathbb{F}_8$ (`goldBent6`) and $\mathbb{F}_{32}$ (`goldBent10`) together with the symbolic Maiorana–McFarland / Gold APN theorem (`mmPhase_all_nonzero_shifts_balanced`) and Wiener–Khinchin identity (`bent_walsh_sq_eq_pow2`), every nonzero shift $a \neq 0$ ($63/63$ at $n = 6$ and $1{,}023/1{,}023$ at $n = 10$) satisfies $\sum_x (-1)^{f(x \oplus a) \oplus f(x)} = 0$, and every Walsh coefficient ($64/64$ at $n = 6$ and $1{,}024/1{,}024$ at $n = 10$) hits the exact Gauss-sum floor $|\sum_x (-1)^{f(x) \oplus x \cdot y}|^2 = 2^n$ ($|\hat{f}(y)| = 1$ everywhere).
     - At $k = 3$ ($n = 6, h = 18, v = 12$), $3^{-1} \bmod 7 = 5 = 2^0 + 2^2$ has binary weight $2$, so the exact dual `goldDual6` ALSO has pure algebraic degree $1 + 2 = 3$. Without multiplying $64 \times 64$ matrices, `gold_cubic_forrelation_unit_amplitude` proves $(H^{\otimes 6} D_{g_{\mathrm{Gold}}} H^{\otimes 6} D_{f_{\mathrm{Gold}}} H^{\otimes 6})_{0, 0} = 1 \in \mathbb{Z}[1/\sqrt{2}]$, with `phaseSum = 512 = 2^9 = 2^{3n/2}` ($2$-adic valuation $\nu_2 = 9$, strictly exceeding the generic Ax–Katz cubic floor $\lceil v/3 \rceil = \lceil 12/3 \rceil = 4$).

2. **Tree 2 — Three-Rung Separation Hierarchy for Destructive Interference (`⟨0^n | U | 0^n⟩ = 0`)**:
   - **Constructive `coPromiseBQP` Involution & Radical Certificates (`phaseSum_eq_zero_of_involution`, `phaseSum_eq_zero_of_shift_flip`, `phaseSum_eq_zero_of_radical_flip`, `phaseSum_eq_zero_of_affine_involution`)**: Any involution $\sigma : \mathbb{F}_2^v \to \mathbb{F}_2^v$ ($\sigma(\sigma(x)) = x$) satisfying $P(\sigma(x)) = \neg P(x)$ pairs $\mathbb{F}_2^v$ into cancelling $\{+1, -1\}$ orbits, certifying `2 * phaseSum P = 0` and `phaseSum P = 0` constructively (proved via explicit `Fin (2^v) ≃ (Fin v → Bool)` bit-encoding and Kronecker-delta double summation, avoiding `Classical.choice`).
   - **Polynomial-Time Linear Subspace Cascade for Translation-Flip Certificates**: For cubic $P$, $\Delta_a P \equiv 1$ holds iff $a$ lies in the nested $\mathbb{F}_2$-linear chain $\mathbb{F}_2^v \supset \mathcal{K}_2(P) \supset \mathcal{K}_1(P) \supsetneq \mathcal{K}_0(P)$, decidable by $O(v^3)$ Gaussian elimination over $\mathbb{F}_2$. For quadratic/Clifford polynomials ($\deg P \le 2$), Dickson's theorem makes translation-flip witnesses **sound and complete**.
   - **Strict Three-Rung Incompleteness for Unitary Cubic Sums**:
     - **Rung 1 ($v = 4$, `P_no_shift`)**: $P_{\mathrm{no\_shift}}(x_0, x_1, x_2, x_3) = x_0 \oplus x_1 x_2 \oplus x_0 x_1 x_3$ (`Z(0)`, `CZ(1,2)`, `CCZ(0,1,3)`) satisfies `phaseSum P_no_shift = 0`, yet **no translation** $x \mapsto x \oplus a$ flips $P_{\mathrm{no\_shift}}$ (`no_shift_flips_P_no_shift`), whereas the explicit affine involution $\sigma(x) = (x_0 \oplus x_1 \oplus 1,\, x_1,\, x_2 \oplus x_1,\, x_3)$ **does** flip $P_{\mathrm{no\_shift}}$ (`affine_involution_flips_P_no_shift`).
     - **Rung 2 ($v = 6$, `P_no_affine`)**: $P_{\mathrm{no\_affine}}(x_0, \dots, x_5) = x_0 \oplus x_1 \oplus x_0 x_1 \oplus x_0 x_2 x_3 \oplus x_0 x_4 x_5 \oplus x_1 x_3 x_4$ satisfies `phaseSum P_no_affine = 0` (`phaseSum_P_no_affine_eq_zero`), yet **no invertible $\mathbb{F}_2$-affine transformation $\tau(x) = A x \oplus a \in \mathrm{AGL}(6, \mathbb{F}_2)$** (and a fortiori **no affine involution**) flips $P_{\mathrm{no\_affine}}$ to $\neg P_{\mathrm{no\_affine}}$ (`no_affine_bijection_flips_P_no_affine`, `no_affine_involution_flips_P_no_affine`). The Lean proof certifies an exact **degree-2 Reed–Muller / Polynomial-Calculus Algebraic Immunity asymmetry**: $q_0(x) = \neg x_0 \wedge \neg x_1 \in \mathrm{RM}(2, 6)$ annihilates $P_{\mathrm{no\_affine}}$, while an explicit $22 \times 22$ invertible $\mathbb{F}_2$ matrix `rm26EvalInv` over $22$ zeros of $P_{\mathrm{no\_affine}}$ proves $\operatorname{Ann}_2(\neg P_{\mathrm{no\_affine}}) = \{0\}$ (`rm26_no_annihilator_of_not_P_no_affine`).

---

## 1. Exact Gate-to-Hypergraph Compilation & Symplectic Quadratic Slices (Tree 1)

### 1.1 $O(t)$ Path-Sum Compilation of $\{H, X, Z, \mathrm{CNOT}, \mathrm{CZ}, \mathrm{Toffoli}, \mathrm{CCZ}\}$

The exact Giles–Selinger gate identities (`hadamard2_pauliZ2_hadamard2`, `ih4_cz4_ih4_eq_cnot4`, `iih8_ccz8_iih8_eq_toffoli8` in `CubicPhase.lean`) rewrite every non-diagonal computational gate into Hadamard-conjugated diagonal $\{Z, \mathrm{CZ}, \mathrm{CCZ}\}$ phase gates:
$$X_a = H_a Z_a H_a, \qquad \mathrm{CNOT}_{a \to b} = H_b\,\mathrm{CZ}_{a,b}\,H_b, \qquad \mathrm{Toffoli}_{a,b \to c} = H_c\,\mathrm{CCZ}_{a,b,c}\,H_c.$$
Starting on $|0^n\rangle$ (`wire_var[i] = 0`), each Hadamard $H_i$ before the final Hadamard on wire $i$ allocates a fresh binary variable $x_{\mathrm{new}} \in \mathbb{F}_2$ coupled to the previous wire segment $e_{\mathrm{old}}$ by $(-1)^{e_{\mathrm{old}} \cdot x_{\mathrm{new}}}$, while the final Hadamard on wire $i$ projects directly onto $\langle 0|$ by setting $x_{\mathrm{last}, i} = 0$ with zero variable allocation (`v = h - n_{\mathrm{active}}`, and `v = h - n` whenever every wire has $\ge 1$ Hadamard). Within each diagonal segment, `evalDiagCircuitMat_eq_compileDiagCircuit` proves over any `CommRingOps R` that `compileDiagCircuit` folds arbitrary lists of `DiagCubicGate` (`Z`, `CZ`, `CCZ`) in $O(t)$ steps into an exact `CubicHypergraph`:
$$P(x) \;=\; c_0 \;\oplus\; \bigoplus_{i} \ell_i x_i \;\oplus\; \bigoplus_{i, j} Q_{i, j} x_i x_j \;\oplus\; \bigoplus_{i, j, k} C_{i, j, k} x_i x_j x_k.$$

### 1.2 Symplectic Dickson–Arf Law vs. Cubic $U^3$ Directional Derivatives

For any degree-$\le 2$ polynomial $Q(x) \in \mathbb{F}_2[x_0, \dots, x_{v-1}]$, its bilinear polarization $B(u, w) = Q(u \oplus w) \oplus Q(u) \oplus Q(w) \oplus Q(0)$ is alternating ($B(u, u) = 0$), so $\operatorname{rank}_{\mathbb{F}_2}(B) = 2k$ is even and $\dim \operatorname{rad}(B) = v - 2k = d$. On a symplectic Darboux basis $\{(u_1, w_1), \dots, (u_k, w_k)\} \cup \{r_1, \dots, r_d\}$ computed in $O(v^3)$ $\mathbb{F}_2$ row operations:
$$\sum_{x \in \mathbb{F}_2^v} (-1)^{Q(x)} \;=\; \begin{cases} 0 & \text{if } \exists r \in \operatorname{rad}(B),\; Q(r) \oplus Q(0) = 1 \quad (\text{`phaseSum\_eq\_zero\_of\_radical\_flip`}), \\[4pt] (-1)^{Q(0) \oplus \bigoplus_{s=1}^k \tilde{Q}(u_s)\tilde{Q}(w_s)} \cdot 2^{(v + d)/2} & \text{otherwise,} \end{cases}$$
where $\tilde{Q}(z) := Q(z) \oplus Q(0)$ and $\operatorname{Arf}(\tilde{Q}) = \bigoplus_{s=1}^k \tilde{Q}(u_s)\tilde{Q}(w_s) \in \mathbb{F}_2$.

For cubic $P(x)$ ($\deg \le 3$):
- **`cubic_deriv1_is_quadratic`**: For every direction $a \in \mathbb{F}_2^v$, $\Delta_a P(x) = P(x \oplus a) \oplus P(x)$ satisfies $\Delta_w \Delta_v \Delta_u (\Delta_a P)(x) = 0$, so every single directional slice $\sum_x (-1)^{\Delta_a P(x)}$ is computable in $O(v^3)$ time by Dickson–Arf reduction.
- **`trilinear_radical_contains_dir`**: Because $\Delta_a \Delta_a P(x) = 0$, the alternating matrix $B_a$ of $\Delta_a P$ always satisfies $B_a a = 0$ ($a \in \operatorname{rad}(B_a)$). When $v$ is even, $\operatorname{rank}(B_a) \le v - 2$, so $\dim \operatorname{rad}(B_a) \ge 2$ for every $a \neq 0$.

### 1.3 The $h = 2n \to 3n$ Hadamard Sandwich Phase Transition & Ax–Katz vs. Unitarity

| Regime | Circuit | Hadamards $h$ | Path Vars $v$ | Exact Amplitude Formula | Uniform Cube Bias $\lvert \mathbb{E}[(-1)^P] \rvert$ at Amplitude $1$ | Generic Ax–Katz $\nu_2(S)$ Floor | Unitarity Exponent $\nu_2(S)$ at $\Phi = 1$ |
|---|---|---:|---:|---|---:|---:|---:|
| **1-Sandwich** | $H^{\otimes n} D_f H^{\otimes n}$ | $2n$ | $n$ | $2^{-n} \sum_{x \in \mathbb{F}_2^n} (-1)^{f(x)}$ | $1$ ($O(1)$ Monte Carlo) | $\lceil n / 3 \rceil$ | $n$ |
| **2-Sandwich (Cubic Forrelation)** | $H^{\otimes n} D_g H^{\otimes n} D_f H^{\otimes n}$ | $3n$ | $2n$ | $2^{-3n/2} \sum_{x, y \in \mathbb{F}_2^n} (-1)^{f(x) \oplus x \cdot y \oplus g(y)}$ | $2^{-n/2}$ (exponentially small) | $\lceil 2n / 3 \rceil$ | $3n / 2$ |
| **Gold Bent ($k=3, n=6$)** | `goldBent6` + `goldDual6` | $18$ | $12$ | $2^{-9} \cdot 512 = \mathbf{1}$ (`gold_cubic_forrelation_unit_amplitude`) | $2^{-3} = 1/8$ | $\lceil 12 / 3 \rceil = \mathbf{4}$ | $\mathbf{9}$ ($512 = 2^9$) |
| **Gold Bent ($k=5, n=10$)** | `goldBent10` ($\mathbb{F}_{32} \times \mathbb{F}_{32}$) | $30$ | $20$ | $\lvert\hat{f}(y)\rvert^2 = 1024 = 2^{10}$ $\forall y$ (`goldBent10_walsh_sq_eq_1024`) | $2^{-5} = 1/32$ | $\lceil 20 / 3 \rceil = \mathbf{7}$ | $5 + \nu_2(\sum_y (-1)^{\tilde{f} \oplus g}) \ge \mathbf{8}$ |

Two structural facts govern the $h = 2n \to 3n$ jump:
1. **Unitarity vs. Ax–Katz**: A generic non-unitary disjoint cubic $P_{\mathrm{disj}}(z) = z_1 z_2 z_3 \oplus \dots \oplus z_{2n-2} z_{2n-1} z_{2n}$ on $v = 2n$ variables has $|S(P_{\mathrm{disj}})| = 6^{2n/3} \approx 2^{1.7233 n} \gg 2^{1.5 n}$ and minimal $2$-adic valuation $\nu_2(S) = 2n/3$ (matching Ax–Katz). By contrast, any $3n$-Hadamard unitary circuit satisfies $|S(P)| \le 2^{3n/2}$ (Archimedean ceiling from $|\langle 0^n | U | 0^n \rangle| \le 1$) while Gold's bent slices force every $x$-sum $\sum_x (-1)^{f(x) \oplus x \cdot y} = \pm 2^{n/2}$ (`bent_walsh_sq_eq_pow2`), raising the $2$-adic divisibility to $3n/2 = 9 > 4$ at $n = 6$ (where $3^{-1} \bmod 7 = 5 = 2^0 + 2^2$ keeps `goldDual6` pure cubic) and to $\ge 5 + \lceil 10/4 \rceil = 8 > 7$ for every cubic $g$ at $n = 10$ (where $3^{-1} \bmod 31 = 21 = 2^0 + 2^2 + 2^4$ has degree $1 + 3 = 4$).
2. **Hadamard-Coupling Blindness of $U^3$**: By `cubic_forrelation_polarization_blind_to_hadamard`, the $x \cdot y$ term lies in $\mathrm{RM}(2, 2n) \subseteq \ker(\Delta^3)$, so every trilinear rank $\operatorname{rank}_{\mathbb{F}_2}(B_{(a, b)})$ and the Gowers $U^3$ norm $\|(-1)^P\|_{U^3}$ depend solely on $(f, g)$ independently of the Hadamard coupling $x \cdot y$.

---

## 2. Algebraic & Involution Proof Complexity of Destructive Interference (Tree 2)

### 2.1 Nested $\mathbb{F}_2$-Linear Subspace Cascade for Shift-Flip Certificates

When $\langle 0^n | U | 0^n \rangle = 0$, the fastest classical `coPromiseBQP` certificate is a **shift-flip direction** $a \in \mathbb{F}_2^v$ satisfying $P(x \oplus a) = \neg P(x)$ (`phaseSum_eq_zero_of_shift_flip`). For any cubic $P = \text{evalCubic } c_0\ \ell\ Q\ C$, the condition $\Delta_a P \equiv 1$ decomposes into three nested $\mathbb{F}_2$-linear subspaces:
1. **Cubic Center $\mathcal{K}_2(P) := \{a \in \mathbb{F}_2^v : \forall u, w,\, B_a(u, w) = 0\}$**: a homogeneous $\mathbb{F}_2$-linear system of $\binom{v}{2}$ equations in $v$ variables ensuring $\deg(\Delta_a P) \le 1$.
2. **Translational Symmetry Space $\mathcal{K}_1(P) := \{a \in \mathcal{K}_2(P) : \forall u,\, \Delta_u \Delta_a P(0) = 0\}$**: restricted to $a, b \in \mathcal{K}_2(P)$, the cross-term in $\Delta_u \Delta_{a \oplus b} P(0)$ is $B_a(b, u) = 0$, so $a \mapsto \Delta_\bullet \Delta_a P(0)$ is **$\mathbb{F}_2$-linear on $\mathcal{K}_2(P)$**, cutting out $\mathcal{K}_1(P)$ by Gaussian elimination.
3. **Even-Parity Stabilizer $\mathcal{K}_0(P) := \{a \in \mathcal{K}_1(P) : P(a) \oplus P(0) = 0\}$**: restricted to $a, b \in \mathcal{K}_1(P)$, $P(a \oplus b) \oplus P(0) = (P(a) \oplus P(0)) \oplus (P(b) \oplus P(0))$ is **$\mathbb{F}_2$-linear on $\mathcal{K}_1(P)$**.

Thus a shift-flip witness exists iff $\mathcal{K}_1(P) \neq \mathcal{K}_0(P)$, decidable in $O(v^3)$ deterministic time (`phaseSum_eq_zero_of_radical_flip`).

### 2.2 Machine-Checked Three-Rung Separation Hierarchy

While shift-flip witnesses are complete for Clifford/quadratic sums ($\deg P \le 2$), `CubicPhase.lean` establishes two strict separations for degree-3 unitary phase sums:

$$\text{Translation-Flip } (\mathcal{K}_1 \neq \mathcal{K}_0) \;\subsetneq\; \text{Affine-Involution-Flip } (\sigma \in \mathrm{AGL}(v, \mathbb{F}_2),\, \sigma^2 = \mathrm{id}) \;\subsetneq\; \text{Vanishing Cubic Sums } \Big(\sum_x (-1)^{P(x)} = 0\Big).$$

| Rung | Dimension $v$ | Explicit Cubic Polynomial $P(x)$ | $\sum_{x} (-1)^{P(x)}$ | Translation Flip $x \mapsto x \oplus a$? | Affine Involution / $\mathrm{AGL}(v, \mathbb{F}_2)$ Flip? | Algebraic / PC Obstruction Mechanism |
|---|---:|---|---:|---|---|---|
| **Clifford ($\deg \le 2$)** | Any $v$ | Any quadratic $Q(x)$ | $0$ | **Always exists** ($\mathcal{K}_1 \neq \mathcal{K}_0$) | Always exists | Dickson radical completeness |
| **Rung 1 (`P_no_shift`)** | $4$ | $x_0 \oplus x_1 x_2 \oplus x_0 x_1 x_3$ | $0$ | **None** (`no_shift_flips_P_no_shift`) | **Yes**: $\sigma(x) = (x_0 \oplus x_1 \oplus 1, x_1, x_2 \oplus x_1, x_3)$ (`affine_involution_flips_P_no_shift`) | $\mathcal{K}_2(P) = \mathrm{span}(e_2)$, where $\Delta_{e_2} P = x_1 \not\equiv 1$; CNOT-conditioned bit-flip pairs $x_1 = 0$ via $x_0$ and $x_1 = 1$ via $x_2$ |
| **Rung 2 (`P_no_affine`)** | $6$ | $x_0 \oplus x_1 \oplus x_0 x_1 \oplus x_0 x_2 x_3 \oplus x_0 x_4 x_5 \oplus x_1 x_3 x_4$ | $0$ | **None** | **None in all $\mathrm{AGL}(6, \mathbb{F}_2)$** (`no_affine_bijection_flips_P_no_affine`, `no_affine_involution_flips_P_no_affine`) | Degree-2 Reed–Muller / PC Algebraic Immunity asymmetry: $\dim \operatorname{Ann}_2(P) = 1$ ($\neg x_0 \wedge \neg x_1$) vs. $\dim \operatorname{Ann}_2(\neg P) = 0$ (`rm26_no_annihilator_of_not_P_no_affine`) |

#### Proof Mechanism of Rung 2 (`no_affine_bijection_flips_P_no_affine`)
1. Notice $x_0 \oplus x_1 \oplus x_0 x_1 = x_0 \lor x_1$, so $P_{\mathrm{no\_affine}}$ vanishes identically on the $16$-point codimension-2 subspace $\{x \in \mathbb{F}_2^6 : x_0 = x_1 = 0\}$ (`P_no_affine_zero_on_codim2_subspace`). Equivalently, $q_0(x) = (1 \oplus x_0)(1 \oplus x_1) \in \mathrm{RM}(2, 6)$ is a nonzero degree-2 Polynomial-Calculus annihilator of $P_{\mathrm{no\_affine}}$.
2. If any invertible affine map $\tau(x) = A x \oplus a \in \mathrm{AGL}(6, \mathbb{F}_2)$ (with inverse $\sigma(y) = A^{-1} y \oplus A^{-1} a$) satisfied $P_{\mathrm{no\_affine}}(\tau(x)) = \neg P_{\mathrm{no\_affine}}(x)$ for all $x$, pulling $q_0$ back along $\sigma$ yields $q_1(y) := (\neg \sigma(y)_0) \wedge (\neg \sigma(y)_1) \in \mathrm{RM}(2, 6)$ (`evalRM26_mulAff6`) such that $q_1(\tau(0)) = q_0(0) = 1$ and $q_1(y) = 0$ on all $32$ zeros of $P_{\mathrm{no\_affine}}$ (i.e., $q_1 \in \operatorname{Ann}_2(\neg P_{\mathrm{no\_affine}})$).
3. Selecting $22$ explicit zeros `rm26WitnessPt : Fin 22 → (Fin 6 → Bool)` of $P_{\mathrm{no\_affine}}$ (`rm26WitnessPt_in_zero_set`), the $22 \times 22$ evaluation matrix `rm26EvalMat` of all $1 + 6 + 15 = 22$ basis monomials of $\mathrm{RM}(2, 6)$ has exact $\mathbb{F}_2$-inverse `rm26EvalInv` (`rm26EvalInv_mul_evalMat`). Left-multiplying by `rm26EvalInv` forces $q_1 \equiv 0$ (`rm26_no_annihilator_of_not_P_no_affine`), contradicting $q_1(\tau(0)) = 1$. Every $\mathbb{F}_2$-Polynomial-Calculus refutation isolating $\neg P_{\mathrm{no\_affine}}$ therefore requires degree $\ge 3$, and no single-orbit affine involution can pair the positive and negative terms of $\sum_{x \in \mathbb{F}_2^6} (-1)^{P_{\mathrm{no\_affine}}(x)} = 0$.

---

## 3. Index of Flagship Machine-Checked Theorems (`lean/PvPCore/CubicPhase.lean`)

| Theorem | Statement Summary |
|---|---|
| `deriv2_self_zero` | $\Delta_a \Delta_a f(x) = \mathrm{false}$ for all $f : \mathbb{F}_2^v \to \mathbb{F}_2$ and $a, x \in \mathbb{F}_2^v$. |
| `trilinear_radical_contains_dir` | $\Delta_w \Delta_a \Delta_a f(x) = \mathrm{false}$ ($a \in \operatorname{rad}(B_a)$ for every direction $a$). |
| `cubic_deriv3_const` | $\Delta_w \Delta_u \Delta_a (\mathrm{evalCubic}\; c_0\; \ell\; Q\; C)(x) = \mathrm{cubicPolarize}\; C\; a\; u\; w$ (independent of $x, c_0, \ell, Q$). |
| `cubic_forrelation_polarization_blind_to_hadamard` | Adding any quadratic coupling $Q'$ leaves $\Delta^3(\mathrm{evalCubic})$ identically unchanged. |
| `cubic_deriv1_is_quadratic` | $\Delta_w \Delta_v \Delta_u (\Delta_a (\mathrm{evalCubic}\; c_0\; \ell\; Q\; C))(x) = \mathrm{false}$ ($\deg(\Delta_a P) \le 2$). |
| `finSum_bijection` / `cubeSum_bijection` | Choice-free bijection invariance of `finSum` and `cubeSum` over any `CommRingOps R`. |
| `phaseSum_eq_zero_of_involution` | $\sigma(\sigma(x)) = x$ and $P(\sigma(x)) = \neg P(x)$ imply `2 * phaseSum P = 0` and `phaseSum P = 0`. |
| `phaseSum_eq_zero_of_shift_flip` | $P(x \oplus a) = \neg P(x)$ implies `phaseSum P = 0`. |
| `phaseSum_eq_zero_of_radical_flip` | $\forall u, \Delta_u \Delta_a P(0) = 0$ and $P(a) \oplus P(0) = 1$ imply `phaseSum P = 0`. |
| `phaseSum_eq_zero_of_affine_involution` | $A^2 = I$, $A a = a$, and $P(A x \oplus a) = \neg P(x)$ imply `phaseSum P = 0`. |
| `no_shift_flips_P_no_shift` / `affine_involution_flips_P_no_shift` | $v = 4$ witness with `phaseSum = 0`, zero translation flips, and an explicit affine-involution flip. |
| `rm26_no_annihilator_of_not_P_no_affine` | Exact $22 \times 22$ $\mathbb{F}_2$-inverse proof that $\operatorname{Ann}_2(\neg P_{\mathrm{no\_affine}}) = \{0\}$. |
| `no_affine_bijection_flips_P_no_affine` | No $\tau \in \mathrm{AGL}(6, \mathbb{F}_2)$ flips $P_{\mathrm{no\_affine}}$ (`phaseSum = 0`) to $\neg P_{\mathrm{no\_affine}}$. |
| `one_sandwich_path_sum` / `one_sandwich_walsh_path_sum` | $(H^{\otimes n} D_f H^{\otimes n})_{0, 0} = (1/2)^n \sum_{x \in \mathbb{F}_2^n} (-1)^{f(x)}$ in `DyadicQ` (and unnormalized over `CommRingOps R`). |
| `two_sandwich_cubic_forrelation` / `two_sandwich_walsh_cubic_forrelation` | $(H^{\otimes n} D_g H^{\otimes n} D_f H^{\otimes n})_{0, 0} = (1/\sqrt{2})^{3n} \sum_{x, y \in \mathbb{F}_2^n} (-1)^{f(x) \oplus x \cdot y \oplus g(y)}$ in `DyadicQ`. |
| `phaseSum_sq_eq_cubeSum_deriv1` | $(\sum_x (-1)^{P(x)})^2 = \sum_a \sum_x (-1)^{\Delta_a P(x)}$. |
| `bent_walsh_sq_eq_pow2` | Vanishing nonzero-shift sums imply $|\sum_x (-1)^{f(x) \oplus x \cdot y}|^2 = 2^n$ for every $y \in \mathbb{F}_2^n$. |
| `goldBent6_all_nonzero_shifts_balanced` / `gold_cubic_forrelation_unit_amplitude` | Exact bentness of $n = 6$ Gold cubic and $(H^{\otimes 6} D_g H^{\otimes 6} D_f H^{\otimes 6})_{0, 0} = 1 \in \mathrm{DyadicQ}$ (`phaseSum = 512`). |
| `mmPhase_all_nonzero_shifts_balanced` / `goldBent10_all_nonzero_shifts_balanced` / `goldBent10_walsh_sq_eq_1024` | Symbolic Maiorana–McFarland / Gold APN bentness and exact $2^{10} = 1024$ squared Walsh magnitude across all $1{,}024$ frequencies at $k = 5, n = 10$. |
| `evalDiagCircuitMat_eq_compileDiagCircuit` | Exact soundness of the $O(t)$ `{Z, CZ, CCZ}` gate-to-`CubicHypergraph` compiler over any `CommRingOps R`. |
