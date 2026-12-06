# Exact Space Collapse (`δ = 0`) and the Higher-Moment `k`-Design Impostor Hierarchy

Companion Lean 4 formalization: `lean/PvPCore/ExactSpaceCollapse.lean` (`27` theorems, all constructive / free of `Classical.choice`).

---

## 1. Exact (`δ = 0`) Clean Oracle Primitives Over `{H, T, CNOT}`

In `paper/quantum_catalytic_space_monogamy.typ` (§4, Theorem 14), uniform relativized approximate space collapse `URASC(δ, 1/6)` is refuted at `δ(T₀) = 2^{-Ω(T₀^{2/5})}` via parallel majority amplification of 2-Forrelation, leaving open `δ = 0` (**exact** clean implementation over a finite gate set `{H, T, CNOT}` with exact ancilla restoration to `|0^a⟩` and zero global phase).

Three exact (`δ = 0`) clean oracle constructions eliminate majority-vote ancilla garbage completely via **conjugated ancilla-zero phase kickback** `(I₂ ⊗ U^†) C_{|0^m⟩}(Z) (I₂ ⊗ U)` (where `C_{|0^m⟩}(Z)` has an exact `O(m)`-gate, `O(log m)`-depth circuit over `{H, T, CNOT}` using `m - 2` clean Toffoli ancillas):

1. **2-Query Exact Clean Deutsch–Jozsa (`Z^{DJ(x)}`)**:
   With `W_x = H^{⊗m} O_x^{(1)} H^{⊗m}` (`1` controlled-phase query with a clean ancilla held in `|1⟩ = X|0⟩`), `W_x |0^m⟩ = ±|0^m⟩` on Constant inputs (`x = ±1^N`) and `⟨0^m | W_x | 0^m⟩ = 0` on Balanced inputs (`∑_i x_i = 0`). Conjugating `C_{|0^m⟩}(Z)` by `I₂ ⊗ W_x` squares the `±1` amplitude (`(±1)² = +1`), implementing `|ψ⟩|0^a⟩ ↦ (Z^{1[x const]} |ψ⟩)|0^a⟩` with **`δ = 0` error and zero global phase** in `2` queries and `O(m)` gates.
2. **4-Query Exact Clean Signed Bent-Shift Forrelation (`Z^{1[|Φ(F, G)| = 1]}`)**:
   Let `F : F₂^m → {±1}` (`m = 2k`) be bent (`(F̂(y))² = 1` for all `y ∈ F₂^m`).
   - **YES (`|Φ(F, G)| = 1`)**: `G(y) = σ F̂(y)` (`σ ∈ {±1}`). Here `W = H^{⊗m} O_F H^{⊗m} O_G H^{⊗m}` satisfies `W |0^m⟩ = σ |0^m⟩`, and `(I₂ ⊗ W^†) C_{|0^m⟩}(Z) (I₂ ⊗ W)` cancels `σ² = +1` to implement `Z ⊗ |0^a⟩` with **`δ = 0` error** in `4` (even uncontrolled) queries (`cleanConjZ4_exact_phase_cancel`).
   - **NO (`Φ(F, G) = 0`)**: `G(y) = σ (-1)^{s · y} F̂(y)` (`s ∈ F₂^m \ {0}`). By Wiener–Khinchin (`bent_shift_forrelation_zero`),
     $$\Phi(F, G_s) = 2^{-m} \sum_{y \in \mathbb{F}_2^m} (-1)^{s \cdot y} (\hat{F}(y))^2 = 2^{-m} \sum_{y \in \mathbb{F}_2^m} (-1)^{s \cdot y} = 0$$
     identically for every `s ≠ 0`, so `W |0^m⟩ ⊥ |0^m⟩` and `(I₂ ⊗ W^†) C_{|0^m⟩}(Z) (I₂ ⊗ W)` acts as `I₂ ⊗ |0^a⟩` with **`δ = 0` error** (`cleanConjZ4_exact_orth_identity`).
3. **12-Query Exact Clean Chebyshev-`T₃` Plateaued Forrelation (`Z^{1[|Φ(f, g)| = 1/2]}`)**:
   For `W |0^m⟩ = α |0^m⟩ + β |⊥⟩` (`α = Φ(f, g)`, `α² + β² = 1`), the 3-round oblivious amplitude-amplification operator `Q = -W R₀ W^† R₀ W` (`R₀ = 2|0^m⟩⟨0^m| - I`, `6` queries) satisfies (`chebyshevT3Mat_orthogonal`, `chebyshevT3Mat_col0_decomp`):
   $$Q |0^m\rangle = (3 - 4\alpha^2)\alpha \, |0^m\rangle + (1 - 4\alpha^2)\beta \, |\perp\rangle.$$
   At `α = ±1/2` (`4α² = 1`), the orthogonal leakage `(1 - 4α²)β = 0` vanishes identically and `((3 - 4α²)α)² = 4α² = 1`; at `α = 0`, `Q |0^m⟩ = β |⊥⟩ ⊥ |0^m⟩`. Thus `(I₂ ⊗ Q^†) C_{|0^m⟩}(Z) (I₂ ⊗ Q)` implements `Z^{1[|Φ| = 1/2]}` with **`δ = 0` error and zero global phase** in `12` queries and `O(m)` `{H, T, CNOT}` gates (`chebyshev_T3_exact_amplification_yes`, `chebyshev_T3_exact_amplification_no`).

---

## 2. Analysis of Exact-to-Exact Space Collapse (`URASC(0, 0)`) vs. `URASC(0, 1/6)`

### 2.1 Structural Rigidity of `URASC(0, 0)` on Deutsch–Jozsa

Conjecture 1 of Folkertsma–Mertz–Strelchuk–Subramanian (`arXiv:2609.40144`, §1.3) asks specifically about **exact** (`δ = 0 → δ' = 0`) catalytic implementations. Comparing bounded-error (`δ' = 1/6`) and exact (`δ' = 0`) catalytic/DQC₁ query complexity on Deutsch–Jozsa exposes a sharp separation between polynomial relaxations and actual unitary circuits:

- **Why sensitivity approximate degree alone does not obstruct `δ' = 0` on Deutsch–Jozsa**:
  The real multilinear polynomial $q(x) = 2\bigl(N^{-1}\sum_{i=1}^N x_i\bigr)^2 - 1$ satisfies $\deg(q) = 2$, $\|q\|_\infty = 1$, $q(\pm 1^N) = +1$, $q(x) = -1$ on all balanced $x \in \Omega_{N/2}$, and $\max_i \|\partial_i q\|_\infty = 4(N-1)/N^2 < 4/N$. Hence $\widetilde{\deg}_0^{\mathrm{DQC1}}(\mathrm{DJ}) \le 8 = O(1)$, and bounded-error `DQC₁` decides Deutsch–Jozsa in $O(1)$ queries.
- **Why actual zero-error quantum catalytic / `DQC₁` circuits fail below $T = N$ at small $m$**:
  1. **Basis-State Convexity (`exact_catalytic_requires_every_basis_state`)**: On $\rho_0 = |0^s\rangle\langle 0^s| \otimes I_{2^c}/2^c$, acceptance probability $p(x) = 2^{-c}\sum_{\tau \in \{0,1\}^c} p_\tau(x)$ equals $1$ (resp. $0$) iff **every** computational-basis state $|\tau\rangle$ achieves $p_\tau(x) = 1$ (resp. $0$).
  2. **Half-Space Subspace Rigidity ($s = 1$, arbitrary $c$)**: Because $V_0 = |0\rangle \otimes \mathbb{C}^{2^c}$ has dimension $2^c = \tfrac{1}{2}\dim \mathcal{H}$, zero-error acceptance forces $U_{+1^N}(V_0) = U_{-1^N}(V_0) = W_1$ and $U_x(V_0) = W_1^\perp$ for **every** balanced $x \in \Omega_{N/2}$. Consequently, the $2^c \times 2^c$ block $A(x) := \Pi_0 U_{+1^N}^\dagger U_x \Pi_0$ (a matrix polynomial of degree $\le T$) must satisfy $A(+1^N) = I_{2^c}$, $A(-1^N) \in U(2^c)$, and **$A(x) = 0_{2^c \times 2^c}$ identically on $\Omega_{N/2}$**—whereas $W_x = H^{\otimes m}\operatorname{diag}(x)H^{\otimes m}$ only zeroes $\operatorname{diag}(W_x)$ while remaining unitary off the diagonal.
  3. **Johnson-Graph Phase Locking ($T < N$) and Unconditional $T \ge 2$ Bound**: For an exact catalytic unitary $B^{O_x} = e^{i\theta_x}(Z^{\mathrm{DJ}(x)} \otimes I_{2^c})$, any two balanced inputs $x, y \in \Omega_{N/2}$ at Hamming distance $2$ satisfy $\operatorname{rank}(B^{O_x} - B^{O_y}) \in \{0, 2^{c+1}\}$ while telescoping across $T$ controlled-phase queries gives $\operatorname{rank}(B^{O_x} - B^{O_y}) \le 2T \cdot (2^c / N)$. Thus **whenever $T < N$, connectivity of the Johnson graph $J(N, N/2)$ locks $e^{i\theta_x} \equiv e^{i\theta_0}$ across all $\binom{N}{N/2}$ balanced inputs**. Similarly, telescoping from $+1^N$ to $\Omega_{N/2}$ ($d_H = N/2$) gives $2^c = \operatorname{rank}(A(+1^N) - A(x_{\mathrm{bal}})) \le \frac{N}{2} \cdot T \cdot \frac{2^c}{N}$, proving $T \ge 2$ unconditionally for every $N \ge 2$ and every $c$ (complemented algebraically by `no_degree1_sym_matrix_dj`). Moreover, unitarity $A(x)^\dagger A(x) + C(x)^\dagger C(x) = I_{2^c}$ at Hamming weight $1$ forces $1 - 2^{-c}\|A(x^{(1)})\|_F^2 = 2^{-c}\|C(x^{(1)})\|_F^2 \le \operatorname{rank}(C(x^{(1)}))/2^c \le T/N$.
  4. **Exact Numerical Synthesis Certificates ($m = 1, 2, 3$; $N = 2, 4, 8$)**: Unrestricted analytic-gradient unitary optimization over $U(2^{1+c})$ shows that zero-error `DQC₁` and exact catalytic synthesis fail for all $T < N$ and succeed precisely at $T = N$:

| $m$ | $N = 2^m$ | $c$ | $T = 1$ | $T = 2$ | $T = 3$ | $T = 4$ | $T = 5$ | $T = 6$ | $T = 8$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 2 | 1 | err `1.000` (`fid 0.168`) | **`0.000` (`fid 1.000`)** | `0.000` | `0.000` | — | — | — |
| 2 | 4 | 2 | err `1.000` (`fid 0.035`) | err `0.531` (`fid 0.000`) | err `0.06699` (`fid 0.500`) | **`0.000` (`fid 1.000`)** | — | — | — |
| 2 | 4 | 3 | — | err `0.514` (`fid 0.000`) | err `0.06699` | — | — | — | — |
| 3 | 8 | 3 | — | err `1.029` | err `0.909` | err `0.608` | err `0.313` | err `0.228` | `→ 0` |

Notice at $m = 2, T = 3$, both $c = 2$ and $c = 3$ hit the identical $c$-independent algebraic bias-error barrier $(2 - \sqrt{3})/4 \approx 0.0669873$. Closing the analytical gap between the unconditional rank bound $T \ge 2$ (and $T < N$ phase locking) and the observed $T = N$ threshold is a crisp matrix-polynomial unitarity problem.

### 2.2 Attack Audit & Moment Matching on Signed Bent-Shift (`URASC(0, 1/6)`)

Testing every candidate `DQC₁` distinguisher on GL- and affine-masked Maiorana–McFarland Bent-Shift exposes three structural phenomena:

1. **Translation–Phase Duality (`walshCoeff_xorShift`)**:
   For $F_t(x) := F(x \oplus t)$, $\widehat{F_t}(y) = (-1)^{t \cdot y}\hat{F}(y) = G_t(y)$. Hence YES instances $(F_t, G_t)$ and NO instances $(F_0, G_t)$ share the **exact same** second oracle $G_t$ and differ solely by a hidden XOR translation $t \in \mathbb{F}_2^m$ on $F$.
2. **Quadratic Clifford Resonance vs. Cubic Maiorana–McFarland ($m \ge 6$)**:
   At $m \in \{2, 4\}$ ($k \in \{1, 2\}$), all bent functions have algebraic degree $2$ (`CZ` Clifford circuits), causing $M_s = H^{\otimes m} O_F H^{\otimes m} O_{G_s}$ to satisfy $M_s^3 = \pm I_{2^m}$ and $M_s^6 = +I_{2^m}$ on **both** YES ($s = 0$) and NO ($s \neq 0$), with the sign of $M^3$ randomized to mean $0$ under affine masking. At $m = 6$ ($k = 3$, cubic non-Clifford Maiorana–McFarland), $\operatorname{Tr}(M^3)/N$ is no longer $\pm 1$ (`mean +0.06` YES vs. `+0.15` NO, `std 0.265`).
3. **Unsigned Level-2 Leakage vs. Signed Level-3 Moment Matching**:
   - Without random signs ($\Phi \in \{0, +1\}$), $\Phi(F, G)$ itself provides a degree-2 correlation, giving held-out $T = 2$ `DQC₁` advantage $+0.501 \approx 1/\sqrt{4}$ at $N = 4$ and $+0.252 \approx 1/\sqrt{16}$ at $N = 16$.
   - Under **signed** Bent-Shift ($|\Phi(F, G)| \in \{0, 1\}$, i.e. $(\tau F, \sigma \hat{F})$ vs. $(\tau F, \sigma G_t)$ with $\tau, \sigma \sim \{\pm 1\}$, which our $4$-query clean circuit still implements with $\delta = 0$), **every Walsh–Fourier moment of total degree $1, 2, 3$ matches identically** between YES and NO' ($t \sim \mathbb{F}_2^m$, within TV distance $2^{-m}$ of $t \sim \mathbb{F}_2^m \setminus \{0\}$): odd $|A|$ or $|B|$ vanishes by sign symmetry, $|A| = 0$ or $|B| = 0$ cancels by identical marginals, and no pair $\{y_1, y_2\}$ of size $2$ has $y_1 \oplus y_2 = 0$. Held-out $T = 2$ `DQC₁` advantage at $N = 16$ collapses from $+0.252$ to $+0.032$.
   - *Exact analytic bottleneck for `URASC(0, 1/6)`*: At level $\ell = 4$ ($|A| = |B| = 2$), random GL/MM-masked signed Bent-Shift has Walsh moment discrepancy $\Theta(1/N)$, whereas Shao's sensitivity-polynomial relaxation (Proposition 5.4) bounds $L_{1,4}(p) = O(d^4 N)$—just barely cancelling $1/N$—even though the exact polynomial $\Phi(F, G)^2$ has off-promise coordinate sensitivity $\Theta(1/\sqrt{N})$ (requiring $T = \Omega(\sqrt{N})$). Tightening `DQC_s` level-4 Fourier growth to $o(N)$ for fixed $d$ (or establishing a plateaued GRZ restriction reduction) would immediately upgrade Theorem 14 to $\delta = 0$.

---

## 3. Cartography of Higher-Moment Impostors & the Universal 4-Design Barrier

For a finite subgroup $G \subset U(d)$ with projective image $\bar{G} = G / (G \cap U(1)I_d) \subset PU(d)$, the $k$-th frame potential
$$F_k(G) = \frac{1}{|\bar{G}|} \sum_{[U] \in \bar{G}} |\operatorname{Tr}(U)|^{2k} = \dim \operatorname{End}_G\!\bigl((\mathbb{C}^d)^{\otimes k}\bigr)$$
equals $F_k(\mathrm{Haar}_{U(d)}) = k!$ for $1 \le k \le d$ (and the Catalan numbers $C_k = \frac{1}{k+1}\binom{2k}{k} = 1, 2, 5, 14, 42, 132$ in $d = 2$) iff $G$ is an exact unitary $k$-design. Classical simulability mechanisms masquerade as Haar-random quantum dynamics up to a sharp moment $k_{\max}$ before snapping onto discrete algebraic invariants:

| Tier | Group / Anyon Family | Dim $d$ | $|\bar{G}|$ | Exact Moments $F_1, F_2, F_3, F_4$ (vs. Haar) | Snap Moment & Classical / Algebraic Mechanism | Lean Theorem |
|:---|:---|:---:|---:|:---|:---|:---|
| **$k = 1$** | $n$-qubit Pauli $\mathcal{P}_n$ | $2^n$ | $4^n$ | **$1$**, $4^n$, $16^n$, $64^n$ (Haar $1, 2, 6, 24$) | Snaps at **$k = 2$** ($4^n > 2$; signed-shift $2^n + 1 > 2$) | `pauli_exact_1design`, `pauli_snaps_at_k2` |
| **$k = 2$** | $r = 6$ Potts / Hesse $P\mathrm{Cl}_1(3)$ | $3$ | $216$ | **$1, 2$**, $7$, $40$ (Haar $1, 2, 6, 14^\dagger$) | Snaps at **$k = 3$** ($F_3 = 7 > 6$); Gross Wigner $\ge 0$ | `r6_qutrit_cl1_impostor_moments` |
| **$k = 2$** | $r = 6$ Potts / $m$-qutrit $P\mathrm{Cl}_m(3)$ ($m \ge 2$) | $3^m$ | $3^{2m}|\mathrm{Sp}_{2m}(\mathbb{F}_3)|$ | **$1, 2$**, $8$, $80$ (Haar $1, 2, 6, 24$) | Snaps at **$k = 3$** ($F_3 = 8 > 6$); affine $\mathrm{Sp}(2m, \mathbb{F}_3)$ | — |
| **$k = 3$** | $2$-qubit Clifford $P\mathrm{Cl}_2(2)$ | $4$ | $11{,}520$ | **$1, 2, 6$**, $29$ (Haar $1, 2, 6, 24$) | Snaps at **$k = 4$** ($F_4 = 29 > 24$); Gottesman–Knill + $M_2$ | `d4_clifford_and_witting_4design_barrier` |
| **$k = 3$** | $n$-qubit Clifford $P\mathrm{Cl}_n(2)$ ($n \ge 3$) & $\mathrm{Stab}(n)$ | $2^n$ | $2^{2n}|\mathrm{Sp}_{2n}(\mathbb{F}_2)|$ | **$1, 2, 6$**, $30$ (Haar $1, 2, 6, 24$) | Snaps at **$k = 4$** ($F_4 = 30 > 24$; state excess $6 \cdot 2^n(2^n+1)(2^n+2)(2^n-1) > 0$) | `clifford_stabilizer_exact_3design`, `clifford_stabilizer_snaps_at_k4` |
| **$k = 3$** | Witting / Burkhardt $\mathrm{PSp}(4, \mathbb{F}_3)$ | $4$ | $25{,}920$ | **$1, 2, 6$**, $25$ (Haar $1, 2, 6, 24$) | Closest finite $d \ge 3$ group to a 4-design (**$F_4 = 25 = 4! + 1$**) | `d4_clifford_and_witting_4design_barrier` |
| **$k = 3$ ($d=2$)** | Binary octahedral $2O = P\mathrm{Cl}_1(2)$ | $2$ | $24$ | **$1, 2, 5$**, $15$ (Haar $C_{1..4} = 1, 2, 5, 14$) | Snaps at **$k = 4$** ($F_4 = 15 = C_4 + 1$) | `twoO_exact_3design_snaps_k4` |
| **$k = 5$ ($d=2$)** | Binary icosahedral $2I \subset SU(2)$ | $2$ | $60$ | **$1, 2, 5, 14, 42$**, $133$ (Haar $C_{1..6} = 1, 2, 5, 14, 42, 132$) | Exact **5-design** via Lucas cancellation in $\mathbb{Z}[\varphi]$; snaps at **$k = 6$** ($133 = C_6 + 1$) | `twoI_exact_5design_and_k6_snap_zphi` |

*(† Note: for $d = 3$ at $k = 4 > d$, $F_4(\mathrm{Haar}_{U(3)}) = 23$, whereas for $d \ge 4$, $F_4(\mathrm{Haar}_{U(d)}) = 24$.)*

### Key Structural Takeaways

1. **Why Stabilizer Magic $M_2$ Lives Precisely at $k = 4$**:
   For pure $n$-qubit stabilizer states $\mathrm{Stab}(n)$, the exact $k$-th overlap moment is
   $$\mathbb{E}_{\psi \in \mathrm{Stab}(n)}\!\bigl[|\langle 0^n | \psi \rangle|^{2k}\bigr] = \frac{\prod_{i=0}^{k-2}(2^i + 1)}{2^n \prod_{i=0}^{k-2}(2^n + 2^i)}$$
   versus Haar $\frac{k!}{\prod_{j=0}^{k-1}(2^n + j)}$. Because the shifts $(0, 2^0, 2^1) = (0, 1, 2)$ coincide identically with $(0, 1, 2)$ for $k \in \{1, 2, 3\}$ and diverge for the first time at $k = 4$ ($2^2 = 4 \neq 3$, numerator $1 \cdot 2 \cdot 3 \cdot 5 = 30 \neq 24$), every moment below $k = 4$ is blind to stabilizer structure, while $k = 4$ detects the $[4, 2, 2]$ CSS code projector underlying stabilizer Rényi-2 magic $M_2$ (`clifford_stabilizer_snaps_at_k4`).
2. **The Universal $d \ge 3$ Finite-Group 4-Design Barrier**:
   Whereas $d = 2$ admits the exceptional icosahedral 5-design $2I \subset SU(2)$ (`twoI_exact_5design_and_k6_snap_zphi`, verified algebraically in $\mathbb{Z}[\varphi]$ via $12((\varphi^2)^k + (\bar{\varphi}^2)^k) = 12 L_{2k}$), by the Bannai–Nebe–Venkov / Zhu–Kueng–Grassl–Gross classification **no finite subgroup of $U(d)$ for $d \ge 3$ is a unitary 4-design** ($F_4(G) \ge 25 > 24$, saturated by Witting $\mathrm{PSp}(4, \mathbb{F}_3)$ in $d = 4$). Crossing $k = 4$ with $F_4 = 24$ in $d \ge 3$ (as in `{Clifford, T}`, $r = 5$ Fibonacci anyons, and $r = 7$ Temperley–Lieb braids) unconditionally forces infinite projective order and topological density in $PSU(d)$.
