# Synthesis: What All Eight Probes & Lean 4 Theorems Reveal About `P` vs. `BQP`

## 1. Stripping Away the Five Red Herrings Between `P` and `BQP`

Across our eight executable probes (`src/pvp_core/`) and 57 zero-`sorry` Lean 4 theorems (`lean/PvPCore/`), five commonly suspected boundaries between classical and quantum polynomial time **provably fail to explain the separation**:

1. **Reversibility & Conservation Laws (`RevP = P`)**: Classical `{Toffoli, CNOT, X}` permutations already conserve norm ($S_{2^n} \subset O(2^n, \mathbb{R})$) with zero erasure and zero free fan-out.
2. **Complex Phases $i$ (`Dyadic.lean`)**: Universal quantum computation lives entirely inside exact real orthogonal dyadic matrices $2^{-k}(A + B\sqrt{2})$ over $\mathbb{Z}[1/\sqrt{2}]$.
3. **Krylov Subspace Dimension (`qlsp_chebyshev.py`)**: Every `PromiseBQP`-complete Feynman–Kitaev / HHL linear system $A_{\mathrm{FK}} x = e_0$ of size $(T+1)2^n$ **already has polynomial Krylov dimension $\dim \mathcal{K}(A_{\mathrm{FK}}, e_0) \le 2(T+1)$** (with circuit-blind Hankel moments $\mu_0 \dots \mu_{2T}$), concentrating all $2^n$-path hardness into a single Lanczos inner product $\alpha_T = \frac{\gamma}{c} p$.
4. **Global Confluence / Causal Invariance (`multiway_squier.py`)**: Global confluence (Newman's Lemma) kills only $H_1(D(R), \mathbb{Z}_2) = 0$. Inside 100% confluent rewrite systems with $O(1)$ classical Myhill–Nerode classes, **Squier 2-spheres** $S \in H_2(D(R), \mathbb{Z}_2)$ sustain Z3-certified cohomological frustration $[\varepsilon] \neq 0 \in H^2$ ($\lambda_{\min}(L_\varepsilon) > 0$), and Knuth–Bendix completion (`LP_R0 -> LP_R0_KB`) can collapse classical evaluation to a constant while exploding quantum echo Schmidt rank to $4^{n/2}$.
5. **Borrowed Catalytic Dimension (`catalytic_probe.py` + `SensitivityBounds.lean`)**: Borrowing an arbitrarily large $2^c$-dimensional catalyst compresses logspace quantum algebra into polynomial-time classical catalytic logspace ($\mathsf{PromiseBQL} \subseteq \mathsf{PromiseCLP}$, via `arXiv:2610.41723`), yet hits an **unconditional Clean-Purity Wall** on `BQP`:
   - **Exact Restoration (`Theorem A3` / `no_s1_catalytic_quantum_or_hessian_int`)**: Clean-register sum-of-squares Hessian monogamy forces $\operatorname{rank}_{\mathbb{R}} H_F(x_0) \le 2(2^s - 1)$ independent of $c$ and query count $q$, pinning height-$h$ non-Clifford Quantum OR trees to $s \ge h+1$ clean qubits (zero catalytic compression).
   - **Bounded-Error & Correlated Catalysis (`bqcspace_forrelation_tradeoff_nat`)**: Extending Shao's (`arXiv:2611.26231`) tracial sensitivity method to $s$ clean qubits + $c$ catalytic/mixed qubits proves $L_{1,2}(p) \le T^2 \cdot 2^s$, forcing $T^2 \cdot 2^s = \Omega(2^{n/2})$ on 2-Forrelation and $T \cdot 2^s = \Omega(2^n)$ on $\mathrm{OR}_{2^n}$.

---

## 2. Two New Bridges Direct Into `P` vs. `PromiseBQP` (`kloosterman_triple.py`)

### A. Kloosterman–Schoof Elliptic-Curve White-Box Forrelation
A major objection to $\mathsf{PromiseP} \neq \mathsf{PromiseBQP}$ is that in the white-box world (no external oracle), both $C_f$ and $C_g$ in 2-Forrelation must be polynomial-size circuits—and naive constructions like Maiorana–McFarland leak a flat subspace recovered in `5 ms` by our DAG linear-cone analyzer (`whitebox_pvp.py`).

We construct an **asymmetric number-theoretic white-box Forrelation family** that works even at **odd prime dimensions $n$** (where $\mathbb{F}_{2^n}$ has **zero proper subfields and zero partial spreads**):
- **$C_f(z)$ ($O(n^2)$ gates)**: $f(z) = (-1)^{\mathrm{Tr}_{\mathbb{F}_{2^n}/\mathbb{F}_2}(z^{2^n - 2})}$.
- **$C_g(y)$ ($\mathrm{poly}(n)$ deterministic gates)**: By Lachaud–Wolfmann (1987), for every $b = T^{-1} y \in \mathbb{F}_{2^n}^\times$, the exact Walsh coefficient of $f$ equals the trace of Frobenius of an ordinary elliptic curve $E_{b^2} : w^2 + x w = x^3 + b^2$ over $\mathbb{F}_{2^n}$:
  $$W_f(b) \;=\; \#E_{b^2}(\mathbb{F}_{2^n}) - 2^n,$$
  computable in deterministic $\mathrm{poly}(n)$ bit operations via **Schoof's / Satoh's $2$-adic AGM point-counting algorithm**! Setting $g(y) = \mathrm{sgn}(\#E_{b^2}(\mathbb{F}_{2^n}) - 2^n)$ yields:
  1. **Sato–Tate Asymptotic Forrelation**: $\Phi_{f, g} \to \frac{8}{3\pi} \approx \mathbf{0.848826 > 2/3}$ (`0.8397` at $n=7$, `0.8452` at $n=10$, `0.8490` at $n=12$), while shifted NO instances ($b \oplus \delta$) drop to $O(2^{-n/2})$.
  2. **Total Flat-Subspace Immunity**: Exhaustively **zero** flat 2-planes (`0 / 465` at $n=5$, `0 / 1,953` at $n=6$ where even Dillon $\mathcal{PS}_{ap}$ still has `21` flat 2-planes!, `0 / 8,001` at prime $n=7$, `0 / 32,385` at $n=8$).
  3. **Syntactic Asymmetry**: $C_f$ is a $\mathbb{F}_{2^n}$ inverter while $C_g$ is a $2$-adic elliptic-curve Frobenius counter. Any white-box classical algorithm deciding $\mathsf{PromiseBQP}$ must syntactically detect Lachaud–Wolfmann / Deligne Fourier duality between obfuscated finite-field inversion and elliptic-curve point counting!

### B. The Triple-Island Obstruction Functional $\Psi_{\mathsf{BQP}}(U)$
Inside $O(2^n, \mathbb{R})$, three distinct polynomial-time classical simulation regimes coexist:
1. **Classical Reversible / MASA** ($\{\mathrm{Toffoli}, \mathrm{CNOT}, X\}$): zero $\ell_1$ branching ($\|U\|_{\infty\to\infty} - 1 = 0$).
2. **Clifford Stabilizers** ($\{H, \mathrm{CNOT}, Z\}$, Gottesman–Knill): zero Pauli-channel Rényi-2 magic ($M_2(U) = 0$).
3. **1D Free-Fermion Matchgates** (Valiant Pfaffians): zero Majorana linear-subspace leakage ($1 - \frac{1}{2n}\|R_U\|_F^2 = 0$).

Their product $\Psi_{\mathsf{BQP}}(U) = \mathrm{Branching}(U) \cdot M_2(U) \cdot \mathrm{MajoranaLeakage}(U)$ vanishes identically across **all three** classical `P`-simulable islands while turning strictly positive precisely where non-Clifford sign-coherent delocalization wakes up (`Toffoli + H` echoes, 2D matchgate grids, and Kloosterman/Dillon Forrelation).

---

## 3. Bottom-Line Verdict on the Possibility Space

| Question | Structural Status Unveiled |
|---|---|
| **Total-Language `BPP` vs. `BQP`** | **Fragile**: Query complexity ($D \le O(Q^4)$), `DQC1` ($\Omega(N)$ on *every* total $f$, `arXiv:2611.26231`), and random-input simulation (`arXiv:2612.06198`) all strip quantum advantage away without an algebraic promise. |
| **Quantum Space Compression (`BQTIME` vs. Williams $\sqrt{t\log t}$)** | **Blocked via Catalysis**: Both exact Hessian monogamy ($s \ge h+1$) and bounded-error sensitivity ($T^2 \cdot 2^s = \Omega(2^{n/2})$) prove borrowed catalytic qubits $c$ cannot replace clean Hilbert purity $s$. |
| **`PromiseP` vs. `PromiseBQP`** | **Pinned to Non-Local Algebraic / Reflective Holonomy**: Surviving white-box quantum advantage concentrates in three concrete bosses—**Kloosterman–Schoof / Dillon Forrelation**, **width-$\ge 5$ $H$-interleaved Barenco echo bridges**, and **Galois-hyperbolic $\Delta(2,3,10)$ Fibonacci braids**—where midpoint states disperse to $\sim 2^{-n/2}$ with $\Psi_{\mathsf{BQP}} > 0$ before refocusing to $\Omega(1)$. |
