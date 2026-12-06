# pvp — Algebraic, Spectral, & Catalytic Probes at the `P` vs. `PromiseBQP` Boundary

**`pvp`** is an adversarial mathematical laboratory and zero-`sorry` **Lean 4** formalization suite investigating the exact structural fault lines between classical reversible/catalytic computation (`P`, `CL`, `CLP`) and quantum interference (`PromiseBQP`, `QCL`, `DQC1`).

Rather than relying on asymptotic Turing-machine folklore or black-box oracle intuitions, every hypothesis in this repository is tested in **exact finite rings** ($\mathbb{Z}[1/\sqrt{2}]$ and $\mathbb{Z}[\zeta_{10}]$), stress-tested by automated red-vs-blue **Player-vs-Player (PvP)** dequantizer/obstruction loops (`numpy`, `scipy`, `z3-solver`), and refereed by **Lean 4.36.0** (`lean/PvPCore/`, zero external dependencies, zero `sorry`s, `#print axioms`-audited).

---

## Core Findings & Unveiled Landscape

### 1. Five Suspected Boundaries That *Do Not* Separate `P` from `PromiseBQP`
Across our eight executable modules and mechanized Lean proofs, five intuitive explanations for quantum advantage collapse under inspection:

| Suspected Cause | Why It Fails to Separate `P` from `PromiseBQP` | Module / Report |
| :--- | :--- | :--- |
| **Reversibility & Conservation** | Classical `{Toffoli, CNOT, X}` circuits are norm-preserving orthogonal permutations $S_{2^n} \subset O(2^n, \mathbb{R})$ (`RevP = P`). | `dyadic.py`, `Dyadic.lean` |
| **Complex Phases $i$** | Universal `BQP` lives entirely inside exact dyadic matrices $2^{-k}(A + B\sqrt{2})$ over $\mathbb{Z}[1/\sqrt{2}]$. | `dyadic.py`, `Dyadic.lean` |
| **Krylov Subspace Dimension** | Every $(T+1)2^n$-dim `PromiseBQP`-complete Feynman–Kitaev / HHL matrix $A_{\mathrm{FK}}$ **already has polynomial Krylov dimension $\le 2(T+1)$**, concentrating all $2^n$-path hardness into a single Lanczos scalar $\alpha_T = \frac{\gamma}{c} p$. | `qlsp_chebyshev.py`, [notes/qlsp_chebyshev_findings.md](notes/qlsp_chebyshev_findings.md) |
| **Multiway Non-Confluence** | Global confluence (Newman's Lemma) kills only $H_1 = 0$. Inside 100% confluent rewrite systems with $O(1)$ classical normal forms, **Squier 2-spheres** $S \in H_2(D(R), \mathbb{Z}_2)$ sustain Z3-certified cohomological frustration $[\varepsilon] \neq 0 \in H^2$, and Knuth–Bendix completion can explode quantum echo Schmidt rank to $4^{n/2}$. | `multiway_squier.py`, [notes/multiway_squier_findings.md](notes/multiway_squier_findings.md) |
| **Borrowed Catalytic Space** | While logspace quantum algebra compresses into classical catalytic logspace ($\mathsf{PromiseBQL} \subseteq \mathsf{PromiseCLP}$), general non-Clifford quantum trees hit an **unconditional Clean-Purity Wall** ($s \ge h+1$ exact; $T^2 \cdot 2^s = \Omega(2^{n/2})$ bounded-error) regardless of catalyst size $c$. | `catalytic_probe.py`, `SensitivityBounds.lean`, [notes/catalytic_findings.md](notes/catalytic_findings.md) |

---

### 2. Highlighted Theorems & Constructive Discoveries

1. **Quantum vs. Classical Catalytic Space (`catalytic_probe.py`, `Catalytic.lean`, `SensitivityBounds.lean`)**:
   - **Constructive $O(1)$-Qubit Quantum Catalytic `AND` Tree (`ch_commutator_s1_c1`)**: Using Controlled-Hadamard $W = (H\otimes I)\mathrm{CH}(H\otimes I) \in O(4, \mathbb{Z}[1/\sqrt{2}])$, a 4-query commutator computes exact phase-free $X^{x_1 x_2} \otimes I_2$ at $s=1, c=1$ (where classical $S_4 = \mathrm{AGL}(2,\mathbb{F}_2)$ provably fails), evaluating arbitrary height-$h$ classical binary `AND` trees in **2 total qubits**.
   - **Clean-Space Hessian Monogamy (`Theorem A3` / `no_s1_catalytic_quantum_or_hessian_int`)**: For *any* circuit with $s$ clean qubits, *arbitrary* $c \ge 0$ catalytic qubits, and *arbitrary* query count $q$ satisfying exact catalytic restoration, any rank-$r$ clean measurement $F(x)$ satisfies $\operatorname{rank}_{\mathbb{R}} H_F(x_0) \le 2r \le 2(2^s - 1)$ at every zero $F(x_0)=0$—forcing **$s \ge h + 1$ clean qubits** on height-$h$ binary Quantum OR trees (zero catalytic compression!).
   - **Bounded-Error & Correlated-Catalysis Trade-Off (`bqcspace_forrelation_tradeoff_nat`)**: Extending tracial sensitivity approximate degree (`arXiv:2611.26231`) to $s$ clean qubits + $c$ mixed/catalytic qubits proves $L_{1,2}(p) \le T^2 \cdot 2^s$, forcing **$T^2 \cdot 2^s = \Omega(2^{n/2})$** on 2-Forrelation and **$T \cdot 2^s = \Omega(2^n)$** on $\mathrm{OR}_{2^n}$ (even when $n - s$ oracle input wires are supplied directly by the catalytic register!). In the wide linear-gate regime $t = \Theta(n)$ (where classical `TIME[t]` compresses to $O(\sqrt{t\log t})$ space), this yields an unconditional relativized barrier $\mathsf{BQTIME}[t]^O \not\subseteq \mathsf{BQCSPACE}[o(t), \infty]^O$.
   - **Specht Decoupling & `DQC1_Toffoli = PromiseBPP` (`Theorems B1–B3`)**: Classical permutations $P \in S_{2^{s+c}}$ keep $P^T(Z_0 \otimes I)P$ diagonal, lock the $(2^c-1)$-dim Specht zero-sum sector to the uniform sector, and decouple Specht modes completely under catalytic output invariance.

2. **Temperley–Lieb $TL_n(\phi)/\langle JW_4 \rangle$ & Galois Hyperbolic Dualization (`tl_fib.py`, `tl_probe.py`, `GoldenTL.lean`)**:
   - **Exact Algebraic-Integer $JW_4$**: At $\delta = \phi = \frac{1+\sqrt{5}}{2}$ ($r=5$, level $k=3$), quantum dimensions $(\Delta_0\dots\Delta_4) = (1, \phi, \phi, 1, 0)$ make $\Delta_1, \Delta_2, \Delta_3$ *units* in $\mathbb{Z}[\phi] \subset \mathbb{Z}[\zeta_{10}]$, so every braid image and the 4-strand Jones–Wenzl projector $JW_4$ have exact integer coordinates in $\mathbb{Z}[\zeta_{10}]$.
   - **Four-Tier Braid Kernel Separation**: $\{1\} \subsetneq \langle\!\langle \sigma_1^{10} \rangle\!\rangle \subsetneq \ker(\rho_{TL_n}) \subsetneq \ker(\rho_{\mathrm{Fib}_n}) \subsetneq \mathrm{NearKer}_\varepsilon(\mathrm{Fib}_n)$, witnessed by the 5-strand non-semisimple Jordan block $(\Delta_5^2)^5 = \mathbf{1} + N$ ($N \neq 0, N^2 = 0$ in $TL_5(\phi)$, collapsing to $I$ only modulo $JW_4 = 0$).
   - **Galois Hyperbolic Obstruction (`galoisTau`)**: $\tau : \zeta_{10} \mapsto \zeta_{10}^3$ ($\phi \mapsto -\phi^{-1}$) maps compact $SU(2)_3$ onto the discrete hyperbolic triangle group $\Delta(2,3,10) \subset SU(1,1)$, forcing $|\tau(\mathrm{tr}_{2D}(w)) - 2| \ge \varepsilon^{-2}$ (infinite order) on every non-exact $\varepsilon$-near-identity while operator entanglement saturates volume law $\chi_{\max}(n) = \min(F_{c+2}^2, F_{2r+1}) = \Theta(\phi^n)$.

3. **White-Box Dequantizer vs. Obfuscator PvP & Kloosterman–Schoof Forrelation (`whitebox_pvp.py`, `kloosterman_triple.py`)**:
   - **Cracking Maiorana–McFarland vs. Surviving Spreads**: Linearly obfuscated Maiorana–McFarland Feistel Forrelation ($\Phi = 1.0$, exponential stabilizer rank) collapses in **`5.0 ms` at $n=14$** via a white-box DAG linear-cone analyzer + our exact Coset-Collapse `BPP` reduction; countered by 2-share ISW masking and **Dillon Partial Spreads $\mathcal{PS}_{ap}$** over $\mathbb{F}_{2^m}$.
   - **Kloosterman–Schoof Elliptic-Curve Forrelation**: Even at **odd prime $n$** (zero subfields, zero partial spreads!), setting $f(z) = (-1)^{\mathrm{Tr}(z^{2^n-2})}$ and $g(y) = \mathrm{sgn}(\#E_{b^2}(\mathbb{F}_{2^n}) - 2^n)$ (computable in deterministic $\mathrm{poly}(n)$ gates via Schoof / Satoh $2$-adic AGM by Lachaud–Wolfmann) achieves Sato–Tate Forrelation $\Phi_{f,g} \to \frac{8}{3\pi} \approx \mathbf{0.8488 > 2/3}$ with **exhaustively zero flat 2-planes** (`0 / 1,953` at $n=6$; `0 / 8,001` at prime $n=7$; `0 / 32,385` at $n=8$).
   - **Triple-Island Functional $\Psi_{\mathsf{BQP}}(U)$**: $\mathrm{Branching}(U) \cdot M_2(U) \cdot \mathrm{MajoranaLeakage}(U)$ vanishes identically across **all three** classical `P`-simulable gate classes (Reversible MASA, Cliffords, and 1D Matchgates) while turning strictly positive on universal `PromiseBQP` unitaries.

4. **Finitary Geometry of Interaction & Directional Oracles (`goi.py`, `goi_monotone.py`, `FinGoI.lean`)**:
   - **Zero-Branching Sub-Permutation Closure (`execGoINat_isSubPerm`)**: Mechanically proved in Lean 4 and Z3 that `{0,1}` sub-permutations are closed under `Ex(U, A)` (`sde = 0`, row/col sum $\le 1$), while exposing the nilpotent cycle-trace trap ($\mathrm{tr}(M^k) = 0$ identically when $M^K = 0$).
   - **Directional Oracle Weingarten Ceiling**: Any 2-query forward-only contractive conduct $A \otimes I_m$ approximates the reflective echo $A^T B A$ over $O(d)$ with fidelity at most $\frac{2(d+1)}{(d-1)(d+2)} = O(1/d)$ vs. `1.0` with $A \oplus A^T$.
   - **CEGIS $\pm 1/6$-Robust Monotones**: Falsifies `nuclear_norm`, `gamma2_norm`, `hamming_lipschitz`, and `dyadic_sde`, while certifying `l1_row_norm` ($\ge \frac{5}{6} 2^{n/2}$) and Frobenius distance to sub-permutations ($\ge 5/6$).

---

## Repository Layout

```text
├── src/pvp_core/
│   ├── dyadic.py               # Exact Giles-Selinger Z[1/sqrt(2)] scalars, matrices, and gates
│   ├── goi.py                  # Block-partitioned FinGoI Schur execution & DQC1 normalized trace
│   ├── tl_fib.py               # Exact Z[zeta_10], Catalan TL_n(phi), JW_4, & A_4 FibonacciRep
│   ├── tl_probe.py             # Golden-chain MPO, Dehornoy, symbolic TL normalizer, Galois witnesses
│   ├── catalytic_probe.py      # QCL CH-commutators, Hessian monogamy, Z3 Specht decoupling
│   ├── goi_monotone.py         # Redheffer Comp(U,V), Weingarten A vs A^T bounds, CEGIS monotones
│   ├── whitebox_pvp.py         # White-box Forrelation (MM, ISW, Dillon PS_ap) & Loschmidt echoes
│   ├── qlsp_chebyshev.py       # HHL Krylov <= 2(T+1) Lanczos anatomy & Chebyshev phase diagram
│   ├── multiway_squier.py      # Squier H_2 spheres, Z3 MUS cohomology, DyadicMat walks, KB surgery
│   └── kloosterman_triple.py   # Kloosterman-Schoof elliptic-curve Forrelation & Psi_BQP functional
├── lean/
│   ├── PvPCore.lean            # Root Lean 4.36.0 entry point (zero external deps, zero sorrys)
│   └── PvPCore/
│       ├── Dyadic.lean         # Z[1/sqrt(2)] ring laws & orthogonality of H, X, Z, CNOT, Toffoli
│       ├── GoldenTL.lean       # Z[zeta_10], JW_4 q-dim units, galoisTau, Kauffman-Artin braids
│       ├── FinGoI.lean         # Nilpotent trace trap, SubPerm closure, 1-query phase blindness
│       ├── Catalytic.lean      # Perm DQC1 cardinality collapse, fiber rigidity, ctrlH4 witness
│       ├── SensitivityBounds.lean # Jacobian Gram monogamy & BQCSPACE[s,c] Forrelation/OR bounds
│       └── AxiomAudit.lean     # #print axioms audit across all 57+ flagship theorems
├── notes/                      # Detailed mathematical proofs, Z3 certificates, and tables
├── experiments/                # Standalone benchmark drivers
└── tests/                      # Deterministic verification suites for every module
```

---

## Verification

Requires Python $\ge 3.11$ (`numpy`, `scipy`, `z3-solver`) and Lean `4.36.0` (`lake`):

```bash
PYTHONPATH=src python3 tests/test_core.py
PYTHONPATH=src python3 tests/test_tl_probe.py
PYTHONPATH=src python3 tests/test_catalytic_probe.py
PYTHONPATH=src python3 tests/test_goi_monotone.py
PYTHONPATH=src python3 tests/test_whitebox_pvp.py
PYTHONPATH=src python3 tests/test_qlsp_chebyshev.py
PYTHONPATH=src python3 tests/test_multiway_squier.py
PYTHONPATH=src python3 tests/test_kloosterman_triple.py

cd lean && lake build
```
