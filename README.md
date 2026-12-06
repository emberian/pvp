# pvp — Algebraic, Spectral, & Catalytic Probes at the `P` vs. `PromiseBQP` Boundary

**`pvp`** is an adversarial mathematical laboratory, standalone complexity-theory paper, and zero-`sorry` **Lean 4.36.0** formalization suite investigating the exact structural fault lines between classical reversible/catalytic computation (`P`, `CL`, `CLP`) and quantum interference (`PromiseBQP`, `BQCSPACE`, `DQC1`).

Every hypothesis in this repository is constructed in **exact finite rings** ($\mathbb{Z}[1/\sqrt{2}]$ and $\mathbb{Z}[\zeta_{10}]$), stress-tested by automated red-vs-blue **Player-vs-Player (PvP)** dequantizer/obstruction loops (`numpy`, `scipy`, `z3-solver`), and refereed by **Lean 4.36.0** (`lean/PvPCore/`, zero external dependencies, zero `sorry`s, **`162` flagship theorems** verified via `#print axioms` in `PvPCore/AxiomAudit.lean`).

---

## Standalone Paper (`paper/`)

- **[Clean-Purity Monogamy and the Relativized Failure of Quantum Catalytic Space Collapse](paper/quantum_catalytic_space_monogamy.pdf)** ([source `.typ`](paper/quantum_catalytic_space_monogamy.typ), [`refs.bib`](paper/refs.bib))
  - Resolves the black-box/relativized form of **Conjecture 1 (Space Collapse)** of Folkertsma, Mertz, Strelchuk, and Subramanian (`arXiv:2609.40144`, Sept 2026): while Clifford, semi-Clifford, and fixed-level $\mathcal{C}_k$ circuits compress to $s = 0$ clean auxiliary qubits, universal quantum circuits obey **Clean-Purity Monogamy**—forcing $s \ge h + 1$ clean qubits in exact unitary restoration (`CatalyticMonogamy.lean`) and $T^2 \cdot 2^s = \Omega(2^{m/2})$ on bounded-error $2$-Forrelation even when $m - s$ oracle wires are supplied directly by an arbitrarily large $c$-qubit catalyst (`SensitivityBounds.lean`).
  - Proves that Williams's classical $\mathsf{TIME}[t] \subseteq \mathsf{SPACE}[O(\sqrt{t \log t})]$ (`arXiv:2502.17779`) cannot relativize to wide linear-gate quantum circuits ($\mathsf{BQTIME}[t]^O \not\subseteq \mathsf{BQCSPACE}[o(t), \infty]^O$), while constructing a 2-qubit ($s=1, c=1$) `CH`-commutator over $O(4, \mathbb{Z}[1/\sqrt{2}])$ that evaluates arbitrary height-$h$ classical `AND` trees with exact Pauli restoration (`chAndTree_correct`).

---

## 1. Executive Thesis: Five Eliminated Red Herrings

Across our thirteen executable Python/Z3 modules and nine Lean 4 modules, five intuitive explanations for quantum advantage provably fail to separate `P` from `PromiseBQP`:

| Suspected Cause | Why It Fails to Separate `P` from `PromiseBQP` | Verified Modules |
| :--- | :--- | :--- |
| **Reversibility & Conservation** | Classical `{Toffoli, CNOT, X}` circuits are norm-preserving orthogonal permutations $S_{2^n} \subset O(2^n, \mathbb{R})$ (`RevP = P`). | `dyadic.py`, `Dyadic.lean` |
| **Complex Phases $i$** | Universal `BQP` embeds into real dyadic orthogonal matrices $2^{-k}(A + B\sqrt{2})$ over $\mathbb{Z}[1/\sqrt{2}]$, including synthetic magnetic-flux COE $\to$ CUE crossovers via skew-symmetric $J = XZ$. | `dyadic.py`, `two_masa_jarzynski.py`, `Dyadic.lean` |
| **Krylov Subspace Dimension & Low Moments** | Every $(T+1)2^n$-dim `PromiseBQP`-complete Feynman–Kitaev / HHL matrix $A_{\mathrm{FK}}$ **already collapses to Krylov dimension $\le 2(T+1)$**, and *all* Hankel moments $m \le 2T$ are **identically gate-blind** (`((A)^ {2T+1})_{0,0} = p`). | `qlsp_chebyshev.py`, `KrylovSquier.lean` |
| **1D Multiway Non-Confluence** | Global confluence (Newman's Lemma) kills only $H_1 = 0$. Inside 100% confluent rewrite systems with $O(1)$ classical normal forms, **Squier 2-spheres** $S \in H_2(\mathcal{D}, \mathbb{Z}_2)$ carry frustrated discrete 2-group holonomy $[\varepsilon] \neq 0 \in H^2$ (`Idemp("aaaa")`), and Knuth–Bendix completion explodes quantum echo Schmidt rank to $4^{n/2}$. | `multiway_squier.py`, `KrylovSquier.lean` |
| **Borrowed Catalytic Space** | Logspace quantum linear algebra collapses into classical catalytic logspace ($\mathsf{PromiseBQL} \subseteq \mathsf{PromiseCLP}$ via `arXiv:2610.41723`), while universal non-Clifford fan-in hits the unconditional **Clean-Purity Wall** ($s \ge h+1$ exact; $T^2 2^s = \Omega(2^{m/2})$ bounded-error) for all $c \ge 0$. | `catalytic_probe.py`, `CatalyticMonogamy.lean`, `SensitivityBounds.lean` |

---

## 2. Machine-Checked Lean 4.36.0 Kernel (`lean/PvPCore` — `162` Audited Theorems)

`lean/PvPCore` compiles in seconds under pure Lean `4.36.0` (`Init`/`Std`, **zero external dependencies**, **zero `sorryAx`**):

1. **`Dyadic.lean` & `FinGoI.lean`**: Exact $\mathbb{Z}[1/\sqrt{2}]$ ring closure (`mixed_parity_sum_closed`), orthogonality of `{H, X, Z, CNOT, Toffoli}`, nilpotent GoI trace trap (`strictlyLower_trace_pow_zero`), `{0,1}` sub-permutation execution closure (`execGoINat_isSubPerm`), and arbitrary-ancilla classical 1-query phase blindness (`no_classical_subperm_separates_I2_vs_Z_1q`).
2. **`Catalytic.lean`, `SensitivityBounds.lean`, & `CatalyticMonogamy.lean`**: Classical `DQC1` cardinality collapse, constructive Bareiss/Schur arbitrary-rank $r \times (r+1)$ integer kernel & Hessian monogamy (`exists_nonzero_kernel_int`, `quantum_or_tree_clean_space_bound`: $s \ge h+1$, zero `Classical.choice`), BCKLS disjoint trajectories (`bckls_expected_halting_time_le`: $\sum_\tau T(\tau) \le S C$), Specht decoupling, exact $s=1, c=1$ `CH`-commutator `AND` tree (`chAndTree_correct`), and bounded-error `BQCSPACE[s, c]` $2$-Forrelation/$\mathrm{OR}_N$ bounds (`bqcspace_forrelation_tradeoff_nat`).
3. **`GoldenTL.lean`, `GaloisJW4.lean`, & `Crystallographic.lean`**: Exact $\mathbb{Z}[\zeta_{10}]$ & $\mathbb{Z}[\phi]$ rings, constructive mod-5 norm anisotropy (`norm_eq_zero_iff`), hyperbolic norm-product floor (`galois_hyperbolic_floor`: $\lvert N(\mathrm{tr}-2)\rvert \ge 1$), $SU(2) \leftrightarrow SU(1,1)$ Hermitian form duality, universal $\sigma_i^{10} = 1$, **full 14-diagram Catalan $TL_4(\phi)$ planar multiplication** certifying $JW_4^2 = JW_4$, $e_i JW_4 = 0$, and Markov radical membership (`jw4_in_markov_radical`), and the **Master Crystallographic Dichotomy** (`crystallographic_all_levels_dichotomy`: across *all* $r \ge 3$, $\delta_r^2 \in \mathbb{Q} \cap (0,4) \iff (r, \delta_r^2) \in \{(3,1), (4,2), (6,3)\}$) with ordered-ring $SU(p, q)$ signature-flip theorems at $r = 5, 7, 8$.
4. **`KrylovSquier.lean`**: $(T+1)N$ Feynman–Kitaev closure inside the $\le 2(T+1)$-dimensional 2-projector Krylov chain (`fk_history_conjugated_krylov_invariant`), complete $m \le 2T$ Hankel gate-blindness (`hhl_hankel_blind_le_two_T`) with first split $= p$ at $2T+1$, decidable Squier $H^2(\mathcal{D}, \mathbb{Z}_2)$ coboundary obstruction (`idemp_a4_frustrated_witness`), and orthogonal `Dyadic` scalar-curvature connection no-go (`frustrated_sphere_no_orthogonal_dyadic_connection`).

---

## 3. The White-Box `PromiseBQP` Gauntlet & Two-MASA Normalizer Theory

- **Maiorana–McFarland Crack $\to$ Dillon $\mathcal{PS}_{\mathrm{ap}}$ $\to$ Growing-Genus Laurent Artin–Schreier Curves (`whitebox_pvp.py`, `kloosterman_triple.py`, `artin_schreier_otoc.py`, `two_masa_jarzynski.py`)**:
  - Linearly obfuscated Maiorana–McFarland Forrelation ($\Phi = 1.0$) falls in **`5.0 ms` at $n=14$** to DAG linear-cone extraction + Coset-Collapse `BPP`.
  - Bare Kloosterman–Schoof $h(z) = \mathrm{Tr}(z^{2^n-2})$ kills flat 2-planes even at odd prime $n$ ($\Phi \to \frac{8}{3\pi} \approx 0.8488$), yet obeys the exact Feng–Liao–Yang algebraic-immunity drop $\mathrm{AI}(h) = \lceil 2\sqrt{n}\rceil - 2$ ($4 < 5$ at $n=9$; $5 < 6$ at prime $n=11, 12$).
  - Upgrading to **balanced growing-genus $g = \lfloor n/2 \rfloor$ Laurent Artin–Schreier curves** $w^2 + w = \sum_{j=0}^{k-1} a_j z^{-(2j+1)} + b z$ (point-countable in deterministic $\tilde{O}(g^4 n^3) = \mathrm{poly}(n)$ via Kedlaya / Denef–Vercauteren $2$-adic cohomology) restores **optimal linear $\mathrm{AI}(h_n) = \lceil n/2 \rceil$ across all $n = 5 \dots 12$**, $\Theta(n^2)$ key entropy, zero flat 2-planes, and $USp(2g) \to$ Katz–Sarnak Gaussian Forrelation $\sqrt{2/\pi} \approx \mathbf{0.798 > 2/3}$.
- **Basis-Free $\Psi_{\mathsf{BQP}}^{\mathrm{inv}}(U)$ & Global-Clifford Two-MASA Detector $\Omega_{\mathrm{MASA}}(U)$**:
  - Bilateral local-Clifford + $S_n$ wire-order minimization (`artin_schreier_otoc.py`) defeats local-basis Toffoli and permuted 1D matchgate spoofs while uncovering a **hidden local-Clifford dequantization of composite $n=4$ Kloosterman Forrelation** (driven by $\mathbb{F}_{2^2}$, whereas prime $n=5$ survives at $\mathrm{Br}_{\mathrm{inv}} = 1.5$).
  - For **global entangling Clifford spoofs** $U = C_1 D P C_2$ ($C_1, C_2 \in \mathcal{C}_n$, fooling even exhaustive local-Clifford minimization at $n=3, 4$), our $O(n \cdot 4^n)$ symplectic-FWHT **Two-MASA Normalizer Defect $\Omega_{\mathrm{MASA}}(U)$** (`two_masa_jarzynski.py`) vanishes **if and only if** $U = C_1 D P C_2$, constructively recovering $(C_1, C_2)$ via $\mathbb{F}_2^{2n}$ Gaussian elimination without searching $\lvert \mathcal{C}_4 \rvert \approx 1.2 \times 10^{13}$ Cliffords, while separating alternating Two-MASA `BQP` unitaries ($\Omega_{\mathrm{MASA}} = 3/16, 9/32 > 0$).

---

## 4. Crystallographic Anyons & Lateral Mathematical-Physics Bridges

| `pvp` Discovery | Exact Physical / Arithmetic Counterpart | Consequence for Complexity |
| :--- | :--- | :--- |
| **Sporadic `P / P / BQP / P / BQP` at $r = 3, 4, 5, 6, 7$** (`sporadic_physics.py`, `Crystallographic.lean`) | **Crystallographic Restriction ($\delta_r^2 \in \{1,2,3\}$) & $SU(2)_4 \leftrightarrow$ Qutrit Weil $\mathrm{Sp}(2m, \mathbb{F}_3)$ vs. Lee–Yang $SU(p,q)$** | At $r=6$ ($\delta = \sqrt{3}$), $V_{2m+2, 2} \cong (\mathbb{C}^3)^{\otimes m}$ has zero qutrit magic $M_2^{(3)}=0$ and non-negative Gross Discrete Wigner function (2-design camouflage unmasked at 3rd/4th moments!); every $r \notin \{3,4,6\}$ unlocks hyperbolic Galois escape $\lvert\tau(\mathrm{tr})-2\rvert \ge \varepsilon^{-2}$. |
| **HHL $\le 2(T+1)$ Krylov Chain vs. $140\times$ Expander Blowup** (`qlsp_chebyshev.py`, `sporadic_physics.py`) | **Single-Impurity Tight-Binding Chain vs. Fock-Space Anderson / Combes–Thomas Localization** | Gapped 2-local frustrated Pauli Hamiltonians have Euclidean-localized resolvents (`0.52%` Chebyshev error at `1.56%` budget), whereas chaotic/expander circuits delocalize (`IPR` $\sim 2^{-n}$) and exponentially dephase synthetic-flux Cooperons. |
| **Confluent Squier $H^2(\mathcal{D}, \mathbb{Z}_2) \neq 0$ & 2D Matchgates** (`multiway_squier.py`, `KrylovSquier.lean`) | **Discrete 2-Group 't Hooft Anomaly / Zamolodchikov Tetrahedron + 2D Jordan–Wigner Strings** | Classical normal forms depend only on $\pi_0 / H_1$; quantum amplitudes integrate 2-sphere holonomy, and 2D non-planar crossings blow up Majorana rank (`4 -> 240/256`). |
| **Directional `FinGoI` $O(1/d)$ Weingarten Wall** (`goi_monotone.py`, `two_masa_jarzynski.py`) | **Jarzynski Forward-Only $\chi^2(P_R \Vert P_F) = \Theta(d)$ Blowup vs. Crooks / BAR $O(1)$ Overlap** | Forward-only conduct estimators suffer $\frac{d}{2} - \frac{3}{4}$ Rényi-2 variance blowup over Haar $O(d)$, whereas bidirectional $A \oplus A^T$ hits $O(1)$ Bennett acceptance variance. |

---

## Repository Layout

```text
├── paper/
│   ├── quantum_catalytic_space_monogamy.typ # Typst manuscript on Quantum Catalytic Space Collapse
│   ├── quantum_catalytic_space_monogamy.pdf # Compiled PDF (typst 0.15+)
│   └── refs.bib                             # Verified bibliography
├── lean/
│   ├── PvPCore.lean                         # Root Lean 4.36.0 entry point (zero external deps, zero sorrys)
│   └── PvPCore/
│       ├── Dyadic.lean                      # Z[1/sqrt(2)] ring laws & orthogonality of H, X, Z, CNOT, Toffoli
│       ├── GoldenTL.lean                    # Z[zeta_10], JW_4 q-dim units, galoisTau, Kauffman-Artin braids
│       ├── GaloisJW4.lean                   # Z[phi] norm floor, SU(2)<->SU(1,1), sigma^10=1, 14-diagram TL_4/JW_4
│       ├── Crystallographic.lean            # Master r in {3,4,6} rational-root dichotomy & SU(p,q) signature flips
│       ├── FinGoI.lean                      # Nilpotent trace trap, SubPerm closure, 1-query phase blindness
│       ├── Catalytic.lean                   # Perm DQC1 cardinality collapse, fiber rigidity, ctrlH4 witness
│       ├── SensitivityBounds.lean           # Jacobian Gram monogamy & BQCSPACE[s,c] Forrelation/OR bounds
│       ├── CatalyticMonogamy.lean           # Arbitrary-rank Hessian monogamy, BCKLS halting, Specht, CH AND tree
│       ├── KrylovSquier.lean                # HHL <=2(T+1) Krylov closure, Hankel blindness, Squier H^2 no-go
│       └── AxiomAudit.lean                  # Unified #print axioms audit across all 162 flagship theorems
├── src/pvp_core/
│   ├── dyadic.py, goi.py, tl_fib.py         # Exact Z[1/sqrt(2)], FinGoI Schur execution, Z[zeta_10] & TL_n(phi)
│   ├── tl_probe.py                          # Golden-chain MPO, 5-strand Jordan block, symbolic TL, Galois witnesses
│   ├── catalytic_probe.py                   # QCL CH-commutators, Hessian monogamy, Z3 Specht decoupling
│   ├── goi_monotone.py                      # Redheffer Comp(U,V), Weingarten A vs A^T bounds, CEGIS monotones
│   ├── whitebox_pvp.py                      # White-box Forrelation (MM, ISW, Dillon PS_ap) & Loschmidt echoes
│   ├── qlsp_chebyshev.py                    # HHL Krylov <= 2(T+1) Lanczos anatomy & Chebyshev phase diagram
│   ├── multiway_squier.py                   # Squier H_2 spheres, Z3 MUS cohomology, DyadicMat walks, KB surgery
│   ├── kloosterman_triple.py                # Kloosterman-Schoof elliptic-curve Forrelation & Psi_BQP functional
│   ├── sporadic_physics.py                  # r=3..7 Dynkin paths, r=6 qutrit Clifford/Gross Wigner, Cooperon IPR
│   ├── artin_schreier_otoc.py               # Feng-Liao-Yang AI, Laurent Artin-Schreier USp(2g), Psi_BQP_inv & OTOC
│   └── two_masa_jarzynski.py                # Global-Clifford Omega_MASA, real-dyadic Cooperon, g=Theta(n) AS, BAR
├── notes/                                   # Detailed mathematical proofs, Z3 certificates, and benchmark tables
├── experiments/                             # Standalone benchmark drivers
└── tests/                                   # Deterministic verification suites for every module
```

---

## Verification

Requires Python $\ge 3.11$ (`numpy`, `scipy`, `z3-solver`), Lean `4.36.0` (`lake`), and `typst` ($\ge 0.15$):

```bash
# 1. Zero-sorry Lean 4.36.0 kernel build + 162-theorem #print axioms audit
cd lean && lake build && cd ..

# 2. Compile Typst paper
cd paper && typst compile quantum_catalytic_space_monogamy.typ && cd ..

# 3. Run all Python/Z3 verification suites
for t in tests/test_*.py; do PYTHONPATH=src python3 "$t"; done
```
