# pvp — Algebraic, Spectral, & Catalytic Probes at the `P` vs. `PromiseBQP` Boundary

**`pvp`** is an adversarial mathematical laboratory, standalone complexity-theory paper, and zero-`sorry` **Lean 4.36.0** formalization suite investigating the exact structural fault lines between classical reversible/catalytic computation (`P`, `CL`, `CLP`) and quantum interference (`PromiseBQP`, `BQCSPACE`, `DQC1`).

Every claim in this repository is built over **exact finite rings** ($\mathbb{Z}[1/\sqrt{2}]$, $\mathbb{Z}[\phi]$, and $\mathbb{Z}[\zeta_{10}]$), stress-tested by automated red-vs-blue **Player-vs-Player (PvP)** dequantizer/obstruction suites (`numpy`, `scipy`, `z3-solver`), and refereed by **Lean 4.36.0** (`lean/PvPCore/`, zero external dependencies, zero `sorryAx`, **`198` flagship theorems** verified via `#print axioms` in `PvPCore/AxiomAudit.lean`—`163` free of `Classical.choice`, powered by a custom reflective multivariate ring normalizer `poly_ring_r`).

---

## Standalone Paper (`paper/`)

- **[Limits on Quantum Catalytic Space Collapse: Uniform Oracle Separations and Two-Qubit Commutator Trees](paper/quantum_catalytic_space_monogamy.pdf)** ([source `.typ`](paper/quantum_catalytic_space_monogamy.typ), [`refs.bib`](paper/refs.bib))
  - Examines the limits of **Conjecture 1 (Space Collapse)** of Folkertsma, Mertz, Strelchuk, and Subramanian (`arXiv:2609.40144`, Sept 2026):
    1. **Uniform Relativized Approximate Space Collapse (`URASC`) Fails:** Applying Shao's $DQC_1$ sensitivity method (`arXiv:2611.26231`, Theorem 2.4 & Remark 2.2 for $DQC_s$) and Girish–Raz–Zhan Fourier growth (`GRZ21`) via convexity over the maximally mixed catalyst $\rho_0 = |0^s\rangle\langle 0^s| \otimes (I_{2^c}/2^c)$ relative to *controlled* phase oracles, the 1-qubit family $U_O = Z^{\mathrm{Forr}(O)}$ has clean oracle circuits of size $T_0 = \Theta(m^5)$, depth $O(\log m)$, and $a = \Theta(m^5)$ clean ancillas with error $2^{-\Omega(m^2)}$, whereas every catalytic oracle circuit with $s$ clean qubits and *any* $c$ catalytic qubits achieving error $\le 1/6$ across the GRZ promise satisfies $T^2 \cdot 2^s = \Omega(2^{m/2})$ ($T = 2^{\Omega(T_0^{1/5})}$ at $s = O(1)$; $N \le 12 T \cdot 2^s$ on $\mathrm{OR}_N$). Section 4.4 delineates why FMSS Conjecture 1 itself (non-uniform, exact $\varepsilon = 0$) survives and isolates plateaued $\Phi \in \{0, 1/2\}$ 1-step oblivious amplitude amplification as a candidate exact route.
    2. **Two-Wire Commutator Trees:** $s = 1$ clean qubit and $c = 1$ catalytic qubit evaluate every depth-$h$ De Morgan `AND`/`OR` formula as phase-exact $X^{f(x)} \otimes I_2$ in $4^h$ bit-flip queries over $\mathbb{Z}[1/\sqrt{2}]$ (`chAndTree_correct`, `chOrTree_correct`), whereas 1 quantum wire (phase-exact) or 2 classical $S_4 = \mathrm{AGL}(2, \mathbb{F}_2)$ wires compute only $\mathbb{F}_2$-affine functions (`no_s4_classical_2wire_catalytic_and`) and 3 classical $S_8$ wires suffice.
    3. **Output Tangent Rank:** Under exact restoration, smooth pure-state preparation families have Hessian rank $\le 2(2^s - 1) = \dim_{\mathbb{R}} \mathbb{C}P^{2^s-1}$ (`sum_sq_hessian_eq_two_gram`, `no_r_by_m_pos_diag_gram_ordered_ring`), tightly achieved by Givens star circuits.

---

## 1. Five Eliminated Red Herrings

| Suspected Cause | Why It Fails to Explain `PromiseBQP` Alone | Verified Modules |
| :--- | :--- | :--- |
| **Reversibility & Conservation** | Classical `{Toffoli, CNOT, X}` circuits are norm-preserving orthogonal permutations $S_{2^n} \subset O(2^n, \mathbb{R})$ (`RevP = P`). | `dyadic.py`, `Dyadic.lean` |
| **Complex Phases $i$** | Universal `BQP` embeds into real dyadic orthogonal matrices over $\mathbb{Z}[1/\sqrt{2}]$, including synthetic-flux COE $\to$ CUE crossovers via skew-symmetric $J = XZ$. | `dyadic.py`, `two_masa_jarzynski.py`, `Dyadic.lean` |
| **Krylov Dimension & Low Moments** | Every $(T+1)N$-dim Feynman–Kitaev / HHL operator over *any* commutative ring collapses to Krylov dimension $\le 2(T+1)$ (`fk_circuit_krylov_invariant`), and all Hankel moments $m \le 2T$ are identically gate-blind (`((A)^{2T+1})_{0,0} = p`). | `qlsp_chebyshev.py`, `KrylovSquier.lean` |
| **1D Multiway Non-Confluence** | Global confluence kills $H_1 = 0$, while 3-complexes (`ChainComplex3`) exhibit genuine $H_2 \neq 0, H^2 \neq 0$ (`twoTetra_H2_nonzero`, whereas `Idemp("aaaa")`'s 2-sphere bounds its critical-triple 3-cell while obstructing edge gauges in $C^2/B^2$). | `multiway_squier.py`, `KrylovSquier.lean` |
| **Unbounded Catalytic Tape** | Under controlled phase oracles, maximally mixed catalyst averaging reduces catalytic query power to $DQC_s$ ($T^2 2^s = \Omega(2^{m/2})$ on GRZ 2-Forrelation for all $c \ge 0$). | `catalytic_probe.py`, `SensitivityBounds.lean`, `paper/` |

---

## 2. Machine-Checked Lean 4.36.0 Kernel (`lean/PvPCore` — `198` Audited Theorems)

`lean/PvPCore` compiles cleanly under pure Lean `4.36.0` (`Init`/`Std`/`Lean`, **zero external dependencies**, **zero `sorryAx`**):

1. **`Algebra.lean`, `Tactics.lean`, `Dyadic.lean`, & `ZPhi.lean`**: Shared `CommRingOps` & `LinearOrderedCommRing` classes, polymorphic `finSum`/`Mat` algebra, reflective Choice-free multivariate ring normalizer `poly_ring_r` (`z10_ring`, `zphi_ring`, `dyadic_ring`), quotient ring `DyadicQ` with canonical `reduce` (`equiv_iff_reduce_eq`, `toQ_eq_iff`) and smallest-denominator-exponent `sde_spec`, and unified $\mathbb{Z}[\phi]$ ordered ring (`ZPhi.norm_eq_zero_iff` via mod-5 descent).
2. **`FinGoI.lean`, `Catalytic.lean`, `CatalyticMonogamy.lean`, & `SensitivityBounds.lean`**: `{0,1}` sub-permutation GoI closure (`execGoINat_isSubPerm`), diagonal phase-oracle invisibility, Choice-free BCKLS disjoint-trajectory counting core (`bckls_trajectory_injective`, `bckls_markov_2S_le`), division-free Bareiss kernel & Gram bounds over *any* ordered ring (`exists_nonzero_kernel_ordered_ring`, `no_r_by_m_pos_diag_gram_ordered_ring`, `sum_sq_hessian_eq_two_gram`), 2-wire `AND`/`OR` commutator trees vs. classical 2-wire $S_4$ impossibility (`chAndTree_correct`, `chOrTree_correct`, `no_s4_classical_2wire_catalytic_and`), exact hypercube `OR_N` bound $N \le 12 T \cdot 2^s$ (`boolean_or_sensitivity_tradeoff`), sign-twisted Walsh derivative double-counting (`walsh_level2_derivative_double_count`, `shao_prop53_level2_bound`), and projector trace cancellation (`catalytic_oracle_trace_cancel`).
3. **`GoldenTL.lean`, `GaloisJW4.lean`, & `Crystallographic.lean`**: $\mathbb{Z}[\zeta_{10}]$ algebra, $SU(2) \leftrightarrow SU(1,1)$ Hermitian form duality, universal $\sigma_i^{10} = 1$, structure-constant 14-diagram Catalan $TL_4(\phi)$ certifying $JW_4^2 = JW_4$, $e_i JW_4 = 0$, and Markov radical membership (`jw4_in_markov_radical`), and the **Master Crystallographic Dichotomy** (`crystallographic_all_levels_dichotomy`: across all $r \ge 3$, $\delta_r^2 \in \mathbb{Q} \cap (0,4) \iff (r, \delta_r^2) \in \{(3,1), (4,2), (6,3)\}$) with Choice-free ordered-ring $SU(p, q)$ signature flips at $r = 5, 7, 8$.
4. **`KrylovSquier.lean`**: Commutative-ring Feynman–Kitaev $\le 2(T+1)$ Krylov invariance (`fk_circuit_krylov_invariant`, instantiated hypothesis-free on Hadamard circuits over `DyadicQ` and Fibonacci braids over `Zeta10`), $m \le 2T$ Hankel blindness (`hhl_hankel_blind_le_two_T`), and `ChainComplex3` homology/cohomology (`idemp_a4_sphere_is_boundary`, `twoTetra_H2_nonzero`).

---

## 3. Algebraic, Cryptanalytic, & Mathematical-Physics Probes (`src/pvp_core/`)

- **Forrelation White-Box PvP & Affine-Isomorphism Boundary (`whitebox_pvp.py`, `kloosterman_triple.py`, `artin_schreier_otoc.py`, `two_masa_jarzynski.py`)**:
  - DAG linear-cone extraction cracks linearly masked Maiorana–McFarland Forrelation in `5.0 ms` at $n=14$.
  - On Kloosterman ($h(z) = \mathrm{Tr}(z^{2^n-2})$, empirically hitting Feng–Liao–Yang's upper bound $\mathrm{AI} = \lceil 2\sqrt{n}\rceil - 2$ across $n = 5 \dots 12$) and balanced growing-genus $g = \lfloor n/2 \rfloor$ Laurent Artin–Schreier curves ($\mathrm{AI} = \lceil n/2 \rceil$ across $n = 5 \dots 12$, $\Phi \approx \sqrt{2/\pi} \approx 0.798$, zero flat 2-planes at $n \le 8$), our $O(1/\varepsilon^2)$ Hoeffding point-counting estimator (`estimate_forrelation_via_point_counting`) decides **unmasked** instances classically in `BPP` (`600` samples), isolating candidate white-box hardness strictly to **secret basis/wire-isomorphism hiding** $(A_1, A_2) \in \mathrm{GL}(n, \mathbb{F}_2)^2$.
- **Entanglement-Gated Obstruction Filter & Global-Clifford Two-MASA Detector (`artin_schreier_otoc.py`, `two_masa_jarzynski.py`)**:
  - Multiplying local-Clifford / $S_n$-minimized $\Psi_{\mathsf{BQP}}^{\mathrm{inv}}$ by bipartite operator Schmidt entropy (`psi_bqp_inv_entangled`, `cuts="all"`) eliminates product-gate false positives such as $(THT)^{\otimes 3}$ (`2.55 -> 0.0`) while exposing a local-Clifford dequantization of composite $n=4$ Kloosterman Forrelation vs. prime $n=5$ survival.
  - For global entangling Clifford spoofs $U = C_1 D P C_2$, our $O(n \cdot 4^n)$ symplectic-FWHT **Two-MASA Normalizer Defect $\Omega_{\mathrm{MASA}}(U)$** vanishes **iff** $U = C_1 D P C_2$ and constructively recovers $(C_1, C_2)$ over $\mathbb{F}_2^{2n}$ without searching $\mathcal{C}_n$.
- **Sporadic $r = 6$ Qutrit Weil Representation, Real-Dyadic Cooperons, & Jarzynski–Crooks Duality (`sporadic_physics.py`, `two_masa_jarzynski.py`)**:
  - Explicit intertwiners $V_{2m+2, 2} \xrightarrow{\sim} (\mathbb{C}^3)^{\otimes m}$ ($m \le 3$) verify $SU(2)_4$ ($r=6, \delta=\sqrt{3}$) lands in $\mathrm{Cl}_m(3)$ with zero Gross Discrete Wigner negativity and 2-design camouflage ($F_2 \approx 2$ vs. $F_3 = 8, F_4 = 80$); real symplectic ancilla $J = XZ$ exhibits COE $\to$ CUE spectral crossover inside $O(64, \mathbb{Z}[1/\sqrt{2}])$; and Haar-$O(d)$ Jarzynski estimators suffer $\chi^2(P_R \Vert P_F) = \frac{d}{2} - \frac{3}{4} + O(d^{-1})$ variance vs. $O(1)$ bidirectional Crooks/BAR overlap.

---

## Repository Layout

```text
├── paper/
│   ├── quantum_catalytic_space_monogamy.typ # Referee-tightened Typst manuscript
│   ├── quantum_catalytic_space_monogamy.pdf # Compiled PDF (typst 0.15+)
│   └── refs.bib                             # Verified bibliography
├── lean/
│   ├── PvPCore.lean                         # Root Lean 4.36.0 entry point (0 external deps, 0 sorrys)
│   └── PvPCore/
│       ├── Algebra.lean                     # Shared CommRingOps, LinearOrderedCommRing, polymorphic finSum/Mat
│       ├── Tactics.lean                     # Choice-free reflective sparse-polynomial normalizer poly_ring_r
│       ├── Dyadic.lean                      # Z[1/sqrt(2)], DyadicQ, canonical reduce, sde_spec, calc Trans
│       ├── ZPhi.lean                        # Unified Z[phi] ordered ring, single mod-5 descent, Zeta10 bridge
│       ├── GoldenTL.lean                    # Z[zeta_10], JW_4 q-dim units, galoisTau, Kauffman-Artin braids
│       ├── GaloisJW4.lean                   # SU(2)<->SU(1,1), sigma^10=1, structure-constant TL_4(phi) & JW_4
│       ├── Crystallographic.lean            # Master r in {3,4,6} rational-root dichotomy & SU(p,q) flips
│       ├── FinGoI.lean                      # Nilpotent trace trap, SubPerm closure, phase-oracle invisibility
│       ├── Catalytic.lean                   # Perm DQC1 cardinality collapse & fractional ctrlH4 witness
│       ├── CatalyticMonogamy.lean           # Ordered-ring Bareiss Gram, H=2J^T J, BCKLS, 2-wire AND/OR vs S_4
│       ├── SensitivityBounds.lean           # N <= 12 T 2^s OR bound, Walsh double count, trace cancellation
│       ├── KrylovSquier.lean                # CommRingOps FK Krylov invariance & ChainComplex3 H_2/H^2
│       └── AxiomAudit.lean                  # Unified #print axioms audit across all 198 flagship theorems
├── src/pvp_core/                            # 13 exact algebraic, spectral, & cryptanalytic Python/Z3 modules
├── notes/                                   # Referee-audited mathematical notes & benchmark tables
├── experiments/                             # Standalone benchmark drivers
└── tests/                                   # Deterministic verification suites for every module
```

---

## Verification

Requires Python $\ge 3.11$ (`numpy`, `scipy`, `z3-solver`), Lean `4.36.0` (`lake`), and `typst` ($\ge 0.15$):

```bash
# 1. Zero-sorry Lean 4.36.0 kernel build + 198-theorem #print axioms audit
cd lean && lake build && cd ..

# 2. Compile Typst paper
cd paper && typst compile quantum_catalytic_space_monogamy.typ && cd ..

# 3. Run all Python/Z3 verification suites
for t in tests/test_*.py; do PYTHONPATH=src python3 "$t"; done
```
