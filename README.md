# pvp

Exact algebraic, spectral, and catalytic complexity probes at the boundary of classical reversible computation (`P` / `CL`) and quantum interference (`PromiseBQP` / `QCL` / `DQC1`).

## Core Substrates (`src/pvp_core/`)

- **`dyadic.py`**: Exact Giles–Selinger ring $\mathbb{Z}[1/\sqrt{2}]$ (`(a + b\sqrt{2}) / 2^k`) and orthogonal / `{0,1}` sub-permutation matrix arithmetic (`Dyadic`, `DyadicMat`), closed under mixed-parity sums and Schur complements.
- **`goi.py`**: Block-partitioned finitary Geometry of Interaction (`exec_goi_dyadic`, `exec_goi_float`) with explicit nilpotency verification on internal feedback loops, plus exact `DQC1` normalized trace evaluation (`dqc1_trace_dyadic`).
- **`tl_fib.py`**: Exact cyclotomic integer ring $\mathbb{Z}[\zeta_{10}]$ (`Zeta10`), planar Catalan Temperley–Lieb algebra $TL_n(\phi)$ at $\delta = \phi = \frac{1+\sqrt{5}}{2}$, exact algebraic-integer 4-strand Jones–Wenzl projector $JW_4$, and unitary $A_4$ path-model Fibonacci braid representations (`FibonacciRep`).
- **`tl_probe.py`**: Bipartite golden-chain MPO simulator, Dehornoy handle reduction, cyclic symbolic $TL_n(\phi)/\langle JW_4\rangle$ normalizer, and Galois-hyperbolic $\Delta(2,3,10) \subset SU(1,1)$ near-kernel / 5-strand Jordan-block benchmarks (`notes/tl_jw4_findings.md`).
- **`catalytic_probe.py`**: Constructive $O(4, \mathbb{Z}[1/\sqrt{2}])$ catalytic commutator gadgets (`s=1, c=1` phase-free `AND` tree evaluator), Hessian-rank clean-space monogamy / no-compression bounds for non-Clifford quantum trees, and Z3-verified Specht-sector decoupling / `DQC1_Toffoli` trace proofs (`notes/catalytic_findings.md`).
- **`goi_monotone.py`**: Exact Redheffer star-product composition associativity (`Comp(U, V)`), Z3 and Lean 4 Zero-Branching `{0,1}` sub-permutation closure proofs, Order-2 Forrelation / Deutsch–Jozsa separations, 4th-moment $O(d)$ Weingarten directional-oracle echo bounds ($A \oplus A^T$ vs. forward-only $A \otimes I_m$), and automated CEGIS $\pm 1/6$-robust monotone certification (`notes/goi_monotone_findings.md`).
- **`whitebox_pvp.py`**: Adversarial white-box dequantizer vs. obfuscator games on Circuit Forrelation (proving Coset-Collapse `BPP` reduction + 5 ms DAG linear-cone recovery on Maiorana–McFarland, countered by 2-share ISW masking and flat-subspace-free Dillon Partial Spread $\mathcal{PS}_{ap}$ duals over $\mathbb{F}_{2^m}$) and scrambled `{Toffoli, H}` Loschmidt echoes (`notes/whitebox_findings.md`).
- **`qlsp_chebyshev.py`**: Exact $\dim \mathcal{K}(A_{\mathrm{FK}}, e_0) \le 2(T+1)$ Krylov collapse and closed-form Lanczos / Hankel moment anatomy of `PromiseBQP`-complete HHL clock matrices, plus symbolic Chebyshev contraction across gapped local Pauli Hamiltonians vs. bipartite expanders and Loschmidt echoes (`notes/qlsp_chebyshev_findings.md`).
- **`multiway_squier.py`**: Oriented multiway rewriting homology $H_2(D(R), \mathbb{Z}_2)$, Z3 UNSAT-core Squier 2-sphere extraction, exact `DyadicMat` coined multiway quantum walks, Knuth–Bendix $H_1 \to H_2$ topological surgery, and 1D matchgate vs. 2D confluent echo entanglement phase transitions (`notes/multiway_squier_findings.md`).
- **`kloosterman_triple.py`**: **Kloosterman–Schoof Elliptic-Curve White-Box Forrelation** ($W_f(b) = \#E_{b^2}(\mathbb{F}_{2^n}) - 2^n$, $\Phi_{f,g} \to \frac{8}{3\pi} \approx 0.8488$ with zero flat 2-planes even at odd prime $n$!) and the **Triple-Island Obstruction Functional** $\Psi_{\mathsf{BQP}}(U)$ vanishing across Classical Reversible, Clifford, and 1D Matchgate `P`-islands (`notes/p_vs_bqp_synthesis.md`).

## Zero-`sorry` Lean 4 Kernel (`lean/PvPCore/`)

Self-contained Lean 4.36.0 formalization (zero external dependencies, zero `sorry`s, 57 `#print axioms`-audited theorems across `Dyadic.lean`, `GoldenTL.lean`, `FinGoI.lean`, `Catalytic.lean`, and `SensitivityBounds.lean`).

## Verification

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
