# Permuted ROBP `2`-Forrelation: Phase Transition & FGHZ Lightcone-Quantization Collapse

**Artifacts:**
- Lean 4 mechanization (Pillar 27, 5,136 lines, 37/37 audited theorems strictly `Classical.choice`-free & `sorryAx`-free): [`lean/PvPCore/PermutedROBPForrelation.lean`](../lean/PvPCore/PermutedROBPForrelation.lean)
- Axiom verification entries: [`lean/PvPCore/AxiomAudit.lean`](../lean/PvPCore/AxiomAudit.lean) (Pillar 27)
- Zero-dependency Rust solvers, compiler, & Myhill–Nerode auditor: [`rust/src/robp_forr.rs`](../rust/src/robp_forr.rs)
- Release verification & benchmark suite (7/7 passing, 0 warnings): [`rust/tests/test_robp_forr.rs`](../rust/tests/test_robp_forr.rs)

---

## 1. Candid Prior-Art Attribution vs. New Contributions

To keep provenance transparent and avoid over-claiming classical results:

| Component | Prior Art (Explicitly Credited) | Genuinely New Contribution Here |
| :--- | :--- | :--- |
| **Part 1B (Width-2 ROBP Fourier $L_1$)** | **Bogdanov–Dvir–Verbin–Yehudayoff (2013)** and **Steinke–Vadhan–Wan (2014)** established $O(N)$ Fourier $L_1$-norm bounds for width-2 ROBPs; Goldreich–Levin / Kushilevitz–Mansour (KM) gives heavy-Fourier extraction. | Elementary constructive Lean 4 proof with explicit constant `n + 1` (`width2_robp_fourier_l1_le`), proving $|\Phi(P \circ \pi, g)| \le (n+1)/2^{n/2}$ for *arbitrary* Boolean $g$ and *arbitrary* $\pi$, **plus** a new exact $(n+1)$-term rank-1 tensor decomposition (`width2_robp_rank1_decomp`) evaluating $S(P, Q \circ \pi)$ **identically** in $O(N^2 w)$ ($\mathsf{L}$ for constant $w$) for any width-$w$ ROBP $Q$ and any permutation $\pi$, plus an exact deterministic ROBP suffix-Gram KM extractor. |
| **Parts 1A & 2 (ROBP Permutation Phase Transition)** | **Aaronson–Ambainis (STOC 2015)** defined $k$-Forrelation; **Montanaro (2017)** established `Gap-CubicPhase` / cubic exponential sum hardness (`#P`/`GapP`-completeness & `PromiseBQP` connection); standard transfer-matrix / cutwidth DP folklore. | **The sharp permutation phase transition (Theorems 3.1 & 3.2):** Same-Order width-$(w_1, w_2)$ ROBP `2`-Forrelation collapses to $\mathsf{L}$ (`sameOrder_robp_2forr_eq_transfer_product`), Width-2 vs. arbitrary permuted width-$w$ ROBP collapses to $\mathsf{L}$ (`width2_vs_permuted_robp_exact_eval`), whereas allowing a **single** wire permutation at **width 4** via the **Ring-Copy construction** (`ringCopy_2forr_eq_pow2_mul_cubicSum`) computes arbitrary cubic exponential sums identically ($S(f_{\mathrm{row}}, b \circ \pi) = 2^N \sum_z (-1)^{P(z)}$), yielding exact $\mathsf{GapP}$-completeness and `Scaled-PromiseBQP`-hardness (`echo_circuit_reduces_to_width4_ringCopy_2forr`). |
| **Part 3 (Constant-Gap Lightcone Quantization)** | **Fenner–Green–Homer–Zhang (`quant-ph/0312209`, *Theory of Computing* 2005)** proved $\mathsf{EQNC}^0 \subseteq \mathsf{P}$ and $\mathsf{NQNC}^0 = \mathsf{coC_=P}$ via constant-depth backward-lightcone marginal quantization and factorization on unit-marginal qubits. | Adapting the FGHZ lightcone-quantization technique specifically to **bounded-degree white-box `2`-Forrelation**, mechanizing end-to-end backward-lightcone cancellation (`forr_marginal_eq_lightcone_restriction`), exact $2^{-3|L|}$ dyadic quantization (`forr_lightcone_marginal_quantization_gap`), unit-marginal pure-state factorization (`unit_marginals_factor_pure_state`), **exact global sign recovery** via Walsh queries (`forr_sign_recovery_identity`), and proving bounded lightcone is **sharp** via the explicit non-local uniform width-6 (non-uniform minimal width-5 for $m \ge 4$) escape family $f_m = b_m \oplus \mathrm{AND}_{2m}$ (`nonlocal_width6_breaks_quantization_gap`). |

---

## 2. Complexity Landscape Summary

| White-Box `2`-Forrelation Regime | Complexity / Status | Mechanism | Lean 4 Theorem |
| :--- | :--- | :--- | :--- |
| Same-order ROBPs, width $(w_1, w_2) = O(1)$ | **Exact in $\mathsf{L}$** ($O(N w_1 w_2)$) | Kronecker transfer-matrix product | `sameOrder_robp_2forr_eq_transfer_product` |
| Permuted ROBPs, bounded interleaved cutwidth $k$ | **Exact in $O(N w_1 w_2 2^k)$** ($\mathsf{L}$ for $k = O(\log N)$) | Optimal $O(N^2)$ schedule + frontier DP | Implemented & verified in `robp_forr.rs` |
| Width-2 ROBP vs. arbitrary $\pi$-permuted width-$w$ ROBP | **Exact in $\mathsf{L}$** ($O(N^2 w)$); $\|\Phi\| \le \frac{N+1}{2^{N/2}}$ | $(N+1)$-term rank-1 affine decomposition + BDVY/SVW $L_1$ bound | `width2_robp_fourier_l1_le`, `width2_vs_permuted_robp_exact_eval` |
| **Width-4 ROBP vs. $\pi$-permuted width-4 bent matching** | **$\mathsf{GapP}$-complete (exact) & `Scaled-PromiseBQP`-hard** | Ring-Copy hub chain + cyclic fiber matching $\pi$ | `ringCopy_2forr_eq_pow2_mul_cubicSum`, `echo_circuit_reduces_to_width4_ringCopy_2forr` |
| Bounded-degree hypergraph $(f, g)$, constant gap $\|\Phi\| \ge \varepsilon$ | **$\mathsf{P}$ (exact signed $\Phi$ when $\|S_{\mathrm{imp}}\| = O(1)$)** | FGHZ backward-lightcone quantization ($1 - p_i(0) \ge 2^{-3\|L\|}$) + sign recovery | `forr_lightcone_marginal_quantization_gap`, `unit_marginals_factor_pure_state`, `forr_sign_recovery_identity` |
| Unbounded-lightcone uniform width-6 ROBP ($b_m \oplus \mathrm{AND}_{2m}$) vs. width-4 $b_m$ | **Breaks every constant quantization gap $2^{-L}$** | $1 - p_i(0) = 2^{-(2m-1)}$ on all $2m$ wires while $\Phi = 1 - 2^{-(2m-1)}$ | `nonlocal_width6_breaks_quantization_gap` |

---

## 3. Lean 4 Mechanization Inventory (Pillar 27)

All 37 headline theorems in [`lean/PvPCore/PermutedROBPForrelation.lean`](../lean/PvPCore/PermutedROBPForrelation.lean) pass `lake build` (66 jobs, 0 warnings, 0 FQN collisions across all `PvPCore/*.lean`) and depend **strictly on `[propext, Quot.sound]`** (or `[propext]` alone) — **0 `sorryAx`, 0 `Classical.choice`, 0 `Lean.ofReduceBool`**:

### Part 1 — Same-Order Collapse, Fourier $L_1$ Bounds, & Width-2 Permuted Collapse
- `forrTransferProd_entry`, `sameOrder_robp_2forr_eq_transfer_product`, `sameOrder_robp_2forr_eq_start_row_dot`: constructive induction over any `CommRingOps R` proving $S(P, Q) = (u_0 \otimes u'_0)^T \big(\prod_{i=0}^{n-1} M^{(i)}\big)(v_P \otimes v_Q)$.
- `forrelation_eq_walsh_dot`, `walsh_parseval_int`, `cubeSum_cauchy_schwarz_int`: exact integer Walsh/Parseval/Cauchy–Schwarz infrastructure.
- `fourier_l1_bounded_forrelation_approx`, `forrelation_heavy_fourier_parseval_approx`: exact $L_1$-tail and Parseval heavy-Fourier approximation bounds for `2`-Forrelation.
- `width2_robp_state_fourier_l1_le`, `width2_robp_fourier_l1_le`, `width2_robp_permuted_2forr_bound`: constructive proof that every width-2 ROBP satisfies $\sum_\alpha |W(P, \alpha)| \le (n+1) 2^n$, hence $|S(P \circ \pi, g)| \le (n+1) 2^n$ for all $g, \pi$.
- `width2_robp_rank1_decomp`, `width2_vs_permuted_robp_exact_eval`: exact $(n+1)$-term rank-1 tensor decomposition of $(-1)^{P(x)}$ giving exact $O(n^2 w)$ evaluation against *any* width-$w$ ROBP $Q$ in *any* variable order $\pi$.

### Part 2 — Width-4 Ring-Copy Reduction & Myhill–Nerode Optimality
- `bentMatchingROBP_eval`, `bentMatching_walsh_sum`, `forrelation_with_permuted_bent`: explicit width-4 ROBP for $b_m(y) = \bigoplus_{j=0}^{m-1} y_{2j} y_{2j+1}$, self-duality $W(b_m, x) = 2^m (-1)^{b_m(x)}$, and $S(f, b_m \circ \pi) = 2^m \sum_x (-1)^{f(x) \oplus b_m(\pi(x))}$.
- `robp_width_ge_of_distinct_residuals`, `myhill_nerode_width4_lower_bound`: constructive pigeonhole Myhill–Nerode lower bound proving exact minimal ROBP width $= 4$ for `p ⊕ (a ∧ b ∧ c)`, `p ⊕ (u ∧ (t ⊕ s))`, and `(y_0 ∧ y_1) ⊕ (y_2 ∧ y_3)` (and $\ge 3$ for standalone `u ∧ (t ⊕ s)`).
- `ringCopyRowROBP_eval`, `ringCopyPerm_left_inv`, `ringCopyPerm_right_inv`: constructive width-4 row ROBP (`leafBlockROBP` + `hubChainROBP`) and explicit bijection `ringCopyPerm` / `ringCopyPermInv` using cyclic fiber traversal `nextSameVar` / `prevSameVar`.
- `ringCopy_2forr_eq_pow2_mul_cubicSum`: exact integer identity
  $$S(f_{\mathrm{row}},\, b_{2D} \circ \pi) \;=\; 2^{4D} \cdot \sum_{z : \mathrm{Fin}\,(2^v)} (-1)^{P(z)}$$
  for any cubic polynomial `ms : List (Mono3 v)` covering all `v` variables.
- `cubicHypergraph_to_width4_ringCopy_2forr`, `echo_circuit_reduces_to_width4_ringCopy_2forr`: lifts arbitrary `CubicHypergraph v` (padding unused variables with canceling linear terms and handling the constant term via `ROBP.eval_xorConst`) and bridges directly to `WhiteBoxForrelation.promiseBQP_iff_cubic_phase_gap`.

### Part 3 — FGHZ Lightcone Quantization, Unit-Marginal Factorization, Sign Recovery, & Width-6 Escape
- `dyadic_marginal_quantization_gap`, `independent_marginal_product_le`: over `DyadicQ` / any `LinearOrderedCommRing R`, $p \in 2^{-L}\mathbb{Z} \land p < 1 \implies 1 - p \ge 2^{-L}$ and $\prod_{i=0}^{r-1} p_i \le (1-\gamma)^r$.
- `psiForr_at_zero`, `psiForr_unit_norm`, `cubeSum_masked_dot`: exact normalized pure state `psiForr f g` over `DyadicQ` with unit norm $\sum_z \psi(z)^2 = 1$ and masked character orthogonality.
- `forr_marginal_eq_lightcone_restriction`, `forr_lightcone_marginal_quantization_gap`: exact backward-lightcone cancellation proving that all terms in $f_{\mathrm{rest}}$ (disjoint from $S$) and $g_{\mathrm{rest}}$ (disjoint from $A$) vanish identically from $p_S(0)$, and that $p_S(0) \in 2^{-3|L|}\mathbb{Z}$ with sharp defect floor $1 - p_S(0) \ge 2^{-3|L|}$ whenever $p_S(0) < 1$.
- `psi_vanishes_outside_imperfect_set`, `unit_marginals_factor_pure_state`: constructive proof that unit marginals $p_i(0) = 1$ outside $S$ force $|\psi\rangle = |0^{\bar S}\rangle \otimes |\phi\rangle_S$ and $\psi(0^n)^2 = p_S(0)$.
- `forr_sign_recovery_identity`: exact Walsh identity $\sum_z \psi_{\mathrm{unnorm}}(z) (-1)^{z \cdot x} = 2^n (-1)^{f(x)} W(g, x)$ recovering the global sign $\sigma \in \{-1, +1\}$ from a single non-vanishing query.
- `bentXorAllOnesROBP_eval`, `psiForrUnnorm_bentXorAllOnes`, `nonlocal_width6_breaks_quantization_gap`: explicit uniform width-6 ROBP for $f_m = b_m \oplus \mathrm{AND}_{2m}$ vs. width-4 $g_m = b_m$ proving $S = 2^{3m} - 2^{m+1}$, $\Phi = 1 - 2^{-(2m-1)}$, and $1 - p_i(0) = 2^{-(2m-1)}$ on every wire $i \in [2m]$ (beating every constant floor $2^{-L}$ once $2m - 1 > L$).

---

## 4. Verified Rust Implementation & Release Benchmarks

Run via:
```bash
cd rust && cargo test --release --test test_robp_forr -- --nocapture --test-threads=1
```
Result: **7/7 tests passed in 0.14 s, 0 warnings, 0 external crates.**

### 4.1 Same-Order Transfer-Matrix & Bounded-Cutwidth Interleaved DP
- Exhaustively cross-checked against exact `i128` FWHT for random ROBPs of widths `(2,2)`, `(3,4)`, `(4,4)`, `(6,4)` at $N \in \{4, 6, 8, 10, 12\}$ in random permutations (`0` discrepancies across all trials; order/dimension/cutwidth-cap rejection paths verified).
- **Large-$N$ same-order benchmark:** $N = 1000$, width $(4, 4)$ bent-vs-bent: $\Phi = 1.000000000000$ in **0.085 ms**.
- **Controlled cutwidth sweep ($N = 24$, width $(4, 4)$, block-reversal permutations):**

| Block Size $B$ | Optimal Cutwidth $k$ | Exact $S(f, g)$ | $\Phi(f, g)$ | Runtime |
| :---: | :---: | :---: | :---: | :---: |
| 1 | 1 | `+16777216` | `+0.000244` | 0.009 ms |
| 2 | 2 | `+16777216` | `+0.000244` | 0.015 ms |
| 4 | 4 | `+27883264` | `+0.000406` | 0.029 ms |
| 6 | 6 | `-16474496` | `-0.000240` | 0.062 ms |
| 8 | 8 | `-16646144` | `-0.000242` | 0.180 ms |
| 12 | 12 | `-16777216` | `-0.000244` | 1.581 ms |

### 4.2 Width-2 Permuted Collapse (Exact Rank-1 & Deterministic KM Heavy-Fourier)
- Cross-checked exact `i128` rank-1 solver against FWHT across 40 random `(width-2, width-4)` pairs with independent random permutations (`n = 4..12`): 100% exact match, every width-2 ROBP satisfied $L_1 \le n + 1$, and deterministic suffix-Gram KM extracted 100% of $\tau$-heavy Fourier coefficients (`< 1e-11` error).
- **Large-$N$ non-collapsing alternating XOR/AND width-2 chain ($N = 128$, random $\pi$, vs. random permuted width-4 ROBP):**
  - Exact rank-1 solver: $\Phi = -5.421 \times 10^{-20}$ in **0.062 ms**.
  - Deterministic KM ($\tau = 10^{-2}$): found `126` heavy coefficients with `max_frontier = 127` ($\le N + 1 = 129$), $\Phi_{\mathrm{KM}} = -5.421 \times 10^{-20}$ (Parseval tail bound $0.125$) in **0.296 ms**.

### 4.3 Myhill–Nerode Exact Minimal ROBP Widths
Exact residual-table enumeration (`min_robp_width`) confirms:
- `p ^ (a & b & c)` $\to$ **4**, `p ^ (u & (t ^ s))` $\to$ **4**, `(y0 & y1) ^ (y2 & y3)` $\to$ **4**,
- standalone `a & b & c` $\to$ **2**, standalone `u & (t ^ s)` $\to$ **3**,
- non-local escape $b_m \oplus \mathrm{AND}_{2m}$: **3** ($m=2$), **4** ($m=3$), **5** ($m=4, 5$, since `all_ones = true` pins running parity `par = j mod 2` at layer $2j$, whereas our layer-uniform pair-periodic ROBP uses width **6**).

### 4.4 Exact Width-4 Ring-Copy Compiler & Cutwidth Scaling
Exact verification of $S(f_{\mathrm{row}}, b_{2D} \circ \pi) = 2^{4D} \sum_z (-1)^{P(z)}$ against both FWHT and bounded-cutwidth DP:

| Cubic Polynomial | $v$ | $D$ | $N = 4D$ | Cutwidth $k$ | $\sum_z (-1)^{P(z)}$ | Exact $S(f_{\mathrm{row}}, g_{\mathrm{col}})$ | FWHT Time |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `balanced_linear_z0` | 1 | 1 | 4 | 3 | `0` | `0` | 0.000 ms |
| `single_cubic_z0z1z2` | 3 | 3 | 12 | 5 | `+6` | `+24576` | 0.108 ms |
| `unused_var_padded` | 3 | 4 | 16 | 6 | `+4` | `+262144` | 2.635 ms |
| `bent_quad_2pairs` | 4 | 4 | 16 | 6 | `+4` | `+262144` | 2.620 ms |
| `quad_plus_lin` | 3 | 5 | 20 | 9 | `0` | `0` | 56.779 ms |
| `cubic_plus_quad_N20` | 3 | 5 | 20 | 8 | `+6` | `+6291456` | 57.823 ms |

On denser random cubic instances (`v` cubic monomials on `v` variables), the optimal Ring-Copy cutwidth scales linearly with $N$ — cleanly defeating bounded-cutwidth DP:

| $v$ | Monomials | $D$ | $N = 4D$ | Optimal Cutwidth $k$ | Ratio $k / N$ |
| :---: | :---: | :---: | :---: | :---: | :---: |
| 6 | 6 | 18 | 72 | 21 | 0.292 |
| 8 | 8 | 24 | 96 | 28 | 0.292 |
| 10 | 10 | 30 | 120 | 35 | 0.292 |
| 12 | 12 | 38 | 152 | 46 | 0.303 |

### 4.5 FGHZ Lightcone-Quantization Collapse & Exact Sign Recovery
- Cross-checked at $n = 8, 12$ against full FWHT across all 4 constant-bit sign flips `(cf, cg)` (both unperturbed $|S_{\mathrm{imp}}| = 0$ and locally perturbed $|S_{\mathrm{imp}}| > 0$): **100% exact magnitude and exact global sign recovery** (`< 1e-11` error).
- **Large-$N$ benchmarks ($N = 1000$ qubits, $2^{1000}$-dim Hilbert space):**
  - Local cubic defect `(x0 x1 x2)` with negative global sign (`const_bit = true`) on 1000-qubit bent matching: `ExactCollapse` with $|S_{\mathrm{imp}}| = 3$, $|L(S_{\mathrm{imp}})| = 4$, $\max_i |L(i)| = 4$, recovering exact signed $\Phi = -0.750000$ in **4.829 ms**.
  - 80 scattered disjoint cubic defects on 1000-qubit bent matching ($\varepsilon = 0.01$): `EarlyReject` with $|S_{\mathrm{imp}}| = 240$, $|I_{\mathrm{indep}}| = 80$, certifying $|\Phi| \le 1.005659 \times 10^{-5} < 0.01$ in **4.820 ms**.

### 4.6 Non-Local Width-6 Escape Witness ($f_m = b_m \oplus \mathrm{AND}_{2m}$ vs. $g_m = b_m$)

| $m$ | $n = 2m$ | Exact $S = 2^{3m} - 2^{m+1}$ | Exact $\Phi = 1 - 2^{-(2m-1)}$ | Exact $1 - p_i(0)$ on ALL $n$ Qubits |
| :---: | :---: | :---: | :---: | :---: |
| 1 | 2 | 4 | 0.500000000000 | $2^{-1} = 5.000 \times 10^{-1}$ |
| 2 | 4 | 56 | 0.875000000000 | $2^{-3} = 1.250 \times 10^{-1}$ |
| 3 | 6 | 496 | 0.968750000000 | $2^{-5} = 3.125 \times 10^{-2}$ |
| 4 | 8 | 4064 | 0.992187500000 | $2^{-7} = 7.8125 \times 10^{-3}$ |
| 5 | 10 | 32704 | 0.998046875000 | $2^{-9} = 1.953125 \times 10^{-3}$ |
| 6 | 12 | 262016 | 0.999511718750 | $2^{-11} = 4.8828125 \times 10^{-4}$ |
| 7 | 14 | 2096896 | 0.999877929688 | $2^{-13} = 1.220703125 \times 10^{-4}$ |
| 200 | 400 | $2^{600} - 2^{201}$ | $1 - 2^{-399}$ (same-order: **0.054 ms**) | $2^{-399}$ |

---

## 5. Sharp Boundaries & Open Directions

1. **Amplitude Scaling Gap (`Scaled-PromiseBQP` vs. Constant-Gap `PromiseBQP`):** The Ring-Copy reduction maps an arbitrary $v$-variable cubic exponential sum $\sum_z (-1)^{P(z)}$ to $S(f_{\mathrm{row}}, b_{2D} \circ \pi) = 2^N \sum_z (-1)^{P(z)}$ on $N = 4D$ wires, so the normalized amplitude is $\Phi = 2^{-(N - v)/2} \cdot \big(2^{-v} \sum_z (-1)^{P(z)}\big)$. Thus exact evaluation is $\mathsf{GapP}$-complete and exponentially-scaled gap estimation is `Scaled-PromiseBQP`-hard, while **constant-gap** `WB-FORR(width-4, π-width-4)` remains open unless the copy-enforcement factor $2^{-(N-v)/2}$ can be eliminated (which Part 3 shows *cannot* happen via any bounded-degree / bounded-lightcone construction without breaking the $2^{-3|L|}$ FGHZ marginal quantization floor, and which our non-local escape witness shows *does* break quantization once ROBP state propagates globally across all $N$ wires).
2. **Width-3 Threshold:** Width 2 collapses completely to $\mathsf{L}$ for arbitrary permutations, and width 4 already achieves exact $\mathsf{GapP}$-completeness via Ring-Copy; pinning down the exact complexity of permuted width-3 ROBP `2`-Forrelation (exact vs. constant-gap) is the natural companion boundary.
