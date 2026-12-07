# The k = 4 Crossed-ROBP Forrelation Cliff: 3-Permutation PromiseBPP Collapse, Bounded-Bandwidth GapL Contraction, Scale-1 Unitary IQP Embeddings, and the Width-3 / Width-4 Dichotomy

**Artifacts:**
- Lean 4 mechanization (3,797 lines, 33 audited flagship theorems strictly `[propext, Quot.sound]`, zero `Classical.choice`, zero `sorryAx`, zero `Lean.ofReduceBool`): [`lean/PvPCore/CrossedROBPk4Cliff.lean`](../lean/PvPCore/CrossedROBPk4Cliff.lean)
- Axiom verification entries: [`lean/PvPCore/AxiomAudit.lean`](../lean/PvPCore/AxiomAudit.lean)
- Zero-dependency Rust engine (`I256` stack arithmetic, exact `O(N w_3 w_4)` right-paired transfer evaluator, 3-permutation median-of-means `PromiseBPP` estimator, same-order and bandwidth-`B` transfer compilers, scale-1 bipartite degree-3 `IQP` and width-3 `#SAT` constructors, `O(N 2^{2 sqrt(N)})` 2D brickwall slice-contraction solver): [`rust/src/crossed_robp_k4.rs`](../rust/src/crossed_robp_k4.rs)
- Release integration test and benchmark suite (6/6 passing in 0.24 s, 0 warnings, 0 external crates): [`rust/tests/test_crossed_robp_k4.rs`](../rust/tests/test_crossed_robp_k4.rs)

---

## 1. Context, Prior Art, and Summary of Results

In [`notes/robp_kforr_bpp_collapse.md`](robp_kforr_bpp_collapse.md) (`PvPCore.ROBPForrelationBPPCollapse`), we established that constant-gap (`± 1 / poly(N)`) white-box `k`-Forrelation of polynomial-width permuted Read-Once Branching Programs (ROBPs) lies unconditionally in `PromiseBPP` for `k in {2, 3}` and is constant-gap `PromiseBQP`-complete for `k = poly(N)` (even at unpermuted width 2), isolating `k = 4` as the exact threshold where Van den Nest CT-state sampling meets a `2^N` sign-problem barrier.

This work resolves the fine-grained permutation, bandwidth, and ROBP-width phase portrait at `k = 4` for
$$\Phi_4(f_1 \circ \pi_1,\, f_2 \circ \pi_2,\, f_3 \circ \pi_3,\, f_4 \circ \pi_4) = \langle +^N |\, U_{f_4 \circ \pi_4} H^{\otimes N} U_{f_3 \circ \pi_3} H^{\otimes N} U_{f_2 \circ \pi_2} H^{\otimes N} U_{f_1 \circ \pi_1} \,| +^N \rangle.$$

- **Prior art credited explicitly:**
  - Computationally tractable (CT) states, sequential Fourier sampling, and overlap importance estimators follow **Van den Nest (`arXiv:0911.1624`)** and **Schwarz–Van den Nest (`arXiv:1210.0974`)**.
  - Instantaneous Quantum Polynomial-time (`IQP`) circuits, degree-3 diagonal phase encodings, multiplicative approximation hardness (`PostBQP = PP`), and polynomial-hierarchy collapse follow **Shepherd–Bremner (`PRSA 2009`, `arXiv:0809.0847`)**, **Bremner–Jozsa–Shepherd (`PRSA 2011`, `arXiv:1005.1407`)**, and **Fujii–Morimae (`NJP 2017`, `arXiv:1311.2128`)**.
  - Universal `{H, Z, CZ, CCZ}` circuit compilation and Ring-Copy `GapP` encodings build on **Aaronson–Ambainis (`STOC 2015`)**, `PvPCore.WhiteBoxForrelation`, and `PvPCore.PermutedROBPForrelation`.

- **New structural and complexity theorems established at `k = 4`:**
  1. **Sharp 3-Permutation `PromiseBPP` Collapse (`pi_3 = pi_4` or `pi_1 = pi_2`):**
     When any adjacent outer pair shares a wire ordering (`pi_3 = pi_4` or, by time-reversal symmetry `crk4_fourForrAmplitude_reverse`, `pi_1 = pi_2`), the half-amplitude
     $$H_{3,4,\mathrm{int}}(y) := \sum_{z \in \{0,1\}^N} (-1)^{\langle y, z \rangle \oplus f_3(z)} \widehat{F}_4(z) = \widehat{G}(y), \qquad G(z) = (-1)^{f_3(z)} \widehat{F}_4(z),$$
     is computable in exact time `O(N w_3 w_4)` via a single Kronecker transfer-matrix product (`crk4_right_paired_transfer_exact`) and satisfies exact double-Parseval conservation `\sum_y H_{3,4,\mathrm{int}}(y)^2 = 2^{3N}` (`crk4_right_paired_unit_l2_parseval`, generalized to arbitrary tail length `crk4_tailAmpInt_parseval`). Sampling `y ~ P_1(y) = W(f_1, y)^2 / 2^{2N}` via the `O(N w_1^2)` doubled-transfer Fourier sampler and evaluating `Z_4(y) = (-1)^{f_2(y)} H_{3,4,\mathrm{int}}(y) / (2^{N/2} W(f_1, y))` yields an exact unbiased estimator (`crk4_three_perm_4forr_importance_expectation`) with exact `W(f_1, y)^2` denominator cancellation and unit second-moment bound `E_{P_1}[Z_4^2] <= 1` (`crk4_three_perm_4forr_importance_second_moment_le_one`), placing **3-permutation `4`-Forrelation unconditionally in `PromiseBPP`** for arbitrary polynomial widths `w_1, w_3, w_4 = poly(N)` and arbitrary `P/poly` function `f_2` (`crk4_three_perm_4forr_chebyshev_bound`, `crk4_left_paired_4forr_chebyshev_bound`).
  2. **Exact `GapL` / `P` Contraction for Same-Order, Bounded-Bandwidth, and Width-2 Inner Regimes:**
     - When `pi_1 = pi_2 = pi_3 = pi_4`, `4`-Forrelation contracts exactly via a single `w_1 w_2 w_3 w_4`-state transfer product (`crk4_all_same_order_4forr_transfer`), placing exact evaluation in `GapL`.
     - Any width-`w` ROBP under a bandwidth-`B` permutation (`|sigma(i) - i| <= B`) compiles into an unpermuted ROBP of width `w * 2^{2B}` (`crk4_band_perm_robp_compile`), so `4`-Forrelation with `B = O(log N)` (or `B = O(1)` for `GapL`) collapses to exact `P` (resp. `GapL`) (`crk4_bounded_bandwidth_4forr_exact`).
     - When the outer ROBPs have width 2 (`w_1 = w_4 = 2`, arbitrary `pi_1, ..., pi_4` and arbitrary `f_2, f_3`), `|\Phi_4| <= (N + 1)^2 2^{-N/2}` decays exponentially (`crk4_width2_outer_4forr_exp_decay`), making constant-gap estimation trivially `0` in `PromiseP`.
     - When the outer ROBPs share an order (`pi_1 = pi_4`) and the inner ROBPs have width 2 (`w_2 = w_3 = 2`, arbitrary `pi_2, pi_3`), every width-2 ROBP decomposes as an `(N + 1)`-term sum of rank-1 coordinate products (`crk4_width2_eval_rank1_decomp`), collapsing exact `4`-Forrelation to an `(N + 1)^2`-term sum of `w_1 w_4`-state transfer products in `GapL` (`crk4_width2_inner_same_outer_exact_collapse`).
  3. **Exact Scale-1 Unitary Even-Odd Bent Decoupling, Width-4 Bipartite Degree-3 `IQP`, and Width-3 Inner `#SAT`:**
     - On `N = 2m` wires, fixing unpermuted width-4 `f_1 = f_4 = b_m` (canonical bent matching) and placing `g_2 xor <a, .>` on even wires and `g_3` on odd wires yields the exact scale-1 identity (`crk4_even_odd_2forr_decoupling`, `crk4_iqp_amplitude_eq_4forr_exact`):
       $$\Phi_4\big(b_m,\; (g_2 \oplus \langle a, \cdot \rangle) \circ \mathrm{even},\; g_3 \circ \mathrm{odd},\; b_m\big) = 2^{-m} \sum_{u \in \{0,1\}^m} (-1)^{g_2(u) \oplus g_3(u) \oplus \langle a, u \rangle} = \langle a | H^{\otimes m} U_{g_2 \oplus g_3} H^{\otimes m} | 0^m \rangle.$$
     - **Width-4 bipartite degree-3 `IQP` without `RingCopy` (`crk4_bipartite_iqp_eq_width4_4forr`):** On `m = 3r` qubits (`N = 6r` wires), two layers of disjoint `CCZ` gates under arbitrary wire permutations `tau_2, tau_3` plus arbitrary output mask `a` are computed by width-4 ROBPs (`crk4_disjointCCZShiftedROBP4_eval`), reproducing the exact unitary bipartite degree-3 `IQP` output amplitude `<a | H^{ox 3r} U_{(CCZ o tau_2) xor (CCZ o tau_3)} H^{ox 3r} | 0^{3r}>` at scale `1` (zero exponential folding penalty).
     - **Width-3 inner `#SAT` / `#P` cliff (`crk4_width3_inner_4forr_sat_identity`):** Contrast with `k = 2`, where `Width3ExtremalForrelation.lean` proved every width-3 ROBP has exponentially vanishing `2`-Forrelation `|\Phi_2| <= (36/7)(121/128)^{\lfloor N/3 \rfloor / 2}`. At `k = 4`, keeping `f_1 = f_4 = b_m` (width 4) and restricting both inner ROBPs to **width 3** (`crk4_readOnceCNFROBP3` for read-once clauses in clause order and `crk4_copyBlocksROBP3` for variable-copy equality blocks in variable order) yields the exact counting identity
       $$\Phi_4(b_m, f_2, f_3, b_m) = 1 - 2^{-(m-1)}\big(|g_2^{-1}(1)| + |g_3^{-1}(1)| - 2 \cdot \#\mathrm{SAT}\big),$$
       making exact and multiplicative evaluation `#P`-hard already at inner width 3 (and hitting `|\Phi_4| = 1` on `g_2 = g_3 = 0`).
     - **Universal `CubicHypergraph` and `{H, X, Z, CNOT, Toffoli}` Echo Reductions (`crk4_crossed_4forr_embeds_cubic_iqp`, `crk4_crossed_4forr_embeds_echo_circuit`):** Via Ring-Copy gadgets (`PermutedROBPForrelation.lean`), every cubic phase hypergraph `H` and every quantum circuit `c` over `{H, X, Z, CNOT, Toffoli}` embeds inside width-4 `4`-Forrelation (confirming `GapP`-completeness of exact evaluation, `PostBQP = PP` hardness of multiplicative approximation, and `Scaled-PromiseBQP`-hardness).
  4. **Simultaneously Crossed Two-Sided Exponential ROBP Width + `2^N` Sign-Problem Cliff (`crk4_simultaneously_crossed_both_halves_cliff`):**
     The 3-permutation collapse strictly requires at least one outer pair (`(1, 2)` or `(3, 4)`) to avoid crossing. When both pairs are crossed (`f_1 = f_4 = b_{2r}`, `f_2 = f_3 = b_{2r} o crk4_crossHalfPerm r`), **both** `f_1 xor f_2` and `f_3 xor f_4` simultaneously require ROBP width `>= 2^{2r} = 2^{N/2}` across the midpoint cut, while every strictly positive joint `(y, z)` importance distribution incurs unbiased second moment `>= 2^N`.

---

## 2. Complete `k = 4` Complexity Dichotomy Tables

### 2.1 Permutation-Pattern Dichotomy at `k = 4` (Width `w = poly(N)`)

| Permutation Pattern `(\pi_1, \pi_2, \pi_3, \pi_4)` | Additive `± 1 / poly(N)` | Exact / Multiplicative | Mechanism & Lean 4 Certificate |
| :--- | :--- | :--- | :--- |
| All equal (`\pi_1 = \pi_2 = \pi_3 = \pi_4`) | `GapL subseteq P` | `GapL` | `w_1 w_2 w_3 w_4`-state transfer product (`crk4_all_same_order_4forr_transfer`) |
| Bounded bandwidth `|\pi_r(i) - i| <= B` (`B = O(1)` / `O(log N)`) | `GapL` / `P` | `GapL` / `P` | Width `w * 2^{2B}` sliding-window compiler (`crk4_band_perm_robp_compile`, `crk4_bounded_bandwidth_4forr_exact`) |
| **Right-paired (`\pi_3 = \pi_4`, arbitrary `\pi_1, \pi_2`, arbitrary `f_2 in P/poly`)** | **`PromiseBPP`** | `GapP`-complete (`w >= 4`) | `O(N w_3 w_4)` transfer for `H_{3,4}` + double-Parseval `E[Z_4^2] <= 1` (`crk4_right_paired_transfer_exact`, `crk4_three_perm_4forr_chebyshev_bound`) |
| **Left-paired (`\pi_1 = \pi_2`, arbitrary `\pi_3, \pi_4`, arbitrary `f_3 in P/poly`)** | **`PromiseBPP`** | `GapP`-complete (`w >= 4`) | Reversal symmetry `\Phi_4(f_1,f_2,f_3,f_4) = \Phi_4(f_4,f_3,f_2,f_1)` (`crk4_fourForrAmplitude_reverse`, `crk4_left_paired_4forr_chebyshev_bound`) |
| Even-odd bent decoupling `(b_m, g_2 o even, g_3 o odd, b_m)` | **`PromiseBPP`** (pair-reorder `b_m` with `g_2`) | `#P`-hard (`w_{2,3}=3`), `GapP`-complete / `IQP` `PostBQP` (`w_{2,3}=4`) | Scale-1 unitary `IQP` identity `\Phi_4 = <a | H^{ox m} U_{g_2 xor g_3} H^{ox m} | 0^m>` (`crk4_iqp_amplitude_eq_4forr_exact`, `crk4_bipartite_iqp_eq_width4_4forr`, `crk4_width3_inner_4forr_sat_identity`) |
| **Simultaneously crossed (`\pi_1 \neq \pi_2` and `\pi_3 \neq \pi_4`, width 4)** | **Open (`PromiseBPP` vs. `PromiseBQP`); `O(N 2^{2 sqrt(N)})` on 2D brickwall** | **`GapP`-complete (`PostBQP = PP` mult.)** | Both `f_1 xor f_2` and `f_3 xor f_4` have `>= 2^{N/2}` ROBP width; `2^N` sign-problem wall (`crk4_simultaneously_crossed_both_halves_cliff`, `crk4_crossed_4forr_embeds_cubic_iqp`) |

**Honest complexity subtlety in Even-Odd Bent Decoupling:** Because the canonical bent matching `b_m(x_0, ..., x_{2m-1}) = \bigoplus_{j=0}^{m-1} x_{2j} x_{2j+1}` is invariant under permuting its `m` pairs `j in [m]`, any pair-permutation `\tau_2` applied to `g_2 o even` can be applied simultaneously to `b_m` without changing `b_m`. Hence `(b_m, (g_2 o \tau_2) o even, (g_3 o \tau_3) o odd, b_m)` is actually a **3-permutation** instance (`\pi_1 = \pi_2`), which aligns perfectly with the fact that the scale-1 `IQP` output amplitude `<a | H^{ox m} U_{g_2 xor g_3} H^{ox m} | 0^m> = E_u[(-1)^{g_2(u) xor g_3(u) xor <a, u>}]` can be estimated to additive `± 1/poly(m)` in `PromiseBPP` by uniform `u`-sampling, while its exact and multiplicative evaluation is `#P`-hard (width 3) and `GapP`-complete / `PostBQP = PP`-hard (width 4). Escaping the 3-permutation `PromiseBPP` collapse genuinely requires breaking symmetry on **both** outer pairs `(1, 2)` and `(3, 4)` simultaneously (as realized by `crk4_simultaneously_crossed_both_halves_cliff` and the 2D brickwall lattice `Q_{M_1} xor Q_{P_2}`).

### 2.2 ROBP-Width Dichotomy at `k = 4`

| Width Profile `(w_1, w_2, w_3, w_4)` | Additive `± 1 / poly(N)` | Exact Evaluation | Mechanism & Lean 4 Certificate |
| :--- | :--- | :--- | :--- |
| Outer width `w_1 = w_4 = 2`, arbitrary `f_2, f_3` | Trivial `0` in `PromiseP` (`|\Phi_4| <= (N+1)^2 2^{-N/2}`) | Depends on `(f_2, f_3)` | `L_1` Walsh bound `||W(P)||_1 <= (N+1) 2^{N/2}` (`crk4_width2_outer_4forr_exp_decay`) |
| Same outer order `\pi_1 = \pi_4`, inner width `w_2 = w_3 = 2`, arbitrary `\pi_2, \pi_3` | `GapL subseteq P` | `GapL` | `(N+1)^2`-term rank-1 transfer collapse (`crk4_width2_eval_rank1_decomp`, `crk4_width2_inner_same_outer_exact_collapse`) |
| All width 3 `(3, 3, 3, 3)` | Open whether `|\Phi_4| = Omega(1)` is achievable as `N -> infty` | Open (exact in `GapL` for same order) | Same-order `81 x 81` transfer spectral probe: `MOD_3` reaches `\rho = sqrt(31/32) = 0.98425 < 1`; if any `f_r = 0` with `w_1, w_4 <= 3`, reduces to width-3 `2`-Forrelation `O((121/128)^{N/6})` |
| Outer width `w_1 = w_4 = 4` (`b_m`), inner width `w_2 = w_3 = 3` | `PromiseBPP` in even-odd decoupled form (`|\Phi_4|` reaches `1`) | **`#P`-hard** (`#SAT`) | Read-once CNF x Copy-Blocks width-3 ROBPs (`crk4_readOnceCNFROBP3_eval`, `crk4_copyBlocksROBP3_eval`, `crk4_width3_inner_4forr_sat_identity`) |
| All width `4` `(4, 4, 4, 4)` | `PromiseBPP` if `\pi_1 = \pi_2` or `\pi_3 = \pi_4`; open if simultaneously crossed | **`GapP`-complete** (`PostBQP = PP` mult.) | Scale-1 bipartite degree-3 `IQP` (`crk4_bipartite_iqp_eq_width4_4forr`), universal `CubicHypergraph` & echo circuit (`crk4_crossed_4forr_embeds_cubic_iqp`, `crk4_crossed_4forr_embeds_echo_circuit`), simultaneous width-`2^{N/2}` + `2^N` sign-problem cliff (`crk4_simultaneously_crossed_both_halves_cliff`) |

---

## 3. Lean 4 Mechanization Inventory (`CrossedROBPk4Cliff.lean`)

All 33 audited theorems in [`lean/PvPCore/CrossedROBPk4Cliff.lean`](../lean/PvPCore/CrossedROBPk4Cliff.lean) carry the `crk4_` prefix in `namespace PvPCore`, compile with zero warnings under `lake build`, and depend strictly on `[propext, Quot.sound]` (zero `Classical.choice`, zero `sorryAx`, zero `Lean.ofReduceBool`):

1. **Section 1 — Algebraic `4`-Forrelation Identities & Outer Width-2 Decay:**
   - `crk4_kForrAmplitude_four`: proves `kForrAmplitude [f1, f2, f3, f4] = robpk_fourForrAmplitude f1 f2 f3 f4`.
   - `crk4_fourForrSum_reverse`, `crk4_fourForrAmplitude_reverse`: proves exact time-reversal symmetry `\Phi_4(f_1, f_2, f_3, f_4) = \Phi_4(f_4, f_3, f_2, f_1)`.
   - `crk4_fourForrSum_appendVec`: proves exact multiplicative factorization of `robpk_fourForrSum` over disjoint wire blocks `appendVec`.
   - `crk4_width2_outer_4forr_exp_decay`: proves `|robpk_fourForrSum (P1 o sigma1) f2 f3 (P4 o sigma4)| <= (n + 1)^2 * 2^{2n}` for any width-2 ROBPs `P1, P4`, yielding `|\Phi_4| <= (n + 1)^2 2^{-n/2}`.

2. **Section 2 — 3-Permutation `4`-Forrelation `PromiseBPP` Collapse (`\pi_3 = \pi_4` and `\pi_1 = \pi_2`):**
   - `crk4_rightHalfAmpInt_eq_walsh`, `crk4_fourForrSum_eq_rightHalf`: factors `robpk_fourForrSum` as `\sum_y W(f_1, y) (-1)^{f_2(y)} H_{3,4,\mathrm{int}}(y)` with `H_{3,4,\mathrm{int}}(y) = \widehat{G}(y)`.
   - `crk4_right_paired_transfer_exact`, `crk4_rightPairedTransferProd_row_l1_le`: proves `H_{3,4,\mathrm{int}}(y)` equals the `O(n w_3 w_4)` Kronecker transfer product in the shared order `\sigma` with row `L_1` norm bounded by `4^n` (intermediate integers bounded in `2n + 2` bits).
   - `crk4_walshIntFn_parseval`, `crk4_right_paired_unit_l2_parseval`, `crk4_tailAmpInt_parseval`: proves integer Parseval for general integer functions `G : {0,1}^n -> Int`, exact double-Parseval `\sum_y H_{3,4,\mathrm{int}}(y)^2 = 2^{3n}`, and inductive unitarity `\sum_y \mathrm{tailAmpInt}(fs, y)^2 = 2^{(|fs|+1)n}` for any tail list `fs`.
   - `crk4_three_perm_4forr_importance_expectation`, `crk4_three_perm_4forr_importance_second_moment_le_one`, `crk4_three_perm_4forr_chebyshev_bound`, `crk4_left_paired_4forr_chebyshev_bound`: proves exact rational unbiasedness `E_{P_1}[Z_4] = \Phi_4`, exact `W(f_1, y)^2` denominator cancellation `E_{P_1}[Z_4^2] <= 1`, and `B`-sample `P_1^{\otimes B}` Chebyshev concentration for both right-paired (`\pi_3 = \pi_4`) and left-paired (`\pi_1 = \pi_2`) instances.

3. **Section 3 — Exact Same-Order Transfer, Bandwidth-`B` Compiler, and Width-2 Inner Collapse:**
   - `crk4_all_same_order_4forr_transfer`: exact `w_1 w_2 w_3 w_4`-state transfer contraction of `robpk_fourForrSum` when `\pi_1 = \pi_2 = \pi_3 = \pi_4`.
   - `crk4_band_perm_robp_compile`, `crk4_bounded_bandwidth_4forr_exact`: explicit sliding-window compilation of any width-`w` ROBP under a bandwidth-`B` permutation `|\sigma(i) - i| <= B` into an unpermuted width-`w * 2^{2B}` ROBP, yielding exact `4`-Forrelation contraction in `O(n w_1 w_2 w_3 w_4 2^{8B})`.
   - `crk4_width2_eval_rank1_decomp`, `crk4_width2_inner_same_outer_exact_collapse`: proves every width-2 ROBP sign function `(-1)^{P(x)}` expands as an `(n + 1)`-term sum of rank-1 coordinate products (grouping by the first non-bijective layer), collapsing exact `4`-Forrelation with `\pi_1 = \pi_4` and `w_2 = w_3 = 2` (arbitrary `\pi_2, \pi_3`) to an `(n + 1)^2`-term sum of `w_1 w_4`-state transfer products.

4. **Section 4 — Scale-1 Unitary Degree-3 `IQP`, Width-3 `#SAT`, Universal Echo Circuits, and Two-Sided Crossing Cliff:**
   - `crk4_liftEvenROBP_eval`, `crk4_liftOddROBP_eval`, `crk4_even_odd_2forr_decoupling`, `crk4_iqp_amplitude_eq_4forr_exact`: proves the single-pair identity `\sum_{p, v} (-1)^{up + uv + pq + vq} = 4 \cdot \mathbf{1}[u = q]` and its `m`-wire lifting to `\Phi_4(b_m, (g_2 xor <a,.>) o even, g_3 o odd, b_m) = 2^{-m} W(g_2 xor g_3, a)`.
   - `crk4_disjointCCZShiftedROBP4_eval`, `crk4_bipartite_iqp_eq_width4_4forr`: constructs width-4 ROBPs computing arbitrary linear-shifted disjoint `CCZ` layers on `3r` qubits and embeds arbitrary bipartite degree-3 `IQP` amplitudes at scale `1` without `RingCopy`.
   - `crk4_readOnceCNFROBP3_eval`, `crk4_copyBlocksROBP3_eval`, `crk4_width3_inner_4forr_sat_identity`: constructs width-3 ROBPs for read-once CNF formulas and variable-copy equality blocks, proving exact `#SAT` extraction from inner-width-3 `4`-Forrelation.
   - `crk4_crossed_4forr_embeds_cubic_iqp`, `crk4_crossed_4forr_embeds_echo_circuit`: lifts `CubicHypergraph` and universal `{H, X, Z, CNOT, Toffoli}` echo-circuit amplitudes into width-4 `4`-Forrelation.
   - `crk4_simultaneously_crossed_both_halves_cliff`: packages exact bent reduction, simultaneous `>= 2^{N/2}` ROBP width lower bounds on both `f_1 xor f_2` and `f_3 xor f_4`, and the unconditional `>= 2^N` joint `(y, z)` sign-problem bound into a single theorem.

---

## 4. Rust Verification and Empirical Benchmarks

All 6 release tests in [`rust/tests/test_crossed_robp_k4.rs`](../rust/tests/test_crossed_robp_k4.rs) pass with zero warnings (`RUSTC_WRAPPER=/opt/homebrew/bin/sccache cargo test --release --test test_crossed_robp_k4 -- --nocapture --test-threads=1`, 0.24 s).

### 4.1 Exact Transfer, Parseval, Same-Order, Bandwidth, Scale-1 `IQP`, and Width-3 `#SAT` Verification

| Test Case | Parameters | Reference (FWHT / Analytic) | Engine Output | Max Error |
| :--- | :--- | :--- | :--- | :--- |
| `right_paired_exact` (`bent_vs_disjoint_ccz`, `mod3_vs_tribes`, `spiked_vs_mod4`) | `N = 12` (all 4,096 points each) | `\sum H^2 = 2^{36} = 68,719,476,736` | Exact match on all 4,096 points x 3 pairs | `0` (`I256`) |
| `same_order_4forr` | `N = 12`, 4 distinct width-4 ROBPs | `-0.0058212280` | `-0.0058212280` | `0.00e0` |
| `bandwidth1_4forr` | `N = 8`, bandwidth-1 compiled DP | `-0.0312500000` | `-0.0312500000` | `0.00e0` |
| `scale1_iqp` (`a in {0, 5, 19, 42, 63}`) | `m = 6`, `N = 12`, bipartite disjoint `CCZ` | `+0.625, +0.125, -0.125, 0.000, -0.125` | `+0.625, +0.125, -0.125, 0.000, -0.125` | `0.00e0` |
| `width3_sharp_sat` | `v = 4`, `m = 8`, `N = 16`, `#SAT = 8`, `|g_2| = 147`, `|g_3| = 16` | `-0.14843750` | `-0.14843750` | `0.00e0` |
| `brickwall_k4` (Clifford `Q_{M_1} xor Q_{P_2}`) | `N = 16` (`4 x 4`), slice DP vs. FWHT | `+0.0039062500` (`S_2 = 65,536`) | `+0.0039062500` (`S_2 = 65,536`) | `0.00e0` |
| `brickwall_k4_ccz` (Non-Clifford cubic `CCZ` rows) | `N = 16` (`4 x 4`), slice DP vs. FWHT | `+0.0168457031` (`S_2 = 282,624`) | `+0.0168457031` (`S_2 = 282,624`) | `0.00e0` |
| `brickwall_k6` (Clifford `6 x 6`, `O(N 2^{2 sqrt(N)})`) | `N = 36` (`6 x 6`), exact slice DP | `2^{-18} = +0.0000038147` | `S_2 = 68,719,476,736`, `\Phi_4 = +0.0000038147` | Exact (`I256`) |
| `brickwall_k6_ccz` (Cubic `CCZ` `6 x 6`, `O(N 2^{2 sqrt(N)})`) | `N = 36` (`6 x 6`), exact slice DP | Non-Clifford 36-qubit crossed `4`-Forrelation | `S_2 = 399,314,518,016`, `\Phi_4 = +0.0000221664` | Exact (`I256`) |

### 4.2 Three-Permutation `PromiseBPP` Estimator vs. Simultaneously Crossed 4-Permutation Variance Cliff

| Benchmark | `N` | Exact `\Phi_4` | 3-Perm MoM Estimate | 3-Perm `E[Z_4^2]` (Exact / Emp.) | Crossed Uniform / CT `E[W^2]` (`= 2^N`) | Crossed Nested (`B = 16`) `E[W^2]` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| `3perm_bpp_vs_fwht` | `12` | `+0.039062` | `+0.020000` (`err = 0.01906`) | `emp = 0.2545` (`<= 1`) | — | — |
| `3perm_bpp_vs_fwht` | `14` | `+0.015625` | `+0.020000` (`err = 0.00438`) | `emp = 0.3200` (`<= 1`) | — | — |
| `3perm_bpp_N48` (analytic) | `48` | `+0.500000` | `+0.486667` | `emp = 1.000000` (`<= 1`) | — | — |
| `3perm_bpp_N48_ccz` (`w_3 = w_4 = 4`) | `48` | — | `+0.003516` | `emp = 0.347073` (`<= 1`) | — | — |
| `contrast_N=12` | `12` | `+0.05273` | `+0.11229` | `1.000000 / 1.0339` | `4,096.0 / 4,096.0` | `264.2` |
| `contrast_N=14` | `14` | `+0.00671` | `+0.00219` | `1.000000 / 0.8554` | `16,384.0 / 16,384.0` | `988.3` |
| `contrast_N=16` | `16` | `+0.00726` | `+0.02943` | `1.000000 / 1.1095` | `65,536.0 / 65,536.0` | `4,298.5` |

---

## 5. Candid Open Questions

1. **All-width-3 `4`-Forrelation asymptotic amplitude:** For `k = 2`, `Width3ExtremalForrelation.lean` rules out `|\Phi_2| = \Omega(1)` whenever one side has width `<= 3`. At `k = 4`, outer width 4 + inner width 3 already reaches `|\Phi_4| = 1` and `#P`-hard exact evaluation (`crk4_width3_inner_4forr_sat_identity`), while outer width 2 decays as `(N+1)^2 2^{-N/2}` (`crk4_width2_outer_4forr_exp_decay`). For *all four* ROBPs having width 3, exact spectral-radius calculations on `81 x 81` same-order transfer matrices find maximum spectral radius `\sqrt{31/32} \approx 0.98425 < 1` (attained by `MOD_3`, yielding `\Phi_4(\mathrm{MOD}_3^4) = +0.4766, -0.6308, +0.2497, -0.4921, +0.1127` at `N = 6, 9, 12, 18, 36`). Whether any permuted all-width-3 `4`-tuple sustains `|\Phi_4| = \Omega(1)` as `N -> \infty` remains open.
2. **Constant-gap complexity of simultaneously crossed 4-permutation width-4 `4`-Forrelation:** The 3-permutation collapse (`PromiseBPP`), bounded-bandwidth collapse (`GapL` / `P`), and 2D brickwall `O(N 2^{2 sqrt(N)})` contraction delineate every known tractable island at `k = 4`. Determining whether constant-gap `± 1 / poly(N)` estimation of simultaneously crossed expander-permuted width-4 `4`-Forrelation is `PromiseBQP`-complete or admits a non-CT-state `PromiseBPP` algorithm remains open.
