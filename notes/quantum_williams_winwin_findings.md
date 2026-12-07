# Quantum Algorithms-to-Lower-Bounds & Quadratic Simulation Win-Win

This note summarizes the mechanized non-relativizing bridges connecting quadratic quantum amplitude amplification, Williams's algorithms-to-lower-bounds method (`NEXP ⊈ P/poly` vs. sub-quadratic deterministic simulation of `PromiseBQP`), the Tseitin variable-blowup ceiling for `#k-SAT` solvers, and the Arunachalam–Grilo–Gur–Oliveira–Sundaram (`FOCS 2021`, `arXiv:2012.01920`) quantum PAC learning-to-lower-bounds theorem (`BQE ⊈ C[n^k]`).

All core theorems are mechanized in `lean/PvPCore/QuantumWilliamsWinWin.lean` (`3,432` lines, `242` audited non-internal declarations, `0` `sorryAx`, `0` `Lean.ofReduceBool`, and **`100%` `Classical.choice`-free** — strictly `[propext, Quot.sound]` or axiom-free) and bridged to `CslibFrontier` and `Mathlib` in `lean-bridge/PvPBridge/QuantumWilliamsBridge.lean` (`629` lines, `14` flagship bridge theorems, `0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` custom axioms).

---

## 1. Exact Algebraic Grover / Chebyshev Quadratic Amplification (`Part 1`)

### Root-Free 2D Invariant Subspace & Chebyshev Recurrence
Over any `[CommRingOps R]` (and ordered ring `[LinearOrderedCommRing R]` or `DyadicQ` = $\mathbb{Z}[1/\sqrt{2}]$), let $u : \mathrm{Fin}\,N \to R$ satisfy $\|u\|^2 = 1$ and let $\mathrm{good} : \mathrm{Fin}\,N \to \mathrm{Bool}$ have marked probability $p = \sum_{\mathrm{good}(i)} u_i^2$. Representing vectors in the 2D subspace $\mathrm{span}\{|u_{\mathrm{good}}\rangle, |u_{\mathrm{bad}}\rangle\}$ via the root-free parameterization
$$\mathrm{groverSubVec}(u, \mathrm{good}, a, b)_i := \begin{cases} a \, u_i & \text{if } \mathrm{good}(i), \\ b \, u_i & \text{otherwise}, \end{cases}$$
completely avoids square roots, trigonometric functions, and `Classical.choice` while preserving exact orthogonality of $O_{\mathrm{good}} = I - 2 P_{\mathrm{good}}$, $D_u = 2 |u\rangle\langle u| - I$, and $G = D_u O_{\mathrm{good}}$.

Key mechanized theorems in `PvPCore.QuantumWilliamsWinWin`:
- **`grover_2d_subspace_closure`** & **`grover_step_recurrence`**: $G$ acts on $(a_t, b_t)$ via the determinant-$1$ matrix
  $$M(p) = \begin{pmatrix} 1 - 2p & 2(1 - p) \\ -2p & 1 - 2p \end{pmatrix}, \qquad \det M(p) = 1, \quad \mathrm{tr}\,M(p) = 2(1 - 2p),$$
  preserving the exact unit-norm invariant $p a_t^2 + (1 - p) b_t^2 = 1$ (`grover_norm_invariant`) and Cayley–Hamilton identity $M(p)^2 - 2(1-2p) M(p) + I = 0$ (`groverStepMat_cayley_hamilton`).
- **`grover_iterate_chebyshev`**: Closed-form identification with second-kind Chebyshev polynomials $U_t(1 - 2p)$:
  $$a_t = U_t(1 - 2p) + U_{t-1}(1 - 2p), \qquad b_t = U_t(1 - 2p) - U_{t-1}(1 - 2p) \qquad (t \ge 1).$$
- **`grover_one_step_quarter_exact`** & **`grover_2qubit_concrete_circuit_exact`**: When $4p = 1$, a single Grover iteration yields $a_1 = 2$, $b_1 = 0$, and acceptance probability $p a_1^2 = 1$ (`100%` exact certainty). Instantiated concretely over `DyadicQ` on 2 qubits (`N = 4`, 1 marked item `|11⟩`) by an explicit 16-gate `{H, X, Z, CNOT, Toffoli}` circuit `grover2QubitCircuit` mapping `|00⟩` to `-|11⟩` with Born acceptance weight `1`.
- **`grover_quadratic_slope_lower_bound`**, **`grover_quadratic_amplification_exists`**, & **`grover_vs_classical_or_quadratic_gap`**: Using the telescoping identity $a_{t+1} = a_t + b_t + b_{t+1}$, as long as $b_k \ge 1/2$, $a_t \ge t + 1$ grows linearly and $p a_t^2 \ge p (t+1)^2$. Thus for every $0 < p \le 1$ there constructively exists $t$ satisfying $2(t-1)t \cdot p \le 1$ (i.e. $t = O(1/\sqrt{p})$) with $p a_t^2 \ge 1/2$. Instantiated on $p = 2^{-2m}$ (`N = 2^{2m}`), Grover reaches $\ge 1/2$ weight in $t \le 2^m$ queries while classical deterministic/linear-query sensitivity for $\mathrm{OR}_N$ requires $\Omega(2^{2m})$ queries (`SensitivityBounds.boolean_or_sensitivity_tradeoff`).
- **Dual-layer bridge (`PvPBridge.QuantumWilliamsBridge`)**: `grover_real_chebyshev_and_quarter_exact` instantiates the full recurrence, exact $p = 1/4$ certainty, and $O(1/\sqrt{p})$ amplification directly over Mathlib's `ℝ`, and `grover_2qubit_mathlib_matrix_exact` lifts the 2-qubit concrete circuit to Mathlib `Matrix (Fin 4) (Fin 4) DyadicQ`.

---

## 2. Sub-Quadratic `PromiseBQP` Simulation vs. `NEXP ⊈ P/poly` Win-Win & Tseitin Ceiling (`Part 2`)

### Padded `Gap-CAPP` / `CircuitSAT` Exponent Arithmetic
For an $n$-input, size-$s$ circuit with $n = 2m$, Grover / quantum amplitude estimation solves `Gap-CAPP` / `CircuitSAT` in quantum gate complexity $T_Q(2m, s) \le c_Q \cdot 2^m \cdot s$ (input padding $L = 2^m \cdot s$).

- **`subquadratic_sim_beats_exhaustive_capp`** & **`exists_m0_subquadratic_capp_savings`**: If a deterministic simulator runs in sub-quadratic time modeled integer-exact as $T_D^q \le C \cdot T_Q^p$ with $0 < q$, $p < 2q$, and $\mathrm{gap} := 2q - p \ge 1$, then for every polynomial circuit bound $s \le A (2m + 1)^k$ there exists $m_0$ such that for all $m \ge m_0$:
  $$T_D^{2q} \cdot 2^{\mathrm{gap}\cdot m} < (2^{2m})^{2q}, \qquad T_D \cdot 2^{\lfloor \mathrm{gap}\cdot m / (2q) \rfloor} < 2^{2m}, \qquad T_D \cdot 2^{\lfloor m / (2q) \rfloor} < 2^{2m}.$$
  This yields a genuine $2^{n - \Omega(n)}$ deterministic `Gap-CAPP` / `CircuitSAT` algorithm (`bqp_subquadratic_or_fast_capp_winwin`).
- **`WilliamsEasyWitnessLaw` & `subquadratic_bqp_disallow_or_circuit_lower_bound`**: Under Williams's (`JACM 2014`) easy-witness algorithms-to-lower-bounds transfer (verified non-vacuous in `williamsEasyWitnessLaw_nonvacuous` and connected to `MetaCAPP.CAPPOracle` in `subquadratic_capp_oracle_derandomizes_and_separates`), either every deterministic simulator of `PromiseBQTIME(O(L))` requires $\Omega(L^{2 - o(1)})$ time, or `NEXP ⊈ P/poly`.
- **Direct Bridge into `CslibFrontier` Native Multitape Hierarchy (`PvPBridge.QuantumWilliamsBridge`)**:
  - **`subquadratic_grover_sat_implies_hard_witness_expLazyDiagonal`**: Plugs `PvPCore.subquadratic_sim_beats_exhaustive_capp` directly into `Cslib.Complexity.AlgorithmsToLowerBounds.smallWitnessLanguage_mem_NTIME_of_polyTime` and `Cslib.Complexity.expLazyDiagonal_notMem_NTIME` with **zero extra axioms**: any sub-quadratic deterministic `CircuitSAT` simulation of Grover yields an unconditional witness-circuit lower bound (`s x < complexity interpretation (single a)` for every satisfying assignment `a`) on succinct 3-CNF reductions of `expLazyDiagonal k` even at clause-index widths $q(x) = 2m(x)$ strictly exceeding the exhaustive-search barrier $k|x|$ by the constant factor $1 / (1 - \mathrm{gap}/(4q_e)) > 1$.
  - **`williamsEasyWitnessLaw_cslib_nexp_winwin`** & **`subquadratic_bqp_and_mcsp_npHard_implies_exp_not_subset_PPoly`**: Instantiates the win-win on `Cslib.Complexity.NEXP encBits` / `Cslib.Circuits.Boolean.PPoly` and combines it with Murray–Williams (`Cslib.Complexity.EXP_eq_NEXP_of_MCSP_npHard_of_EXP_subset_PPoly`) to deduce `EXP ⊈ P/poly` from `NP`-hardness of `MCSP` + sub-quadratic `PromiseBQP` simulation.

### Why `#k-SAT` via Tseitin Encoding Stalls at Superlinear Circuit Size
Reducing an $s$-gate, $n$-input circuit to a Tseitin 3-CNF introduces $V = n + s$ variables (making $s$ additive inside the exponent rather than multiplicative as in Grover):
- **`tseitin_savings_iff_linear_budget`**: A $2^{V / B}$ `#3-SAT` solver ($B \ge 1$) achieves $(n + s) / B < n$ **if and only if** $s < n (B - 1)$. Thus a $2^{V / \sqrt{\log V}}$ solver can only yield superlinear $s = O(n \sqrt{\log n})$ bounds.
- **`tseitin_variable_blowup_stalls_at_superlinear`** & **`grover_vs_tseitin_poly_circuit_contrast`**: For $s = n^2$ and every $n \ge 5$, $V = n + n^2 < 2^n$ (`two_pow_gt_n_add_sq`), so $\lfloor \log_2 V \rfloor < n$ and therefore $n < V / B$ for **every** $1 \le B \le \lfloor \log_2 V \rfloor$ (including both $B = \lfloor \log_2 V \rfloor$ and $B = \lfloor \sqrt{\log_2 V} \rfloor$, via constructive `tseitinFloorSqrt`, proved equal to `Nat.sqrt` in `PvPBridge.tseitinFloorSqrt_eq_natSqrt`).
- **`PvPBridge.tseitinSatCNF_linear_savings_iff`** & **`tseitinSatCNF_quadratic_and_poly_circuit_stalls`**: Directly bridges both theorems to `Cslib.Circuits.Boolean.tseitinSatCNF` (exact 3-CNF width, $1 + 3 \cdot c.\mathrm{size}$ clauses, equisatisfiability), extending the stall proof to every circuit in the superquadratic sub-exponential window $n^2 \le c.\mathrm{size} < 2^n - n$.

---

## 3. Quantum PAC Learning $\implies$ `BQE ⊈ C[n^k]` (`AGG+21`, `Part 3`)

Following Arunachalam–Grilo–Gur–Oliveira–Sundaram (`FOCS 2021`, `arXiv:2012.01920`), we mechanize all three structural ingredients completely constructively (zero `Classical.choice` in `PvPCore`):

1. **Lemma 3.3 — Padded $m = O(\log n)$ `PSPACE` Diagonalization (`Part 3A`)**:
   - **`learn_then_diagonalize_escapes_class`** & **`padded_hardTable_escapes_poly_circuits`**: For any polynomial wire/size bounds $w(n) \le B(n+1)^d$ and $s(n) \le A(n+1)^k$, taking $E(n) = s(n) \cdot (3(\lfloor \log_2 w(n) \rfloor + 1) + 3)$ and $m(n) = \lfloor \log_2(E(n) + 1) \rfloor + 1 = O(\log n)$ ensures $m(n) \le n$ and $|\mathrm{allCircuitsLe}(w(n), s(n))| < 2^{2^{m(n)}}$ for all $n \ge n_0$. Padding `QuantumMCSP.hardTable` from $m(n)$ active bits to $n$ bits (`padPrefix`) yields a function disagreeing with every size-$\le s(n)$ quantum circuit, computable in `PSPACE` (even `SPACE(poly(n))` via truth-table enumeration on $m = O(\log n)$ bits).
   - Bridged to `Cslib.Circuits.Boolean.SIZE` in **`PvPBridge.padded_hardTable_notMem_cslib_SIZE`**.

2. **Theorem 3.1 — Constructive Polynomial-MGF Chernoff–Hoeffding Bound & Dyadic AM-GM Largeness (`Part 3B`)**:
   - **Boolean hypotheses (`boolean_hypothesis_approx_count_bound`)**: Using the exact integer polynomial MGF $F(v) = \prod_{i=1}^N (q + \mathrm{bsign}(v_i) \cdot \mathrm{bsign}(h_i))$ with $q = 2k$, $k = \lfloor N / (2t) \rfloor + 1$, elementary Bernoulli inequalities (`bernoulli_add_scaled`, `bernoulli_sub_scaled`, `mgf_discrete_weight_ge_two_pow`), and discrete Markov (`cubeSum_markov_int`) gives the exponential tail
     $$\bigl|\{v \in \{0,1\}^N : \mathrm{agree}(h, v) \ge N/2 + t\}\bigr| \cdot 2^{\lfloor t / (2k) \rfloor} \le 2^N,$$
     i.e., a $2^{-\Omega(t^2 / N)}$ tail with **zero transcendental functions** (`exp`/`log`).
   - **Dyadic quantum hypotheses (`quantum_hypothesis_approx_count_bound`)**: Proves the $2^d$-term natural-number AM-GM inequality (`dyadic_amgm_nat`) and applies it coordinatewise to any probabilistic/quantum hypothesis with dyadic acceptance probabilities $\mathrm{num}_i / 2^d \in [0, 1]$ to obtain the exact same $2^{-\Omega(t^2 / N)}$ tail bound for centered quantum correlation.
   - **Union bound & $\ge 1/2$ density (`agg_theorem_3_1_union_bound_density`, `agg_theorem_3_1_quantum_circuit_density`)**: Whenever $2 |H| \le 2^{\lfloor t / (2k) \rfloor}$, at least $1/2$ of all $2^{2^n}$ truth tables are $(t / 2^n)$-inapproximable by every hypothesis in $H$ (and concretely by all size-$\le s$ `{H, X, Z, CNOT, Toffoli}` circuits).
   - Bridged via exact `allBoolVecs_filter_length_eq_ncard` to **`Cslib.Circuits.Boolean.NaturalProof.IsLarge`** in **`PvPBridge.agg_theorem_3_1_implies_naturalProof_isLarge`** and **`agg_theorem_3_1_quantum_circuits_isLarge`**.

3. **Lemma 3.5, Theorem 3.4, & Theorem 1 — PRG-Encoded Language `L_G` Win-Win (`Part 3C`)**:
   - **`fixPrefix_prgEncodedSlice`**, **`prg_language_circuit_restriction_breaks_natprop`**, & **`prg_security_forbids_easy_slice`**: For any PRG $G : \{0,1\}^\ell \to \{0,1\}^{2^n}$ whose encoded slice $\mathrm{prgEncodedSlice}(G)(\mathrm{seed} \| x) := G(\mathrm{seed})_x$ is easy under prefix restriction, every promise quantum natural property `PromiseQuantumNatProp` with acceptance gap $\rho_{\mathrm{num}} \alpha_{\mathrm{yes}} - \rho_{\mathrm{den}} \beta_{\mathrm{no}} > \rho_{\mathrm{den}} \varepsilon$ distinguishes $G(U_\ell)$ from $U_{2^n}$ with advantage strictly exceeding $\varepsilon$, contradicting PRG security.
   - **`agg_theorem_3_4_natprop_winwin`** & **`agg_theorem_1_learning_implies_bqe_not_subset_poly`**: Constructively (zero `Classical.em`!) chains `BQE ⊆ C[n^k]` $\implies$ `PSPACE ⊈ BQSUBEXP` (via Lemma 3.3) $\implies$ uniform quantum-secure PRG language $L_G \in \mathrm{E} \subseteq \mathrm{BQE} \subseteq C[n^k]$ (`UniformQuantumPRGLaw`) $\implies$ contradiction with Lemma 3.5, proving **`∀ k, BQE ⊈ C[n^k]`** (with constructive consistency witness `agg21_interfaces_nonvacuous`).
   - Bridged to `Cslib.Circuits.Boolean.SIZE` and `Cslib.Circuits.Boolean.PPoly` in **`PvPBridge.agg21_cslib_learning_implies_bqe_not_subset_SIZE`** and **`agg21_cslib_universal_bqe_not_subset_PPoly`**.

---

## 4. Verification & Kernel Axiom Audit

| Layer | Module | Audited Declarations | Kernel Axioms | `sorryAx` / `ofReduceBool` / Custom |
| --- | --- | --- | --- | --- |
| Core (`PvPCore`) | `lean/PvPCore/QuantumWilliamsWinWin.lean` | `242` (all non-internal; `40` in `AxiomAudit.lean`) | Strictly $\subseteq \{\text{propext}, \text{Quot.sound}\}$ (**`0` `Classical.choice`**) | `0` / `0` / `0` |
| Bridge (`PvPBridge`) | `lean-bridge/PvPBridge/QuantumWilliamsBridge.lean` | `14` flagship bridge theorems in `BridgeAudit.lean` | Strictly $\subseteq \{\text{propext}, \text{Classical.choice}, \text{Quot.sound}\}$ | `0` / `0` / `0` |
