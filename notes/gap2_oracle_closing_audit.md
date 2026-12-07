# End-to-End Relativized `CL^O ⊈ QCL^O` Oracle Separation Audit

## Overview

`lean/PvPCore/QuantumCatalyticOracleClosing.lean` (5,216 lines, `namespace PvPCore`) closes both halves of the relativized separation `CL^O ⊈ QCL^O` end-to-end in Lean 4 without any remaining polynomial-representation hypothesis or unformalized halting-time reduction:

1. **Part 1 — Actual $T$-Query Mixed-Oracle Quantum Circuits (`MixedOracleQAlg`) $\to$ Exact Falling-Factorial Lower Bound (`M + 1 ≤ 2T`)**:
   Eliminates the `List (DiffMonomialTerm R)` input hypothesis from `HeavyTailQCL.eqp_oracle_degree_lower_bound`. Any general $T$-query quantum algorithm over `ComplexPair R` (for any `[LinearOrderedCommRing R]`) querying both $U_{O_{\mathrm{ans}}}$ and $U_\Pi$ with arbitrary fixed intermediate operators $V_t$ is compiled symbolically into matching-indicator polynomials, pruned of contradictions, counted via an exact 3-peel bipartite-matching bijection, and linked directly to `HeavyTailQCL.eqp_oracle_degree_lower_bound`.
2. **Part 2 — Relativized `BFM+25` §4 Equal-Halting-Time & Worst-Case Runtime (`QCL^O ⊆ EQP^O`) + Unitary Deferred-Measurement Compiler $\to$ Unconditional `CL^O ⊈ QCL^O`**:
   Formalizes stepwise exact quantum catalytic machines (`StepwiseQCLMachine` and `OracleQCLMachine`), proves exact Kraus scalar rigidity from both pure-state restoration and single-EPR restoration (`BFM+25` Theorem 8), proves the exact worst-case halting bound $T_{\mathrm{exact}} \le D_s$ via Nilpotent-Krylov orthogonal-slice linear independence (`BFM+25` Theorem 9), compiles any $D_s$-horizon `OracleQCLMachine` into an explicit unitary `(D_s * q_step)`-query `MixedOracleQAlg`, and combines with `HeavyTailQCL.cl_oracle_alg_correct_and_restores` on `OracleSlice (2^(4n) - 2^n) (2^n)`.

---

## Proof Chain Architecture

### Part 0: Constructive Complex Linear Algebra & Matching Enumeration
- `exists_nonzero_kernel_complex` (`QuantumCatalyticOracleClosing.lean:145`) & `complex_linIndep_card_le` (`:210`): Fraction-free Bareiss-style elimination over `ComplexPair R` (integral domain for any `[LinearOrderedCommRing R]`) establishing that $m$ linearly independent vectors in $(\text{ComplexPair } R)^N$ satisfy $m \le N$.
- `allMatchings_nodup` (`:668`): Proves duplicate-free enumeration of all injective size-$k$ partial matchings in `HeavyTailQCL.allMatchings N0 M k`.

### Part 1: Mixed-Oracle Circuit $\to$ Symbolic Matching Polynomials $\to$ `M + 1 ≤ 2T`
- **2-Qubit XOR Unitary Oracles (`Fin 4`)**:
  - `oracleAnsMat O` (`oracleAnsMat_unitary`, `:935`): Encodes `ans0 ↦ 2`, `ans1 ↦ 3`, `bot ↦ 0` (identity). On `Sum.inr s` and on matched `u ∈ B'`, $U_{O_{\mathrm{ans}}}$ acts identically; on unmatched `u ∉ B'` (`F_u = 1`), it XORs the 2-bit answer register with `(1, a_bit)`. Hence every `a_bit`-dependent amplitude change carries an explicit `F_u` factor and degree $\le 1$.
  - `oraclePiMat O` (`oraclePiMat_unitary`, `:939`): Acts via the involution `O.oPi` with matrix entries `X_{u,s}` (`Sum.inl u ↔ Sum.inr s`), `F_u` (`Sum.inl u` diagonal), and `G_s` (`Sum.inr s` diagonal), independent of `a_bit` and degree $\le 1$.
- **Exact Symbolic Expansion & Difference Factorization**:
  - `mixedAlgStatePolyTriple_spec` & `mixedAlgDiffSymPoly_spec` (`:1827`): Inductively represents `ψ_1(O)`, `ψ_0(O)`, and `ψ_1(O) - ψ_0(O)` at step $t \le T$ as exact `SymMatchingPoly` polynomials of degree $\le t$, with every monomial in `ψ_1 - ψ_0` containing at least one `F_u` literal. Using $|z_1|^2 - |z_0|^2 = \mathrm{Re}((z_1 - z_0)\overline{z_1 + z_0})$, `acceptProb(a_bit = true) - acceptProb(a_bit = false)` is represented exactly by a degree-$\le 2T$ `SymMatchingPoly` where every term has $\ge 1$ `F_u` literal.
- **Constructive Deduplication, Contradiction Pruning, & 3-Peel Bijection**:
  - `dedupSymMonomial_eval_eq` (`:1989`): Idempotent collapse (`b && b = b`) preserving `F_u` presence.
  - `pruneSymMonomial_spec` (`:2041`): Uses `DecidableEq`-based `qcoMemBool` / `qcoCheckNodup` (avoiding `Fin.instLawfulEqOrd`) to drop every contradictory monomial (`X_{u,s1} X_{u,s2}`, `X_{u1,s} X_{u2,s}`, `X_{u,s} F_u`, `X_{u,s} G_s` evaluate to `0` on every valid `OracleSlice`), leaving only clean disjoint monomials with $a + b + c \le 2T$ and $b \ge 1$.
  - `cleanMonomial_matching_count_eq` (`:2831`): Exact 3-peel bijection (peeling $G_s$, then $F_u$, then $X_{u,s}$ via `htSuccAbove` / `htPredAbove` and `htList_length_eq_of_bijection`) proving that a clean $(a, b, c)$ monomial is satisfied by exactly $\binom{N_0 - a - b}{k - a} \cdot (M - a - c)^{\underline{k - a}}$ matchings of size $k$ (matching `monomialMatchingCount`).
- **Denominator-Cleared Reduction & Unconditional Lower Bound**:
  - `compileToDiffTerms_eval_eq` (`:2971`) & `mixed_quantum_alg_diff_expectation_is_poly_vanishing_at_N0` (`:3016`): Multiplies each clean term by the exact falling-factorial clearing factor $(N_0 - a - b)^{\underline{2T - a - b}} (M - a - c)^{\underline{2T - a - c}}$ to assemble `List (DiffMonomialTerm R)` matching `HeavyTailQCL.diffPolyFromTerms` with `b ≥ 1` and `a + b + c ≤ 2T` over any `[LinearOrderedCommRing R]`.
  - `no_T_query_mixed_eqp_alg_solves_oracleSlice` (`:3057`, alias `no_T_query_mixed_quantum_alg_decides_oracle_slice`, `:3102`): Any $T$-query `MixedOracleQAlg` separating `O.a_bit = true` (`acceptProb = C_unit ≠ 0`) from `O.a_bit = false` (`acceptProb = 0`) on `OracleSlice N0 M` (`M < N0`) satisfies **`M + 1 ≤ 2 * T`**.

### Part 2: `BFM+25` §4 (`QCL^O ⊆ EQP^O`), Deferred-Measurement Compilation, & `CL^O ⊈ QCL^O`
- **Exact Kraus Scalar Rigidity (Pure-State & Single-EPR)**:
  - `qcl_kraus_scalar_of_pure_restoration` (`:3285`): If $\sum_\alpha |K_\alpha \tau\rangle\langle K_\alpha \tau| = C_s |\tau\rangle\langle \tau|$ for all catalyst states $\tau$, orthogonality testing on $(|j\rangle, |k\rangle)$ and $(|j\rangle + |k\rangle, |j\rangle - |k\rangle)$ forces $K_\alpha = \lambda_\alpha I_{D_c}$ with zero division.
  - `qcl_kraus_scalar_of_epr_restoration` (`:3342`): Single maximally entangled state $|\Omega\rangle = \sum_j |j\rangle|j\rangle$ restoration forces $D_c \mathrm{vec}(K_\alpha) = \mathrm{Tr}(K_\alpha)\mathrm{vec}(I_{D_c})$, hence $K_\alpha = \lambda_\alpha I_{D_c}$ via integral-domain cancellation of `natCast D_c ≠ 0`.
  - `StepwiseQCLMachine.restoresPure_of_restoresEPR` (`:3758`): Reduces single-EPR restoration to pure-state restoration for any `StepwiseQCLMachine`.
- **`BFM+25` Theorem 8 (Catalyst-Independent Halting Distribution)**:
  - `stepwise_norm_conservation` (`:3668`) & `qcl_step_halt_prob_catalyst_independent` (`:3816`): Every step's halting probability $p_{\mathrm{halt}}(t \mid \tau) = p_t \cdot \|\tau\|^2$ and survival probability $s_t \cdot \|\tau\|^2$ are strictly independent of the catalyst state $\tau$, and the remaining running branch vanishes at `T_bound`.
- **`BFM+25` Theorem 9 (Worst-Case Runtime $T_{\mathrm{exact}} \le D_s$)**:
  - `StepwiseQCLMachine.runState_catalyst_orth` (`:3884`): Proves exact same-time catalyst orthogonality $\langle \mathrm{runState}_t |j\rangle \mid \mathrm{runState}_t |k\rangle \rangle = \delta_{j,k} \cdot \mathrm{survProb}(t)$ by induction on $t$.
  - `qcl_worst_case_runtime_le_clean_dim` (`:3995`, alias `qcl_kac_worst_case_halting_bound`, `:4165`): Avoids informal cross-time orthogonality assumptions; instead applies `matPow M.runOp (tPrev - t0)` to annihilate strictly later times in any nontrivial linear dependence among $\{\mathrm{runState}_t |j\rangle : t < t^*, j < D_c\}$ and takes inner products against $\mathrm{runState}_{t^*-1} |j_{\mathrm{bad}}\rangle$. Invoking `complex_linIndep_card_le` yields $t^* \cdot D_c \le D_s \cdot D_c \implies t^* \le D_s$, so `runState t τ = 0` for all $t \ge D_s$, `haltState t τ = 0` for all $t > D_s$, and `totalAccProb T_bound τ = totalAccProb D_s τ`.
- **Exact Unitary Deferred-Measurement Compilation**:
  - `compileOracleQCLToMixedAlg` (`compileOracleQCLToMixedAlg_unitary`, `:4641`; `compileOracleQCLToMixedAlg_acceptProb_eq`, `:4664`): Extends the workspace register by `(T + 1) * 2` ancilla blocks, lifts `oracleMat` block-diagonally (`qco_matCast_oracleMat_eq_blockDiag`), and freezes halted branches at each step via an explicit unitary involution (`dmFreezeMat`) into step-stamped frozen blocks whose squared norm is preserved under all subsequent unitary oracle calls. Achieves exact Born-rule equality `A.acceptProb O = (Q.instantiate O).totalAccProb T (stdKet 0)` in `T * q_step` mixed oracle queries.
- **Unconditional End-to-End Separation**:
  - `oracle_qcl_clean_dim_lower_bound` (`:5102`) & `oracle_qcl_clean_dim_lower_bound_epr` (`:5155`): Any `OracleQCLMachine` deciding `OracleSlice N0 M` (`M < N0`) with exact catalyst restoration (pure-state or single-EPR) at arbitrary oracle-dependent halting times `T_bound(O)` satisfies **`M + 1 ≤ 2 * (D_s * q_step)`**.
  - `oracleSlice_size_lt` (`:5171`) & `cl_separates_from_qcl_on_oracleSlice` (`:5193`): For every $n \ge 1$ on `OracleSlice (2^(4n) - 2^n) (2^n)`:
    1. `clOracleAlg` decides `O.a_bit` with exact `0` error and restores every catalytic tape $\tau$.
    2. No `OracleQCLMachine` with `2 * (D_s * q_step) ≤ 2^n` can decide the family with exact catalyst restoration over any `[LinearOrderedCommRing R]`.

---

## Verification & Axiom Audit

- **Build**: `cd lean && lake build` completed cleanly (**72/72 jobs**, **0 errors**, **0 warnings**, **0 FQN collisions** across `lean/PvPCore/*.lean`).
- **Axiom Audit (`lean/PvPCore/AxiomAudit.lean`)**: All **34/34** audited flagship theorems depend solely on `[propext, Quot.sound]`.
- **Exhaustive Module Audit**: Every declaration in `PvPCore.QuantumCatalyticOracleClosing` (**823/823** total declarations, **302/302** public theorems) depends exclusively on `{propext, Quot.sound}` (or no axioms):
  - **`sorryAx`**: `0`
  - **`Classical.choice`**: `0`
  - **`Lean.ofReduceBool`**: `0`
  - **Custom axioms**: `0`
