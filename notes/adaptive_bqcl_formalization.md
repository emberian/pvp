# Formalization Summary: `BQCL ⊆ DQC_1` Algebraic Core, 2-Register $\mathbb{F}_4$ Quantum Ben-Or–Cleve, & Zero-Clean-Qubit `NC^1` Phase Oracle

## Overview

Module `lean/PvPCore/AdaptiveBQCLCollapse.lean` (wired as Pillar 28 in `lean/PvPCore.lean` and audited in `lean/PvPCore/AxiomAudit.lean`) provides a complete, **100% `Classical.choice`-free** and **`0`-`sorryAx`** Lean 4 mechanization of the algebraic and operator-theoretic cores developed in `notes/discovery_qnc1_and_adaptive_bqcl.md` (Theorems A1–A4, Theorem B4, and Theorem B5).

- **Total public declarations**: 181 (`0` FQN collisions across `lean/PvPCore/*.lean`)
- **Total public theorems**: 123 (all 123 verified `Classical.choice`-free and `sorryAx`-free; 48 flagship theorems pinned in `lean/PvPCore/AxiomAudit.lean`)
- **Build status**: `cd lean && lake build` green (`68/68` jobs, `0` warnings, `0` errors)

---

## Theorem Map

### Part 1 — Zero-Clean-Qubit ($s = 0, c = 1$) Clifford+$T$ Coherent `NC^1` Phase Oracle (`Theorem B5(3)`)

Working over $\mathbb{Z}[1/\sqrt{2}, i]$ (`ComplexPair DyadicQ`) and $2 \times 2$ unitaries `CMat 2 2`:

| Theorem | Line | Formalized Statement |
|---|---|---|
| `cmatComm_scale_both` / `cmatComm_scale_both_normSq` | L128, L142 | For any unit scalars $\alpha\bar\alpha = 1, \beta\bar\beta = 1$ over `ComplexPair R`, $[\alpha A, \beta B] = [A, B]$. |
| `cH2_unitary`, `cT2_unitary`, `cX2_unitary`, `cZ2_unitary` | L214–L225 | Exact unitarity of $I_2, X_2, Z_2, H_2, T_2 = \mathrm{diag}(1, (1+i)/\sqrt{2}) \in U(2, \mathbb{Z}[1/\sqrt{2}, i])$. |
| `cliffordT_1qubit_and_commutator` | L236 | $\forall x_1, x_2 \in \mathrm{Bool},\; H_2 [X_2^{x_1},\, T_2 X_2^{x_2} T_2^\dagger] H_2 = i^{x_1 \wedge x_2} X_2^{x_1 \wedge x_2}$. |
| `DeMorganFormula.queryCount_le_four_pow_depth` | L278 | Query complexity of recursive commutator compilation is $\le 4^{\mathrm{depth}(F)}$. |
| `evalCliffordTTree_correct` / `evalCliffordTTree_unitary` | L335, L363 | Every arbitrary-depth De Morgan formula `F : DeMorganFormula n` compiles to a single-qubit Clifford+$T$ unitary `evalCliffordTTree F x = γ(F, x) • X_2^{F.eval x}` with $|\gamma(F, x)|^2 = 1$. |
| `zero_clean_qubit_nc1_phase_oracle` | L375 | $\forall F, x,\; [\mathrm{evalCliffordTTree}\; F\; x,\, Z_2] = (-1)^{F.\mathrm{eval}\; x} I_2$ ($s = 0$ clean qubits, $c = 1$ catalytic qubit). |

### Part 2 — Exact 2-Register Quantum Catalytic Ben-Or–Cleve over $\mathbb{F}_4$ (`Theorem B5(1)–(2)`)

Representing $\mathbb{F}_4 \cong \mathbb{F}_2[t]/(t^2 + t + 1)$ on `Fin 4` with `f4Add` (XOR), `f4Mul`, `f4Inv`, and additive character $\chi(z) = (-1)^{\mathrm{Tr}_{\mathbb{F}_4/\mathbb{F}_2}(z)} \in \{\pm 1\}$ so $q^{-1/2} = \frac{1}{2} \in \mathbb{Z}[1/2] \subset \mathrm{DyadicQ}$ is purely rational dyadic:

| Theorem | Line | Formalized Statement |
|---|---|---|
| `f4Add_*`, `f4Mul_*`, `f4Mul_inv`, `f4Trace_add` | L412–L434 | Complete field axioms of $\mathbb{F}_4$ and additivity of $\mathrm{Tr}_{\mathbb{F}_4/\mathbb{F}_2}$. |
| `controlled_conj_commutator_block_decomp` | L544 | Polymorphic block decomposition $[I_s \otimes A,\, W(I_s \otimes B)W^T] = (F \otimes I_c)(\bigoplus_u [A, V_u B V_u^T])(F^T \otimes I_c)$ for $W = (F \otimes I_c)(\bigoplus_u V_u)(F^T \otimes I_c)$. |
| `swapKron_conj_kron` | L648 | Polymorphic two-qudit SWAP conjugation $\mathrm{SWAP}\,(A \otimes B)\,\mathrm{SWAP} = B \otimes A$. |
| `dft4_orthogonal`, `heisenberg_weyl_f4_comm`, `wGateF4_orthogonal` | L736–L794 | Exact orthogonality of $\mathrm{DFT}_4 \in O(4, \mathrm{DyadicQ})$, Heisenberg–Weyl relation $[X_4^a, Z_4^c] = \chi(ac) I_4$, and $W_4 \in O(16, \mathrm{DyadicQ})$. |
| `quantum_ben_or_cleve_f4_mul` | L799 | $\forall a, b \in \mathbb{F}_4,\; [I_4 \otimes X_4^a,\, W_4 (I_4 \otimes X_4^b) W_4^T] = X_4^{\mathrm{f4Mul}\; a\; b} \otimes I_4$ with exact $+1$ global phase. |
| `evalArithF4_correct` / `evalArithF4_orthogonal` / `evalArithF4_restores_catalyst` | L875–L907 | Recursive evaluation of any `ArithFormulaF4 n` to $X_4^{F.\mathrm{eval}\; x} \otimes I_4$ on 2 qudits ($16$ states: $s=2$ clean + $c=2$ catalytic qubits), beating classical 3-register Ben-Or–Cleve ($64$ states). |

### Part 3 — Algebraic Core of `BQCL ⊆ DQC_1` & Lie-Algebraic Center-Collapse (`Theorems A1–A4`, `B4`)

#### Section 3A: Exact-Catalyst Reflection Decoupling & Trajectory Factorization (`Theorems A1, A2(1), A3(1)`)

| Theorem | Line | Formalized Statement |
|---|---|---|
| `exact_catalyst_reflection_decoupling` | L953 | If $U(|s_0\rangle \otimes |j\rangle) = |\phi\rangle \otimes |j\rangle$ for all $j$, then $U(|s_0\rangle\langle s_0| \otimes I_c)U^T = |\phi\rangle\langle\phi| \otimes I_c$ identically on $\mathcal{H}_s \otimes \mathcal{H}_c$. |
| `exact_catalyst_reflection_decoupling_complex` | L1054 | Complex unitary version over `ComplexPair R`: $U(|s_0\rangle\langle s_0| \otimes I_c)U^\dagger = |\phi\rangle\langle\phi| \otimes I_c$. |
| `exact_catalyst_grover_iterate_decoupling` | L974 | Every Grover/QSVT alternating reflection iterate $G^k$ acts strictly as $G_s^k \otimes I_c$ with zero catalyst error. |
| `exact_trajectory_channel_factorization` | L1074 | Trajectory factorization $K_\alpha(|s_0\rangle \otimes I_c) = |\phi_\alpha\rangle \otimes I_c$ implies $\sum_\alpha K_\alpha(|s_0\rangle\langle s_0| \otimes \rho)K_\alpha^T = (\sum_\alpha |\phi_\alpha\rangle\langle\phi_\alpha|) \otimes \rho$ for all $\rho$. |
| `exact_prefix_scalar_gram` | L1143 | Suffix trace-preservation $\sum_\beta L_\beta^T L_\beta = I_{sc}$ and composite factorization $L_\beta A_\alpha = |\phi_{\beta,\alpha}\rangle \otimes I_c$ yield the scalar Gram identity $A_{\alpha_1}^T A_{\alpha_2} = (\sum_\beta \langle \phi_{\beta,\alpha_1} | \phi_{\beta,\alpha_2}\rangle) I_c$. |

#### Section 3B: Universal CPTP Choi–Frobenius Bound, Markov SV Count, & $4^c$-Cancellation (`Theorem A4`)

| Theorem | Line | Formalized Statement |
|---|---|---|
| `psd_gram_trace_sq_le_sq_trace` | L1325 | Constructively over any `LinearOrderedCommRing R`, every PSD sum $J = \sum_\alpha |v_\alpha\rangle\langle v_\alpha|$ satisfies $\mathrm{Tr}(J^2) \le (\mathrm{Tr}\, J)^2$. |
| `frobNormSq_liouvilleMat_eq_choi_trace_sq` | L1257 | Exact identity $\|M_K\|_F^2 = \sum_{\alpha,\beta}(\mathrm{Tr}(K_\alpha^T K_\beta))^2 = \mathrm{Tr}(J(K)^2)$. |
| `cptp_liouville_frobenius_le_dim_sq` | L1338 | For any CPTP Kraus family ($\sum_\alpha K_\alpha^T K_\alpha = I_D$), $\|M_K\|_F^2 = \mathrm{Tr}(J(K)^2) \le (\mathrm{Tr}\,J(K))^2 = D^2$. |
| `block_lower_tri_cptp_frob_bound` | L1384 | $(T+1)$-clock block lower-triangular CPTP inverse satisfies $\|A^{-1}\|_F^2 \le \binom{T+2}{2} B$. |
| `markov_small_sv_count_bound` | L1411 | Constructive Markov singular-value count bound $K_{\delta_0} \le \delta_0^2 B$ and $K_{\delta_0} \delta_0^{-2} \le B$. |
| `neumann_series_telescope` / `neumann_truncation_shrinkage` | L1305, L1453 | $(I - X)\sum_{k < K} X^k = I - X^K$ and zero-overshoot $0 \le (1 - \tilde{s}^2)^K \le 1$. |
| `neumann_small_sv_4c_cancellation` | L1485 | Exact Cauchy–Schwarz cancellation of $D_c^4 = (4^c)^2$ on both sides, yielding $c$-independent error bounds scaling with $2^{3s}$ (exact `BQCL`) and $2^{5s}$ (`BQCL_{EPR,ε}`). |

#### Section 3C: Szegedy/Jordan Reflection Walk Chebyshev Identity & Binomial–Chebyshev Expansion (`Theorem A4`)

| Theorem | Line | Formalized Statement |
|---|---|---|
| `szegedy_walk_chebyshev_step` | L1591 | For reflections $R_0^2 = I, R_1^2 = I$, $W = -R_0 R_1$, $W_{\mathrm{inv}} = -R_1 R_0$: $W W_{\mathrm{inv}} = W_{\mathrm{inv}} W = I$, $W + W_{\mathrm{inv}} = -R_0 R_1 - R_1 R_0$, and $W^{j+2} = (W + W_{\mathrm{inv}})W^{j+1} - W^j$. |
| `szegedy_walk_projector_chebyshev` | L1620 | Purely algebraic, spectrum-free Jordan–Szegedy identity over any `CommRingOps R`: $\Pi_0 W^j \Pi_0 = \Pi_0 T_j(I - 2\Pi_0\Pi_1\Pi_0)\Pi_0$ for all $j \in \mathbb{N}$. |
| `szegedy_walk_block_encoding_chebyshev` | L1702 | For orthogonal block-encoding $\Pi_0 U \Pi_0 = |0\rangle\langle 0| \otimes \tilde{A}$, $\Pi_0 W^j \Pi_0 = |0\rangle\langle 0| \otimes T_j(I_D - 2\tilde{A}\tilde{A}^T)$ for all $j \in \mathbb{N}$. |
| `binomial_chebyshev_expansion` | L1981 | Exact cleared identity $2^k (1 + x)^k = \sum_{j=0}^k (2 - \delta_{j,0})\binom{2k}{k-j} T_j(x)$ over any `CommRingOps R`. |

#### Section 3D: General `matDet_mul`, Determinant-Center Commutator Identity, & $SU(2)$ Center-Collapse (`Theorem B4`)

| Theorem | Line | Formalized Statement |
|---|---|---|
| `altMultilinearRow_eq_det_mul_id` | L2299 | Uniqueness of alternating row-multilinear forms: $F(A) = \mathrm{matDet}(A) \cdot F(I_n)$ for all $n$ and `CommRingOps R`. |
| `matDet_mul` / `matDet_matScale` | L2449, L2491 | General multiplicativity $\det(AB) = \det(A)\det(B)$ and homogeneity $\det(cA) = c^n \det(A)$ over any `CommRingOps R`. |
| `det_commutator_eq_one` / `det_commutator_eq_one_of_inv` | L2523, L2533 | $\det(A B A^{-1} B^{-1}) = 1$ whenever $\det A \cdot \det A^{-1} = 1$ and $\det B \cdot \det B^{-1} = 1$. |
| `center_commutator_root_of_unity` | L2543 | If $[A, V B V^{-1}] = \lambda I_n$ for invertible $A, B, V$, then $\lambda^n = 1$ (forcing discrete roots of unity $\mu_n$). |
| `su2_rx_rz_commutator_trace` / `su2_rx_rz_exact_restoration_locus` | L2583, L2628 | $\mathrm{Tr}([R_x(\theta_1), R_z(\theta_2)]) = 2 - 4\sin^2(\tfrac{\theta_1}{2})\sin^2(\tfrac{\theta_2}{2})$, and exact restoration ($t^2 = 1$) holds iff $s_1 = 0 \lor s_2 = 0 \lor (s_1^2 = 1 \land s_2^2 = 1)$. |

---

## Axiom Audit

Verified via `cd lean && lake build` on `lean/PvPCore/AxiomAudit.lean` (Pillar 28, 48 flagship theorems) plus a complete check across all 123 public theorems in `lean/PvPCore/AdaptiveBQCLCollapse.lean`:

- **`sorryAx`**: `0`
- **`Classical.choice`**: `0` (100% constructive across all 123 theorems)
- **`Lean.ofReduceBool` / `Lean.trustCompiler`**: `0`
- **Axiom breakdown across all 123 public theorems**:
  - `[propext, Quot.sound]`: 102
  - `[propext]`: 17
  - `[Quot.sound]`: 2
  - Zero axioms (`NONE`): 2
- **Axiom breakdown across the 48 Pillar 28 audited theorems in `AxiomAudit.lean`**:
  - `f4Mul_inv`, `f4Trace_add`: `[propext]`
  - Remaining 46 flagship theorems: `[propext, Quot.sound]`
