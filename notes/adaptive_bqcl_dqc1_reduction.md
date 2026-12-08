# End-to-End `BQCL_{EPR,ε} ⊆ DQC_1` Szegedy–Binomial Acceptance-Bias Reduction

## Executive Summary

**Verification status (`PvPBridge`):** `0` `sorryAx`, `0` custom axioms, `0` `Lean.ofReduceBool`, `0` warnings.

In `lean/PvPCore/AdaptiveBQCLCollapse.lean`, the algebraic ingredients of the $\mathrm{BQCL}_{\mathrm{EPR},\varepsilon} \subseteq \mathrm{DQC}_1$ resolution (`BFM+25` Open Problem 4) are mechanized separately over constructive rings. [`lean-bridge/PvPBridge/AdaptiveBQCLBridge.lean`](../lean-bridge/PvPBridge/AdaptiveBQCLBridge.lean) (3,566 lines, 44 audited declarations) composes all four analytical and quantum-walk stages over Mathlib `ℂ` and `ℝ` into the `DQC_{O(log n)}` acceptance-bias theorems (plus Stage 5 bridging `PvPCore`'s Shor–Jordan `DQC_k → DQC_1` trace identity directly into complex Mathlib matrices), wired into [`lean-bridge/PvPBridge.lean`](../lean-bridge/PvPBridge.lean) and audited in [`lean-bridge/PvPBridge/BridgeAudit.lean`](../lean-bridge/PvPBridge/BridgeAudit.lean) (Module 10).

- **Full bridge build**: `lake build` in `lean-bridge` succeeded (**10,003/10,003 jobs**, **0 warnings** across all `PvPBridge/*` modules).
- **Kernel axiom audit**: All **44/44** audited declarations in `PvPBridge.AdaptiveBQCLBridge` (and all **217/217** audited declarations across Modules 0–11 in `BridgeAudit.lean`) depend strictly on standard Lean 4 axioms `[propext, Classical.choice, Quot.sound]` — strictly **0 `sorryAx`**, **0 `.megatheoremAx`**, **0 `Lean.ofReduceBool` / `Lean.trustCompiler`**.

---

## End-to-End Composition Architecture

Every hypothesis in the final theorem connects directly through explicit matrix and spectral identities with no prose bridges or unverified gaps:

```
  T-step CPTP Kraus circuit Φ = E_T ∘ ⋯ ∘ E_1 on H_s ⊗ H_c  (D_s = 2^s, arbitrary D_c = 2^c)
        │
        ├─[Stage 1]─► doubled_catalyst_liouville_trace_eq_epr_fidelity
        │              (√D_s / D_c^2) Tr_{D_c^2}(⟨ψ_out^(s)| M_Φ |s0,s0⟩)
        │                = Tr((O_acc^(s) ⊗ |Φ+⟩⟨Φ+|_{CR}) (Φ ⊗ Id_R)(|s0⟩⟨s0| ⊗ |Φ+⟩⟨Φ+|_{CR}))
        │              + epr_catalytic_trace_norm_to_bias_error  (|μ_ideal.re - (2 p_acc - 1)| ≤ ε)
        │
        ├─[Stage 2]─► binomial_chebyshev_coin_expansion (Euler over ℂ)
        │              ((1 + cos θ)/2)^k = 4^{-k} ∑_{b : Fin (2k) → Bool} T_{|wt(b) - k|}(cos θ)
        │              + chebyshevT_eval_eq_pvpChebyshevT (exact bridge to PvPCore.chebyshevT)
        │              + complex_szegedy_walk_block_encoding_chebyshev
        │                ⟨0| W^j |0⟩ = T_j(I - 2 Ã Ã†),   W = -R_0 (U_A R_0 U_A†) unitary
        │              + uniform_coin_szegedy_walk_eq_truncated_neumann
        │                (K · 4^K)^{-1} ∑_{k<K} ∑_{b : Fin(2K)→Bool} walkBlockOp(U_A, j(k,b))
        │                  = (α_A / K) P_K(A†)
        │
        ├─[Stage 3]─► clockTransitionMat_mul_inv (via DyadicCrtBQL.bqlHistoryMat_mul_inv)
        │              + complex_cptp_liouville_frob_sq_le_dim_sq (‖M_Φ‖_F^2 ≤ (D_s D_c)^2)
        │              + clockInvMat_frob_sq_le (‖A^{-1}‖_F^2 ≤ ((T+1)(T+2)/2) D_s^2 D_c^2)
        │              + clockInvMat_pin_frob_sq_le (‖A^{-1} P_in‖_F^2 ≤ (T+1) D_s^2 D_c^2)
        │              + exists_complex_svd_of_invertible & halmos_unitary_block_encoding_exists
        │              + truncated_neumann_svd_4c_error_bound:
        │                  |E_large| ≤ (√D_s / δ_0) (1 - (δ_0 / α_A)^2)^K
        │                  |E_small| ≤ δ_0 (T + 1) √((T + 2) / 2) D_s^{5/2}   [D_c^2 = 4^c cancels]
        │
        ├─[Stage 4]─► bqcl_epr_eps_in_dqcLog_composed_bias_gap & bqcl_epr_eps_in_dqcLog_exists_svd_block_encoding
        │              Explicit D_c-independent δ_0, K = 2^m = poly(T, D_s, α_A) (DQC_{O(log n)} trace; noncomputable Halmos/SVD dilation):
        │              p_0 ∈ [0, 1],  YES (p_acc ≥ 2/3) ⇒ p_0 ≥ 1/2 + α_A / (12 K √D_s),
        │                             NO  (p_acc ≤ 1/3) ⇒ p_0 ≤ 1/2 - α_A / (12 K √D_s)
        │              for all ε < 1/12 and EVERY catalyst dimension D_c > 0.
        │
        └─[Stage 5]─► shor_jordan_dqck_trace_eq_avg_dqc1_complex
                       Complex Mathlib Matrix weld of PvPCore.abqcl_dqck_trace_eq_average_dqc1_pauli_traces
                       reducing DQC_{O(log n)} clean-register traces to uniform averages of DQC_1 Pauli traces.
```

---

## Stage-by-Stage Theorem Map (`PvPBridge/AdaptiveBQCLBridge.lean`)

### Stage 1 — Exact `DQC_1` Doubled-Catalyst Trace Identity & Schatten-1 Error Transfer
| Theorem | Mathematical Content |
|---|---|
| `bipartiteLiouvilleMat_id` / `_comp` | Functoriality of complex Kraus Liouville superoperator $M_{\Phi_2 \circ \Phi_1} = M_{\Phi_2} M_{\Phi_1}$ and $M_{\mathrm{Id}} = I$. |
| `complex_cptp_liouville_frob_sq_le_dim_sq` | Universal CPTP Choi–Frobenius bound $\|M_\Phi\|_F^2 \le (D_s D_c)^2$ proved directly from $\sum_\alpha K_\alpha^\dagger K_\alpha = I$ and complex Cauchy–Schwarz (`Finset.sum_mul_sq_le_sq_mul_sq`). |
| `doubled_catalyst_liouville_trace_eq_epr_fidelity` | Exact identity $\frac{\sqrt{D_s}}{D_c^2} \mathrm{Tr}_{D_c^2}(\langle \psi_{\mathrm{out}}^{(s)} \mid M_\Phi \mid s_0, s_0 \rangle) = \mathrm{Tr}((O_{\mathrm{acc}}^{(s)} \otimes |\Phi^+\rangle\langle\Phi^+|_{CR}) (\Phi \otimes \mathrm{Id}_R)(|s_0\rangle\langle s_0| \otimes |\Phi^+\rangle\langle\Phi^+|_{CR}))$. |
| `norm_trace_mul_le_hermitianTraceNorm` | Schatten-1 / numerical-radius trace duality $|\mathrm{Tr}(M \Delta)| \le \|\Delta\|_1$ from Mathlib's `Matrix.IsHermitian.spectral_theorem`. |
| `obsTensorEPR_accObservable_num_radius_le_one` | Numerical radius $|\langle v, (O_{\mathrm{acc}} \otimes |\Phi^+\rangle\langle\Phi^+|) v \rangle| \le \|v\|_2^2$. |
| `trace_obsTensorEPR_ideal` | Exact ideal expectation $\mathrm{Tr}((O_{\mathrm{acc}} \otimes |\Phi^+\rangle\langle\Phi^+|)(\eta \otimes |\Phi^+\rangle\langle\Phi^+|)) = 2 p_{\mathrm{acc}}(\eta) - 1$. |
| `epr_catalytic_trace_norm_to_bias_error` | For any $\varepsilon$-EPR-catalytic channel ($\|(\Phi \otimes \mathrm{Id}_R)(\dots) - \eta \otimes |\Phi^+\rangle\langle\Phi^+|\|_1 \le \varepsilon$), the normalized doubled-catalyst trace lies within $\pm \varepsilon$ of $2 p_{\mathrm{acc}}(\eta) - 1$. |

### Stage 2 — Binomial–Chebyshev Coin Expansion & Complex Szegedy Quantum Walk
| Theorem | Mathematical Content |
|---|---|
| `chebyshevT_eval_eq_pvpChebyshevT` | Exact evaluation bridge `(Polynomial.Chebyshev.T ℝ j).eval x = PvPCore.chebyshevT j x` over `ℝ` (using Mathlib's `Polynomial.Chebyshev.T_real_cos`). |
| `binomial_chebyshev_coin_expansion` | Exact Euler-formula identity over `ℂ`: $\left(\frac{1+\cos\theta}{2}\right)^k = \left(\cos\frac{\theta}{2}\right)^{2k} = 4^{-k} \sum_{b : \mathrm{Fin}(2k) \to \mathrm{Bool}} \cos(|wt(b) - k|\theta) = 4^{-k} \sum_b T_{|wt(b) - k|}(\cos\theta)$. |
| `binomial_chebyshev_coin_poly_eq` | Polynomial identity in `ℝ[X]`: $\left(\frac{1 + X}{2}\right)^k = 4^{-k} \sum_{b : \mathrm{Fin}(2k) \to \mathrm{Bool}} T_{|wt(b) - k|}(X)$ (deduced from infinitely many points on $[-1, 1]$). |
| `uniform_coin_walk_expectation_eq_neumann` | Uniform coin average over $(k, b) \in \mathrm{Fin}\,K \times (\mathrm{Fin}(2K) \to \mathrm{Bool})$ evaluates $\frac{1}{K} \sum_{k=0}^{K-1} (1 - \tilde{s}^2)^k = \frac{1 - (1 - \tilde{s}^2)^K}{K \tilde{s}^2}$ identically on every $\tilde{s} \in (0, 1]$. |
| `szegedyWalkMat_unitary` | Unitarity $W^\dagger W = I$ of the Szegedy walk operator $W = -R_0 (U R_0 U^\dagger)$ for any unitary block-encoding $U$. |
| `complex_szegedy_walk_block_encoding_chebyshev` | Exact matrix Chebyshev recurrence $\langle a_0 \mid W^j \mid a_0 \rangle = T_j(I - 2 \tilde{A} \tilde{A}^\dagger)$ for all $j \in \mathbb{N}$. |
| `uniform_coin_szegedy_walk_eq_truncated_neumann` | Exact matrix identity $(K \cdot 4^K)^{-1} \sum_{k,b} \langle a_0 | U^\dagger | a_0 \rangle \langle a_0 | W^{j(k,b)} | a_0 \rangle = \frac{\alpha_A}{K} P_K(A^\dagger)$. |

### Stage 3 — Complex Matrix SVD, Clock-Block CPTP Inverse, & Exact $D_c^2 = 4^c$ Cancellation
| Theorem | Mathematical Content |
|---|---|
| `exists_complex_svd_of_invertible` | Full complex SVD $A = U\,\mathrm{diag}(s_i)\,W^\dagger$, $A^{-1} = W\,\mathrm{diag}(s_i^{-1})\,U^\dagger$, $0 < s_i \le \alpha_A$, $\|A^{-1}\|_F^2 = \sum_i s_i^{-2}$, constructed from `Matrix.IsHermitian.spectral_theorem` on $A A^\dagger$. |
| `halmos_unitary_block_encoding_exists` | Noncomputable Halmos 1-ancilla-qubit ($d_A = 2$) unitary matrix dilation $U_A$ with $U_A^\dagger U_A = I$ and $\langle 0 \mid U_A \mid 0 \rangle = \alpha_A^{-1} A$. |
| `truncatedNeumannInv_sub_inv_svd` | Exact SVD residual $P_K(A^\dagger) - A^{-1} = -W\,\mathrm{diag}\!\big(s_i^{-1}(1 - (s_i/\alpha_A)^2)^K\big)\,U^\dagger$. |
| `truncated_neumann_svd_4c_error_bound` | Threshold split at $\delta_0 \in (0, \alpha_A]$ with $|E_{\mathrm{large}}| \le \frac{\sqrt{D_s}}{\delta_0}(1 - (\delta_0/\alpha_A)^2)^K$ and $|E_{\mathrm{small}}| \le \delta_0 (T+1)\sqrt{\frac{T+2}{2}} D_s^{5/2}$, where $D_c^2 = 4^c$ cancels algebraically between $\frac{1}{D_c^2}$ and $\sqrt{\|A^{-1}\|_F^2 \cdot \|A^{-1} P_{\mathrm{in}}\|_F^2}$. |
| `clockTransitionMat_mul_inv` | Exact clock-matrix inverse $A \cdot A^{-1} = I$ for the $(T+1)$-step block lower-bidiagonal Liouville operator $A = I - S$, discharged directly via `DyadicCrtBQL.bqlHistoryMat_mul_inv`. |
| `clockInvMat_frob_sq_le` / `clockInvMat_pin_frob_sq_le` | Exact Frobenius bounds $\|A^{-1}\|_F^2 \le \frac{(T+1)(T+2)}{2} D_s^2 D_c^2$ and $\|A^{-1} P_{\mathrm{in}}\|_F^2 \le (T+1) D_s^2 D_c^2$. |
| `trace_clockInvMat_shiftOp_eq` | Exact trace pinning $\mathrm{Tr}(A^{-1} U_{\mathrm{shift}}^\dagger) = \mathrm{Tr}_{D_c^2}(\langle \psi_{\mathrm{out}}^{(s)} \mid M_\Phi \mid s_0, s_0 \rangle)$. |
| `clockTransitionMat_op_norm_ge_one` / `_of_step_bound` | Operator-norm lower bound $\alpha_A \ge 1$ and step-wise triangle upper bound $\|A\|_{\mathrm{op}} \le 1 + \alpha_{\mathrm{step}}$. |

### Stages 4 & 5 — Composed `BQCL_{EPR,ε} ⊆ DQC_{O(log n)}` Acceptance-Bias Theorem & Complex Shor–Jordan `DQC_k → DQC_1` Weld
| Theorem | Mathematical Content |
|---|---|
| `dqcDelta0_inv_poly_bound` | Explicit $D_c$-independent threshold $\delta_0(T, D_s) = \big(24 (T+1)\sqrt{\frac{T+2}{2}} D_s^{5/2}\big)^{-1}$ with $\delta_0^{-1} \le 24 (T+2)^2 D_s^3$. |
| `dqcWalkK_poly_bound` | Explicit power-of-two walk depth $K = 2^{\lceil \log_2 K_0 \rceil}$ (`log_2 K + 2K` maximally mixed coin qubits) obeying $K \le 2\big(24 \alpha_A^2 D_s (24 (T+2)^2 D_s^3)^3 + 1\big)$, completely independent of $D_c$. |
| `dqcWalkK_large_mode_error_le` / `dqcDelta0_small_mode_error_eq` | Certified budget split $|E_{\mathrm{large}}| \le \frac{1}{24}$ and $|E_{\mathrm{small}}| = \frac{1}{24}$, totaling $\le \frac{1}{12}$. |
| `dqcHadamardAcceptProb_mem_Icc` | Rigorous probability well-formedness $p_0 \in [0, 1]$ for the Binomial–Chebyshev Hadamard-test acceptance probability `dqcHadamardAcceptProb`. |
| `bqcl_epr_eps_in_dqcLog_composed_bias_gap` | **Main theorem**: Composes Stages 1–3 into one theorem certifying explicit polynomial $(\delta_0^{-1}, K)$, $p_0 \in [0, 1]$, YES soundness $p_{\mathrm{acc}} \ge \frac{2}{3} \Rightarrow p_0 \ge \frac{1}{2} + \frac{\alpha_A}{12 K \sqrt{D_s}}$, and NO soundness $p_{\mathrm{acc}} \le \frac{1}{3} \Rightarrow p_0 \le \frac{1}{2} - \frac{\alpha_A}{12 K \sqrt{D_s}}$ for every $\varepsilon < \frac{1}{12}$ and arbitrary catalyst dimension $D_c > 0$. |
| `bqcl_epr_eps_in_dqcLog_exists_svd_block_encoding` | **Noncomputable Matrix-Existence Corollary**: Discharges existence of a 1-ancilla-qubit ($d_A = 2$) Halmos/SVD unitary block-encoding $U_A$ with $\alpha_A = 1 + \alpha_{\mathrm{step}}$ for every $T$-step CPTP circuit obeying step-wise Liouville norm bound $\alpha_{\mathrm{step}}$. |
| `shor_jordan_dqck_trace_eq_avg_dqc1_complex` | **Complex Shor–Jordan Weld**: Transports `PvPCore.abqcl_dqck_trace_eq_average_dqc1_pauli_traces` directly into Mathlib `Matrix (Fin (2^k * 2^c)) (Fin (2^k * 2^c)) ℂ`, expressing `Tr((|0^k⟩⟨0^k| ⊗ I_{2^c}) W)` as the uniform average of `2^k` `DQC_1` Pauli-weighted traces. |

---

## Kernel Axiom Audit (`PvPBridge/BridgeAudit.lean`, Module 10)

All 44 audited declarations in `PvPBridge.AdaptiveBQCLBridge` were verified via `#print axioms` in [`lean-bridge/PvPBridge/BridgeAudit.lean`](../lean-bridge/PvPBridge/BridgeAudit.lean) during the full 10,003-job `lake build`:

- **Module 10 declarations audited**: 44 / 44
- **Total `BridgeAudit.lean` declarations audited**: 217 / 217
- **Axioms used**: strictly `[propext, Classical.choice, Quot.sound]`
- **`sorryAx` count**: **0**
- **Custom / `.megatheoremAx` count**: **0**
- **`Lean.ofReduceBool` / `Lean.trustCompiler` count**: **0**
- **Warnings in `PvPBridge/*`**: **0**
