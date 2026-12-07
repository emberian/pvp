# Thermodynamic Catalytic Inversion: `BQSkinCL` Dephasing-as-Liberation & 3+1D Holographic Separation of Volumetric `CL` over Surface-Cooled `BQCL`

This note summarizes the constructive, `Classical.choice`-free, zero-`sorryAx`, zero-`Lean.ofReduceBool` Lean 4 mechanization in `lean/PvPCore/ThermodynamicCatalyticInversion.lean` and its zero-dependency native Rust empirical verification suite in `rust/src/catalytic_ip2_stream.rs` and `rust/tests/test_catalytic_ip2_stream.rs`.

---

## 1. Executive Summary

Physical computers embedded in $3+1\mathrm{D}$ spacetime face an asymmetric thermodynamic geometry:

1. **Coherent quantum memory is surface-limited (area law).** Sustaining active fault-tolerant quantum states under local noise rate $\eta > 0$ generates volumetric entropy that must be expelled across the $2\mathrm{D}$ enclosing boundary of radius $R$, imposing a steady-state Landauer cooling ceiling $\eta \, S_{\mathrm{q}}(R) \le C_{\mathrm{surf}} \, R^2$ (Prada–Mali `arXiv:2509.19161`; `PvPCore/BaryonicPhysicsBounds.lean`).
2. **Passive classical catalytic memory is volume-scaling (volume law).** In $d = 3$ spatial dimensions, a $3\mathrm{D}$ Ising magnetic bulk below $T_c$ preserves classical bit configurations passively with exponentially long autocorrelation time and zero continuous bulk active cooling (Bilokur–Gopalakrishnan–Majidy `arXiv:2411.12805`), furnishing $N(R) = c_{\mathrm{vol}} \, R^3$ classical catalytic bits.
3. **Thermal bulk dephasing is computational liberation, not merely a handicap.** In exact coherent quantum catalytic logspace (`QCL`), restoring arbitrary pure (or single-EPR) catalysts forces every halting Kraus operator to be scalar (`PvPCore.qcl_step_halt_prob_catalyst_independent`), locking halting-time distributions across all catalysts and capping worst-case runtime at $d_{\mathrm{clean}}$. By contrast, thermally pinching the bulk into its classical diagonal MASA (`tci_bulkPinch`) eliminates bulk off-diagonal coherences, liberating **$\tau$-dependent variable-time reversible trajectories** with exact zero-error bulk marginal restoration—while retaining a logarithmic coherent **quantum skin** (`BQSkinCL`) for exponential query speedups.

Together, these two mechanisms produce:
- **Simultaneous relativized dominance (`BQSkinCL` strictly beats BOTH `CL` and exact coherent `QCL`)** on a single product-oracle decision task (`tci_bqskincl_strictly_dominates_both_cl_and_qcl`).
- **3+1D Holographic Thermodynamic Catalytic Inversion (`tci_3d_holographic_catalytic_inversion`)**: above an explicit radius threshold $R > (6 C_{\mathrm{surf}} + 3 \eta)/(\eta c_{\mathrm{vol}})$, volumetric classical catalytic logspace $\mathrm{CL}_{3+1\mathrm{D}}(R)$ solves 4-pass streaming $\mathrm{IP}_2$ on $N(R) = c_{\mathrm{vol}} R^3$ bits with **1 clean bit**, zero error, and exact catalyst restoration, whereas **every** surface-cooled quantum machine $\mathrm{BQCL}_{3+1\mathrm{D}}(R)$ (whether unitary with **unbounded prior EPR entanglement**, or an **arbitrary irreversible/noisy CPTP** streaming machine) provably fails.

---

## 2. Mechanized Theorem Map (`lean/PvPCore/ThermodynamicCatalyticInversion.lean`)

All top-level declarations live in `namespace PvPCore` with prefix `tci_`. Every theorem depends strictly on `[propext, Quot.sound]` (zero `Classical.choice`, zero `sorryAx`, zero `Lean.ofReduceBool`), proved polymorphically over any `[CommRingOps R]` / `[LinearOrderedCommRing R]` (instantiating `Int`, `DyadicQ`, `ZPhi`, $\mathbb{Q}$, and $\mathbb{R}$) without SVD, spectral decompositions, or external libraries.

### Part 1 — `BQSkinCL`: Dephasing-as-Liberation & Simultaneous Dominance over `CL` and `QCL`

| Theorem | Mathematical Statement |
|---|---|
| `tci_bulkPinch_idempotent`, `tci_bulkPinch_trace_eq`, `tci_bulkPinch_eq_kraus`, `tci_bulkPinch_isPSD`, `tci_bulkPinch_preserves_diagonal_states` | Thermal $Z$-pinching $\mathcal{D}_{\mathrm{bulk}}(\rho) = \sum_\tau (I_{\mathrm{skin}} \otimes |\tau\rangle\langle\tau|)\,\rho\,(I_{\mathrm{skin}} \otimes |\tau\rangle\langle\tau|)$ is an idempotent, trace-preserving, Kraus-CPTP MASA projector that fixes every bulk-diagonal state $\sum_\tau p_\tau \, \rho_S(\tau) \otimes |\tau\rangle\langle\tau|$. |
| `tci_stepwise_bqskincl_uniform_horizon_restores`, `tci_coherent_vs_dephased_variable_time_dichotomy` | On any `tci_bulkPinch`-diagonal state $\sum_\tau p_\tau \, \rho_S \otimes |\tau\rangle\langle\tau|$, executing the operational stepwise `TciStepwiseBQSkinCLMachine` across branch-dependent halting times $T(\tau)$ (even when $T(\tau_1) \neq T(\tau_2)$, e.g. $T(0) = 2 \neq 3 = T(1)$) restores the exact bulk marginal $\sum_\tau p_\tau |\tau\rangle\langle\tau|$ at a single uniform horizon, whereas coherent `QCL` enforces catalyst-independent step halting probabilities. |
| `tci_coherent_vs_dephased_variable_time_dichotomy` | Concrete $d_{\mathrm{skin}} = 2, d_{\mathrm{bulk}} = 2$ variable-time witness with $T(0) = 1 \neq 2 = T(1)$ achieving exact dephased restoration, juxtaposed directly with `PvPCore.qcl_step_halt_prob_catalyst_independent` forcing $p_{\mathrm{halt}}(t, |j_1\rangle) = p_{\mathrm{halt}}(t, |j_2\rangle)$ in exact coherent `QCL`. |
| `tci_classical_catalytic_query_collapse`, `tci_classical_catalytic_query_collapse_uniform` | Constructive collapse: any deterministic classical catalytic query machine with arbitrary bulk size $D_{\mathrm{bulk}} > 0$ and total query budget $\sum_\tau T(\tau) \le T \cdot D_{\mathrm{bulk}}$ compiles via constructive pigeonhole (`htArgminFin`) into a **zero-catalyst** $T$-query deterministic decision tree. |
| `tci_skin_dj_1query_exact`, `tci_skin_bv_1query_exact`, `tci_exists_balanced_agreeing_on_list`, `tci_skin_hadamard_parity_separation` | On $m \ge 1$ skin qubits ($D_S = 2^m$), the 1-query unitary $H^{\otimes m} D_f H^{\otimes m}$ over $\mathbb{Z}[1/\sqrt{2}, i]$ decides Deutsch–Jozsa with zero error (and recovers any hidden linear character in 1 query), while constructive adversary balancing proves every deterministic $T$-query tree—and hence every `CL` machine of arbitrary bulk size $D_{\mathrm{bulk}}$—fails whenever $T \le 2^{m-1}$. |
| `tci_bqskincl_strictly_dominates_both_cl_and_qcl` | **Simultaneous dominance**: for all $n \ge 1, m \ge 2$ on the product oracle $O_{\mathrm{match}} \times f_{\mathrm{skin}}$ (`OracleSlice (2^(4n) - 2^n) (2^n)` $\times$ `DJPromise m`), `BQSkinCL` computes $O_{\mathrm{match}}.\mathrm{a\_bit} \oplus \mathrm{djBit}(f_{\mathrm{skin}})$ with 1 quantum skin query on $m$ skin qubits + variable-time dephased bulk sweep and exact bulk restoration, whereas BOTH classical `CL` ($T \le 2^{m-1}$, arbitrary $D_{\mathrm{bulk}}$) AND exact coherent `QCL` ($2 D_s q_{\mathrm{step}} \le 2^n$, arbitrary $D_c$, via `PvPCore.cl_separates_from_qcl_on_oracleSlice`) provably fail. |

### Part 2 — Exact 4-Pass Streaming `IP_2(x, y)` Catalytic Upper Bound

| Theorem | Mathematical Statement |
|---|---|
| `tci_four_pass_catalytic_ip2_exact` | Using **1 clean bit** `acc = false` and $N$ unknown classical catalytic bits $\tau_0 \in \{0,1\}^N$, the 4 reversible CNOT/Toffoli streaming passes $(x \mapsto \tau \oplus x,\; y \mapsto \mathrm{acc} \oplus \langle\tau, y\rangle,\; x \mapsto \tau \oplus x,\; y \mapsto \mathrm{acc} \oplus \langle\tau, y\rangle)$ are each involutive bijections, restore $\tau_{\mathrm{final}} = \tau_0$ identically after Pass 3 and Pass 4, and output $\mathrm{acc}_{\mathrm{final}} = \mathrm{ip}_2(x, y) = \bigoplus_{i < N} (x_i \wedge y_i)$ with zero error for all $N, x, y, \tau_0$. |

### Part 3 — First-Principles Nayak–Salzman + CvDNT98 Entanglement-Assisted Bound & Arbitrary Irreversible 4-Pass CPTP Bound

| Theorem | Mathematical Statement |
|---|---|
| `tci_psd_le_dim_mul_id_kron_partialTrace`, `tci_gram_le_dim_mul_id_kron_partialTrace` | Pure quadratic-form polarization proof (zero SVD, zero division): for every Hermitian PSD (in particular Gram-PSD) operator $\rho$ on $\mathrm{Fin}\, d_M \times \mathrm{Fin}\, d_B$, $\rho \preceq d_M \cdot (I_{d_M} \otimes \operatorname{Tr}_M(\rho))$. |
| `tci_partialTraceSys_applyKrausLeft_of_TP`, `tci_protocol_exists_dom_op`, `tci_multiround_quantum_comm_sum_prob_le` | **Nayak–Salzman Multi-Round Entanglement-Assisted Bound**: for any interactive protocol `TciQuantumCommProtocol` starting from any $x$-independent PSD shared state $\rho_0$ (arbitrary unbounded entanglement dimension $d_B$) and any Gram-PSD POVM $\{E_x\}$ summing to $I$, $\sum_x \operatorname{Re}\operatorname{Tr}(E_x \rho_{\mathrm{Bob}}^{\mathrm{final}}(x)) \le D_{A \to B}^2 \cdot \operatorname{Re}\operatorname{Tr}(\rho_0)$. Alice$\to$Bob rounds scale the dominating operator trace by $d_M^2$; Bob$\to$Alice rounds preserve trace with factor $1$. |
| `tci_cvdnt_ip2_phase_kickback`, `tci_cvdnt_four_pass_ip2_lower_bound`, `tci_four_pass_quantum_ip2_space_lower_bound` | **CvDNT98 4-Pass Quantum `IP_2` Lower Bound**: explicit 5-round (+ trivial local Bob) phase-kickback reduction with $D_{A \to B} = D_q^3$ and unnormalized Hadamard POVM $\sum_x E_x = 2^N I$ proves $(1 - 2\varepsilon)^2 \cdot 2^N \le D_q^6 = 2^{6 S_q}$ even with arbitrary unbounded external EPR entanglement ($N \le 6 S_q + 2$ for $\varepsilon \le 1/4$; $N \le 6 S_q$ for $\varepsilon = 0$). |
| `tci_fourPassCPTP_sign_factor`, `tci_fraction_free_gram_schmidt`, `tci_ortho_bilinear_rank_ip2_bound`, `tci_irreversible_4pass_cptp_lower_bound`, `tci_irreversible_4pass_cptp_exact_lower_bound` | **Arbitrary Irreversible 4-Pass CPTP Bound**: without any reversibility, clean-uncomputation, or orthogonality assumption, any 4-pass CPTP streaming machine of Liouville dimension $L$ yields a sign matrix $M = 2 P - 1 = A B^\top$ of inner dimension $L^3 + 1$. Constructive one-column-at-a-time fraction-free Gram–Schmidt + Walsh Cauchy–Schwarz proves $(1 - 2\varepsilon)^2 \cdot 2^N \le L^3 + 1$ (and exact Bareiss kernel elimination gives $2^N \le L^3 + 1$ directly at $\varepsilon = 0$). For $S_q$ qubits ($L = 4^{S_q}$), $(1 - 2\varepsilon)^2 \cdot 2^N \le 2^{6 S_q} + 1$. |

### Part 4 — 3+1D Holographic Thermodynamic Catalytic Inversion

| Theorem | Mathematical Statement |
|---|---|
| `tci_surface_vs_volume_threshold`, `tci_3d_holographic_catalytic_inversion` | Whenever $R \ge 1$, $\eta > 0$, $\eta S_q \le C_{\mathrm{surf}} R^2$, and $6 C_{\mathrm{surf}} + 3 \eta < \eta c_{\mathrm{vol}} R$, we have $6 S_q + 3 < N(R) = c_{\mathrm{vol}} R^3$ and $4 (2^{6 S_q} + 1) < 2^{N(R)}$. Consequently: (1) $\mathrm{CL}_{3+1\mathrm{D}}(R)$ solves 4-pass `IP_2` on $N(R)$ bits with 1 clean bit, zero error, and exact catalyst restoration; (2) no entanglement-assisted 4-pass unitary quantum protocol with $S_q$ active qubits succeeds at error $\varepsilon \le 1/4$; (3) no arbitrary irreversible 4-pass CPTP streaming machine with $S_q$ active qubits ($L = 4^{S_q}$) succeeds at error $\varepsilon \le 1/4$; and (4) the active qubits obey the relativistic $2\mathrm{D}$ Landauer lightcone cooling tax (`BaryonicPhysicsBounds.landauer_surface_cooling_quadratic_tax`). |

---

## 3. Native Rust Empirical Verification (`rust/src/catalytic_ip2_stream.rs`)

The zero-dependency Rust test suite (`rust/tests/test_catalytic_ip2_stream.rs`) verifies all three regimes numerically and exhaustively:

1. **Bit-Sliced 4-Pass Toffoli Catalytic `IP_2` Engine**: Verified across $10{,}000$ randomized $(x, y, \tau_0)$ triples spanning $N \in \{1, 7, 16, 63, 64, 65, 128, 257, 512, 1024, 2048, 4096\}$ (including $2{,}500$ full-width $N = 4{,}096$ instances) with `100%` exact `IP_2` output, exact catalyst restoration after both Pass 3 and Pass 4, involution checks, and gate-by-gate CNOT/Toffoli cross-checks.
2. **Exact Pauli-Liouville 4-Pass CPTP & Entangled CvDNT98 Simulators ($N = 2..6$)**:
   - Verifies exact sign-matrix rank $\operatorname{rank}(M) \le L^3 + 1 = D_q^6 + 1$ and the fidelity wall $(1 - 2\varepsilon)^2 \cdot 2^N \le D_q^6 + 1$ across unitary, depolarizing, and irreversible amplitude-damping 4-pass CPTP protocols for $N = 2..6$ and $S_q \in \{0, 1, 2\}$.
   - Verifies the exact CvDNT98 phase-kickback inner-product identity (residual $< 10^{-10}$) and Nayak–Salzman recovery sum $\sum_x \Pr[x \mid x] \le D_q^6$ across random EPR-assisted protocols ($d_{\mathrm{EPR}} \in \{2, 3\}$) plus an explicit exact zero-error superdense-assisted $N = 2, S_q = 1$ protocol ($\varepsilon = 0$, $\sum_x \Pr[x \mid x] = 4 \le 64$).
3. **Concrete `BQSkinCL` Hybrid Simulator ($s_q = 3$ Skin Qubits + $c_{\mathrm{cl}} = 12$ Dephased Bulk Bits)**:
   - On `OracleSlice(4088, 8)` ($2^{12} = 4{,}096$ bulk states), verifies `100%` exact answers and `100%` exact variable-time catalyst restoration across all $4{,}096$ bulk basis states ($T_{\min} = 1 < T_{\max}$), `0.0` bulk-pinched marginal trace distance, and exact `0.5` coherent off-diagonal loss on variable-time superpositions.
   - On the $s_q = 3$ quantum skin ($D_{\mathrm{skin}} = 8$), verifies exact 2-Forrelation acceptance probability $|\Phi|^2 = 0.5$ vs. $0.0$ across all 8 shifts while exhaustive search over 1-query classical skin rules confirms classical blindness.

---

## 4. Scholarly References

- **R. Cleve, W. van Dam, M. Nielsen, and A. Tapp**, *Quantum Entanglement and the Communication Complexity of the Inner Product Function*, Phys. Rev. Lett. **82**, 648 (1999) / `quant-ph/9708019` (1998) — phase-kickback reduction of $\mathrm{IP}_2$ to entanglement-assisted communication.
- **A. Nayak and J. Salzman**, *Limits on the Ability of Quantum States to Convey Classical Messages*, J. ACM **53**(1), 184–206 (2006) — interactive multi-round entanglement-assisted quantum communication lower bound $\sum_x \Pr[x \mid x] \le D_{A \to B}^2$.
- **M. Bilokur, S. Gopalakrishnan, and S. Majidy**, *Thermodynamic limitations on fault-tolerant quantum computing*, `arXiv:2411.12805` (2024) — Landauer heating phase transition in active quantum error correction.
- **B. Prada and A. Mali**, *Realizable Circuit Complexity: Embedding Computation in Space–Time*, `arXiv:2509.19161` (2025) — causal boundary heat/information flux ceiling $O(t^{d-1})$.
- **S. Balasubramanian, M. Davydova, and T.-C. Lin**, *A passive self-correcting quantum memory in three dimensions*, `arXiv:2605.10943` (May 2026) — translation-invariance-breaking 3D passive stabilizer memory (audited at finite de Sitter scale in `PvPCore/HomologicalCatalyticWindow.lean`).
- **H. Buhrman, M. Folkertsma, I. Mertz, F. Speelman, S. Strelchuk, S. Subramanian, and Q. Tupker (`BFM+25`)**, *Quantum Catalytic Space*, TQC 2025 (`LIPIcs.TQC.2025.11`, `arXiv:2506.16324`) — exact `QCL` equal-halting-time rigidity and $T \le D_s$ runtime bound (`PvPCore/QuantumCatalyticOracleClosing.lean`).
