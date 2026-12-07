# pvp — Exact Algebraic, Non-Archimedean, Syntactic, & Physical Foundations at the `P` vs. `PromiseBQP` Boundary

**`pvp`** is a high-assurance mathematical laboratory, standalone complexity-theory manuscript, zero-dependency **Rust 2024** bit-sliced algebraic engine (`rust/`), and dual-layer **Lean 4.36.0** formalization suite (`lean/PvPCore/` + `lean-bridge/PvPBridge/`) investigating the structural, non-Archimedean, proof-theoretic, and 3+1D physical fault lines separating classical and catalytic computation (`P`, `L`, `CL`, `CLP`, `CAPP`) from quantum interference (`PromiseBQP`, `PromiseBQL`, `BQCSPACE`, `DQC1`, `TFNP ∩ FBQP`).

Every discrete identity, counterexample, and structural reduction in this repository is grounded over **exact finite rings** ($\mathbb{Z}[1/\sqrt{2}]$, $\mathbb{Z}[\phi]$, $\mathbb{Z}[\zeta_{10}]$, $\mathbb{Z}[i]$, $\mathbb{F}_{2^m}$, and the $2$-adic discrete valuation ring $\mathbb{Z}[\sqrt{2}]_{(\sqrt{2})}$) across four tightly coupled layers:

1. **Standalone Complexity Manuscript ([`paper/quantum_catalytic_space_monogamy.pdf`](paper/quantum_catalytic_space_monogamy.pdf)):** Proves a **Two-Rung Uniform Oracle Separation** refuting Uniform Relativized Approximate Space Collapse (`URASC`, Folkertsma–Mertz–Strelchuk–Subramanian `arXiv:2609.40144`), an unconditional **`PromiseBQL ⊆ PromiseCLP`** inclusion via exact integer bi-diagonal Cramer minors, phase-exact **2-wire commutator trees** for De Morgan `AND`/`OR` formulas against the classical $S_4$ affine barrier, and a $\dim_{\mathbb{R}} \mathbb{C}P^{2^s-1} = 2(2^s - 1)$ output-Hessian rank bound.
2. **Layer 1 — Zero-Dependency Constructive Lean 4.36.0 Kernel ([`lean/PvPCore/`](lean/PvPCore/), `25` modules, `33,275` LOC):** Zero external package dependencies, zero `sorryAx`, zero `Lean.ofReduceBool`, with **`604` flagship theorems** audited via `#print axioms` in [`PvPCore/AxiomAudit.lean`](lean/PvPCore/AxiomAudit.lean)—**`569` (`94.2%`) completely free of `Classical.choice`**.
3. **Layer 2 — Upstream `PaperLib` + `CslibFrontier` + `Mathlib` Dual-Layer Bridge ([`lean-bridge/PvPBridge/`](lean-bridge/PvPBridge/), `8` modules, `2,858` LOC):** Connects `PvPCore`'s constructive ring carriers and metacomplexity structures directly to Google DeepMind's [`PaperLib`](https://github.com/google-deepmind/formal-papers) (`v4.36.0`), [`cslib-frontier`](https://github.com/cslib-community/cslib-frontier), [`TauCeti`](https://github.com/TauCetiProject/TauCeti), and `Mathlib4` (`76` audited cross-library theorems, `0` `sorryAx`, `0` `.megatheoremAx`, `~15s` builds across `9,703` jobs via prebuilt `.olean` caches).
4. **Native Zero-Dependency Rust 2024 Bit-Sliced Engine ([`rust/`](rust/), `pvp-core-rs`, `6` engines, `8,216` LOC):** Pure `rustc 1.98` (`[dependencies]` empty) delivering `11.16 × 10^9` cubic $\mathbb{F}_2$ points/sec on a single core, `1.97 × 10^9` weight-4 Walsh tuples/sec, `37 ms` exact 5-wire `65,536`-table Boolean/quantum synthesis sweeps, `0.54 ms` $N=112$ quadratic Yamakawa–Zhandry breaks, and `4.0 µs` Hensel/Newton $2$-adic DVR Smith Normal Forms.

---

## Standalone Paper (`paper/`)

- **[Limits on Quantum Catalytic Space Collapse: Uniform Oracle Separations and Two-Qubit Commutator Trees](paper/quantum_catalytic_space_monogamy.pdf)** ([`.typ` source](paper/quantum_catalytic_space_monogamy.typ), [`refs.bib`](paper/refs.bib))
  - **Two-Rung Uniform Oracle Separation Against `URASC` (Theorems 13 & 15, Corollary 16):**
    - *Rung 1 — Exact ($\delta = 0$) & Total (`DICTATOR` on all $\{-1,1\}^N$, $N = 2^m$):* Preparing $a = m$ clean ancillas in $|0^m\rangle$ $0$-implements $U_x = Z^{(1-x_0)/2}$ in $T_0 = 1$ query (`ctrlDiag_clean_zero_exact`), whereas every catalytic circuit on $s$ clean qubits and *any* $c$ catalytic qubits requires $T \ge 2^{m-s}/12$ queries (`dictator_sensitivity_tradeoff`), knocking out both Exactness and Promise objections in the wide-address regime.
    - *Rung 2 — Sublinear Query Length Inside Williams's Window (`2-FORRELATION`, $m \ll \sqrt{t\log t}$):* Clean circuits implement $Z^{\mathrm{Forr}(f,g)}$ in size $T_0 = \Theta(m^5) \gg m$, depth $O(\log m)$, and error $2^{-\Omega(m^2)}$, whereas catalytic circuits require $T^2 \cdot 2^s = \Omega(2^{m/2})$ (`BQTIME[O(m^3)]^O ⊈ BQCSPACE_C[o(m), poly]^O`). Section 4.4 (`ExactSpaceCollapse.lean`) adds exact $\delta = 0$ 12-query Chebyshev-$T_3$ amplification and exposes a **4-query $\mathrm{DQC}_1$ self-duality leak** ($2^{-m}\mathrm{Tr}(V_{f,g_s}^2) = (\mathbb{E}_x[f(x)g_s(x)])^2$, `dqc1_four_query_self_dual_trace`) cured by contragredient $\mathrm{GL}(m, \mathbb{F}_2)$ masking $(x, y) \mapsto (Ax, A^{-T}y)$ at $\Delta_4 = (2^{m-1}-1)^{-1} = \Theta(1/N)$.
  - **Unconditional `PromiseBQL ⊆ PromiseCLP` (Proposition 17):** Lifting real `{Toffoli, H}` gates via $2G_t = A_t + B_t\sqrt{2}$ and $\iota(A + B\sqrt{2}) = \binom{A\;\;2B}{B\;\;\;\;A} \in \mathbb{Z}^{2D\times 2D}$ embeds $2^T U_x$ as the $(T, 0)$ block of the inverse of a unit-determinant $(T+1)2D \times (T+1)2D$ lower-bidiagonal integer matrix $L_x$ (`bidiag_det_eq_one`, `bql_circuit_cramer_minor`). Combining Cook–Driscoll–Smal (`CDS26`, `arXiv:2610.41723`) catalytic determinant minors modulo $O(\log n)$-bit primes with Hesse–Allender–Barrington (`HAB02`) `TC^0 ⊆ L` Chinese-remainder comparison $2S_{\mathrm{acc}}(x) > 4^T$ places `PromiseBQL` inside `PromiseCLP` without analytic matrix-inversion conditioning.
  - **Two-Wire Commutator Trees & Output Tangent Rank (Theorems 1–4):** $s = 1$ clean qubit and $c = 1$ catalytic qubit evaluate any depth-$h$ De Morgan `AND`/`OR` formula as phase-exact $X^{f(x)} \otimes I_2$ in $4^h$ bit-flip queries over $\mathbb{Z}[1/\sqrt{2}]$ (`chAndTree_correct`, `chOrTree_correct`), whereas 1 quantum wire (phase-exact) or 2 classical $S_4 = \mathrm{AGL}(2, \mathbb{F}_2)$ wires compute only $\mathbb{F}_2$-affine functions (`no_s4_classical_2wire_catalytic_and`). Smooth pure-state catalytic families satisfy $\mathrm{rank}(\mathrm{Hess}) \le 2(2^s - 1) = \dim_{\mathbb{R}} \mathbb{C}P^{2^s-1}$ (`sum_sq_hessian_eq_two_gram`, `no_r_by_m_pos_diag_gram_ordered_ring`).

---

## 1. Thirteen Formalized Pillars Across Complexity, Metacomplexity, Algebra, & 3+1D Physics

| Pillar | Exact Theorem / Structural Dichotomy | Verified Lean & Rust Modules |
| :--- | :--- | :--- |
| **1. Multi-Qubit Circuit Syntax, Catalytic Contracts, & `PromiseBQL ⊆ PromiseCLP`** | Formalizes injective wire registers (`QReg`), `{H, X, Z, CNOT, Toffoli}` circuits (`GateCode`, `CircuitCode`), clean/catalytic realization closure (`RealizesCatalytic.seq`, `RealizesCatalytic.inv`), Fortnow–Rogers `AWPP` integer path-gap duality $(\sqrt{2})^h U_{x,y} \in \mathbb{Z}$ (`evalCircuitMat_eq_scaled_intPathGap`), ring-universal $N\times N$ Laplace cofactor/adjugate Cramer inversion (`matMul_adjugate_right`), unit-determinant block lower-bidiagonal minor reduction (`bql_circuit_cramer_minor`), and Chiu–Davida–Litow primorial CRT recovery (`signed_minor_primorial_crt_exact`). | [`Syntax.lean`](lean/PvPCore/Syntax.lean), [`DyadicCrtBQL.lean`](lean-bridge/PvPBridge/DyadicCrtBQL.lean) |
| **2. `MetaCAPP`, Quantum Karp–Lipton Midpoint Variance Cliff, & Hybrid Off-Promise Blindness** | Separates additive `CAPPOracle` estimation (`capp_derandomizes_bpp`, JVV conditional prefix sampling `capp_prefix_conditional_sampling`) from `[0, 1/3] ∪ [2/3, 1]` `PromiseGapOracle`s. Over exact complex projective (`I\otimes I + \mathrm{SWAP}`, $M=6$ stabilizer witness) and real spherical (`I\otimes I + \mathrm{SWAP} + |\mathrm{Bell}\rangle\langle\mathrm{Bell}|$, $M=8$ dyadic octagon witness) $2$-designs, **1-cut** Born-shadow estimation has dimension-free second moment $< 2$ (`midpoint_1cut_second_moment_lt_two`), whereas **$r \ge 2$ cuts** blow up exponentially as $\Theta(D^{r-1})$ (`multi_cut_variance_exponential_blowup`, `multi_cut_r_exponential_lower_bound`). Gate-by-gate LFKN verification stays sound under `CAPP` (`capp_hybrid_rejects_cheating_prover`), while an exact ($\varepsilon = 0$) `PromiseGapOracle` is completely blind to midpoint witness cheating inside $(1/3, 2/3)$ (`promise_gap_blind_at_midpoint`). | [`MetaCAPP.lean`](lean/PvPCore/MetaCAPP.lean), [`metacapp_karp_lipton_findings.md`](notes/metacapp_karp_lipton_findings.md) |
| **3. Wigner–Araki–Yanase (WAY) Obstructions, Åberg's Marginal Lock, & 3+1D Dual-Rail Escape** | Under additive charge conservation $[W, Q_S \otimes I_C + I_S \otimes Q_C] = 0$, exact product-state catalysis forces $[U, Q_S] = 0$ (`way_product_catalysis_commutes`). Allowing arbitrary residual entanglement ($\mathrm{Tr}_S(\rho') = \sigma_C$, Åberg `PRL 2014`) still locks $\mathrm{Tr}(Q_S \rho'_S) = \mathrm{Tr}(Q_S \rho_S)$ (`aberg_marginal_catalysis_locks_first_moment`), freezing extremal charge eigenstates identically ($\rho'_S = |0\rangle\langle 0|$, Born overlap $1/2 < 2/3$ on $|+\rangle$, `aberg_no_marginal_catalytic_hadamard`). Proves tight linear-$c$ battery drain (`way_battery_drain_tight_aberg_ladder`), exact $2/L$ (`X`) and $1/L$ (`H`) finite-$L$ Åberg ladder drift (`aberg_ladder_uniform_drift_exact`), and zero-catalyst 2-qubit dual-rail DFS escape `[U_dualH, Z⊗I + I⊗Z] = 0` (`dual_rail_dfs_exact_hadamard`). | [`WAYCatalytic.lean`](lean/PvPCore/WAYCatalytic.lean), [`way_catalytic_findings.md`](notes/way_catalytic_findings.md) |
| **4. $\mathbb{Z}_2$-Graded Koszul Fermionic `FinGoI`, 4-Majorana Braids, & Matchgate Pfaffian Defect** | Mechanizes $\mathbb{Z}_2$-graded super-matrices, universal supertrace vanishing $\mathrm{STr}([A, B]_s) = 0$ (`superTrace_superComm_zero`), symmetric monoidal `koszulTensor` + `koszulSwap` Yang–Baxter and hexagon identities (`koszulSwap_yang_baxter`, `koszulSwap_hexagon`), and fermion-parity superselection closure under causal `FinGoI` feedback (`contractWire0Loop_preserves_even`, `execGoI_preserves_even`). Constructs the 4-Majorana Clifford algebra & Ivanov/Artin braid group (`majoranaBraid_artin`, `majoranaBraid_isMatchgate`) and proves the 1D planar matchgate Wick/Pfaffian group law (`matchgate_group_closure`): fermionic `fSWAP` is an exact matchgate ($\det A = \det B = -1$, `fswap_is_matchgate`), whereas bosonic `SWAP` and `CZ = SWAP · fSWAP` suffer Pfaffian defects $\pm 2$ (`bosonic_swap_breaks_matchgate`) and spread $\gamma_0 \mapsto -i\gamma_0\gamma_1\gamma_2$ (`fswap_linear_vs_bosonic_swap_cubic_majorana`). | [`KoszulGoI.lean`](lean/PvPCore/KoszulGoI.lean), [`koszul_goi_findings.md`](notes/koszul_goi_findings.md) |
| **5. Causal `FinGoI` Monotones: Archimedean Collapse vs. $\sqrt{2}$-Adic Bruhat–Tits Fuel** | Under Householder wire contraction $U(V, r) = (1 \oplus V)R(r) \mapsto V$, **every** smooth/polynomial function of $U_{ab}^2$ collapses to $\Phi \equiv 0$ on $O(k, \mathbb{R})$ ($k \ge 2$) and dense $O(3, \mathbb{Z}[1/\sqrt{2}])$ (`sde = 4`, $m = 4 \to 3$) via $\mathfrak{so}(k)$ Lie-tangent variation (`lie_tangent_bulk_first_variation`), surviving only on finite $O(2, \mathbb{Z}[1/\sqrt{2}]) \cong D_8$ (`dyadic_unit_circle_finite_octagon`, `deficitCrown8_hadamard2_sos`). At $\mathfrak{p} = (\sqrt{2})$, the **Bruhat–Tits DVR Smith Normal Form fuel $\mathcal{V}_{\sqrt{2}}(U) = \max_{|S|=|T|} \mathrm{sde}(\det U_{S,T})$** is faithful on integral $O(m, \mathbb{Z}[1/\sqrt{2}])$, exposes $U_{17} \to V_{16}$ 32-butterfly camouflage ($8 \ge 6$), and is unconditionally monotone (`minor_sde_monotone_contractWire0`), while non-zero self-loops obey $(1 - u_{00})\det V = \det W - \det U_{\mathrm{border}}$ (`det_redheffer_nonzero_loop_identity`) and birth odd primes (`redheffer_prime_birth_7_to_13`). | [`PositivMonotone.lean`](lean/PvPCore/PositivMonotone.lean), [`FinGoI.lean`](lean/PvPCore/FinGoI.lean), [`dvr_snf.rs`](rust/src/dvr_snf.rs) |
| **6. Cubic $\mathbb{F}_2$ Phase-Hypergraphs & `coPromiseBQP` Refutation Hierarchy** | Compiles `{Toffoli, H}` circuits to $v = h - n$ cubic exponential sums: $h = 2n$ lies in $\mathsf{P}$, while $h = 3n$ equals **Cubic Forrelation** (`two_sandwich_cubic_forrelation`), saturated at unit amplitude by Gold's cubic APN bent function $\mathrm{Tr}(x_1 x_2^3)$ (`gold_cubic_forrelation_unit_amplitude`, `goldBent10_walsh_sq_eq_1024`). Gowers $U^3$ derivatives drop to degree $\le 2$ with $a \in \mathrm{rad}(B_a)$ (`trilinear_radical_contains_dir`). For vanishing sums, an invertible $22\times 22$ $\mathbb{F}_2$ Reed–Muller witness (`no_affine_bijection_flips_P_no_affine`) strictly separates general vanishing cubics above shift and $\mathrm{AGL}(v, \mathbb{F}_2)$ involution certificates. | [`CubicPhase.lean`](lean/PvPCore/CubicPhase.lean), [`cubic_f2.rs`](rust/src/cubic_f2.rs) |
| **7. Mask-Free $\mathsf{TFNP} \cap \mathsf{FBQP}$ vs. Root-Pinned Isotropic MQ Collapse** | Reed–Solomon Yamakawa–Zhandry defeats classical Hoeffding sampling without secret wire masks (`yzPostQftAmp_vanishes_outside_code`, `hashWalsh_nonzero_error_mass`), **unless** per-symbol hashes have $\mathbb{F}_2$-degree $\le 2$: constructive division-free $\mathbb{F}_2$ elimination (`exists_n_dim_isotropic_subspace_of_sq_le` for $N \ge n^2$, and root-pinned `reed_solomon_pinned_isotropic_subspace` whenever $m \ge 4(n-k)$ at rate $k/n \ge 1/2$) builds a common isotropic subspace linearizing the system in `0.54 ms`, whereas degree $\ge 3$ / inversion hashes break 2-body isotropy (`high_degree_andAll_isotropic_yet_non_affine`). | [`TotalSearchMQ.lean`](lean/PvPCore/TotalSearchMQ.lean), [`mq_yz.rs`](rust/src/mq_yz.rs) |
| **8. Crystallographic Anyons ($r \in \{3,4,6\}$) & the $k = 1\dots 5$ Design Impostor Ladder** | Proves $\delta_r^2 \in \mathbb{Q} \cap (0,4) \iff r \in \{3, 4, 6\}$ (`crystallographic_all_levels_dichotomy`): $r=5,7,8$ flip Galois $SU(p,q)$ forms while $r=6$ ($\delta=\sqrt{3}$) embeds in qutrit Clifford $\mathrm{Cl}_m(3)$. Certifies exact moment snaps across $k=1$ Pauli, $k=2$ $\mathrm{Cl}_m(3)$, $k=3$ $\mathrm{Cl}_n(2)$ (`30 > 24`), $d=4$ Witting $\mathrm{PSp}(4,\mathbb{F}_3)$ (`25 = 4!+1`), and $d=2$ binary icosahedral $2I \subset SU(2)$ **5-design** in $\mathbb{Z}[\phi]$ (`1, 2, 5, 14, 42`, snapping to `133 = C_6 + 1` at $k=6$), bridged directly to `PaperLib`'s `Matrix.unitaryFramePotential` (`twoI_ensemble_is_5design_not_6design`) and `PaperLib.BooleanFunction.IsBentFunction` (`bent_boolDirDeriv_walsh_vanishes_hyperplane_and_zero`). | [`Crystallographic.lean`](lean/PvPCore/Crystallographic.lean), [`GaloisJW4.lean`](lean/PvPCore/GaloisJW4.lean), [`ExactSpaceCollapse.lean`](lean/PvPCore/ExactSpaceCollapse.lean), [`BentDesignBridge.lean`](lean-bridge/PvPBridge/BentDesignBridge.lean), [`bent_impostor.rs`](rust/src/bent_impostor.rs) |
| **9. Krylov Blindness, Squier $H_2$, & `BCKLS` Quadratic-Extension Compilers** | Commutative-ring Feynman–Kitaev clocks remain confined to Krylov dimension $\le 2(T+1)$ with $2T$ gate-blind Hankel moments (`fk_circuit_krylov_invariant`), and `ChainComplex3` separates $H_2 \neq 0$ (`twoTetra_H2_nonzero`) from critical-triple coboundary obstructions. In `lean-bridge/`, `compileZSqrt2Program` compiles arbitrary transparent `BCKLS14` register programs over $\mathbb{Z}[\sqrt{2}]$ (including bilinear `addMul`) into doubled $\mathbb{Z}$-register programs preserving exact catalyst restoration (`compileZSqrt2Program_preserves_catalytic_restoration`). | [`KrylovSquier.lean`](lean/PvPCore/KrylovSquier.lean), [`CatalyticQuantumBridge.lean`](lean-bridge/PvPBridge/CatalyticQuantumBridge.lean) |
| **10. Metric Tensor Cut Pricing, 2D Grid Isoperimetry, & Boolean Idempotence (`x² = x`) Shield** | Formalizes Steiner-triangle hyperedge cut pricing (`triHalfPerim3_dominates_each_edge`, `cutEdgePrice_submodular`), constructive Choice-free **2D $L\times L$ grid edge-isoperimetry** $\min(|S|, L^2 - |S|) \le L \cdot \mathrm{cut}(S)$ (`grid2D_isoperimetric_lower_bound`) vs. 1D planar matchgate `O(1)` cut width (`matchgate_1D_vs_grid_2D_crossing_synthesis`), Pólya's $2\times 2$ signing vs. $3\times 3$ ($K_{3,3}$) permanent-determinant obstruction (`polya_3x3_no_hadamard_det_eq_perm`) alongside $\mathrm{perm} = \det$ in char 2 (`matPerm_eq_matDet_of_char_two`), and Möbius uniqueness + $\prod_i (x_i^2 - x_i)$ Boolean hypercube collapse (`idempVanishPoly_nonzero_formal_yet_zero_on_cube`) explaining why algebraic `VP ≠ VNP` leaves Boolean `P` vs. `NP`/`PromiseBQP` shielded. | [`TensorIdempotence.lean`](lean/PvPCore/TensorIdempotence.lean), [`tensor_pricing.rs`](rust/src/tensor_pricing.rs), [`tensor_idempotence_findings.md`](notes/tensor_idempotence_findings.md) |
| **11. Unitary & State Natural Proofs (`arXiv:2610.06826`) vs. $\sqrt{2}$-Adic Valuation Evasion** | Mechanizes Unitary & State Razborov–Rudich naturalness (`unitary_natural_proofs_barrier`, `state_pral_natural_proofs_barrier`, fixed-Magic-rung `magic_rung_natural_barrier`) and pulls diagonal phase unitaries back to `Cslib.Circuits.Boolean.not_isUseful_PPoly_of_isNatural` (`unitary_phase_pullback_natural_barrier`). Proves degree-4 stabilizer magic (`ipr4Sum`) is $4D^2\varepsilon$-Lipschitz and trapped by $\tau$-bit truncation (`ipr4_threshold_trapped_by_natural_barrier`), whereas on dense $SO(3, \mathbb{Z}[1/\sqrt{2}])$, Cayley–Hamilton powers of `rot3Dyadic` (`2M^3 + M^2 - M - 2I_3 = 0`) satisfy $\mathrm{sde}(M^k) = 2k$ (`rot3Pow_sde_strict_growth`) and constructively yield pigeonhole witnesses $2^{-\tau}$-close to $I_3$ with arbitrarily high `sde` (`sde_evades_unitary_natural_proofs_on_O3`). | [`QuantumNaturalProofs.lean`](lean/PvPCore/QuantumNaturalProofs.lean), [`NaturalProofsBridge.lean`](lean-bridge/PvPBridge/NaturalProofsBridge.lean), [`quantum_natural_proofs_findings.md`](notes/quantum_natural_proofs_findings.md) |
| **12. Quantum `MQCSP` / `UMCSP`: Gate-Peeling Self-Reduction, Cantor Anti-Largeness, & Sparse Anticheckers** | Enumerates `{H, X, Z, CNOT, Toffoli}` circuits (`(allGateCodes n).length ≤ 3n + n^2 + n^3`), builds a computable Choice-free Cantor diagonalizer (`hardTable_disagrees_witness`, `shannon_quantum_mcsp_anti_largeness`), and proves Chia–Chou–Zhang–Zhang **gate-peeling search-to-decision** (`umcsp_search_to_decision`) recovering globally shortest `UMCSP` circuits in $\le (s+1)(1 + |\mathcal{G}_n|)$ decision queries. Bridges to `Cslib.MCSP.IsAntiChecker` (`mqcsp_exists_sparse_antichecker`, `gapMCSP_noSet_forces_quantum_antichecker` of size $\le 16b$) and sweeps all `256` ($n=3$) and `65,536` ($n=4$) Boolean truth tables in bit-sliced Rust (`< 40 ms`). | [`QuantumMCSP.lean`](lean/PvPCore/QuantumMCSP.lean), [`QuantumMCSPBridge.lean`](lean-bridge/PvPBridge/QuantumMCSPBridge.lean), [`mcsp_quantum.rs`](rust/src/mcsp_quantum.rs), [`quantum_mcsp_findings.md`](notes/quantum_mcsp_findings.md) |
| **13. Quantum State Kolmogorov `GapH`, `EFI ⇔ 1-PRS`, Kretschmer's `CAPP` Schism, & Oracle `Kt` Conservation** | Formalizes `StateKt` & smoothed `GapH` (`arXiv:2510.07859`, `2610.18799`), `EFI` purification pairs (`bell_marginal_not_high_fidelity_any_pure_state`), and `gapH_decider_breaks_1prs` $\leftrightarrow$ `secure_1prs_implies_gapH_hardness`. Proves **Kretschmer's Schism** (`arXiv:2103.09320`): a 1-call `CAPP` threshold decider breaks *every* bounded-key `PRS` (`2K \le D`) against any 1-design (`capp_breaks_bounded_key_prs`), whereas physical uniform-key Swap-Tests land inside `(1/3, 2/3)` (`swapTest_uniform_key_in_offPromiseZone`) and classical `NP` queries have `0` state advantage (`classical_oracle_query_state_blind`). Proves Aaronson–Kuperberg Boolean-oracle synthesis forces `GapMKtP`-hard truth tables via Turing-machine Levin-`Kt` conservation (`exists_levinKtNat_comp_le_of_computableInPolyTime`, `aaronson_kuperberg_states_force_gapMKtP_hard_oracles`). | [`QuantumKolmogorovEFI.lean`](lean/PvPCore/QuantumKolmogorovEFI.lean), [`KolmogorovEFIBridge.lean`](lean-bridge/PvPBridge/KolmogorovEFIBridge.lean), [`quantum_kolmogorov_efi_findings.md`](notes/quantum_kolmogorov_efi_findings.md) |

---

## 2. Dual-Layer Lean 4.36.0 Architecture (`lean/` + `lean-bridge/`)

`pvp` splits its Lean 4.36.0 formalization into two complementary packages so day-to-day kernel iteration stays instantaneous and `Classical.choice`-auditable while enjoying full access to Mathlib, `PaperLib`, and `cslib-frontier`:

- **Layer 1 (`lean/PvPCore/`, `25` modules, `33,275` LOC, zero external dependencies):**
  Compiles from scratch in `~25s` (`54` jobs) with zero Mathlib overhead. [`PvPCore/AxiomAudit.lean`](lean/PvPCore/AxiomAudit.lean) runs `#print axioms` on **`604` flagship declarations**, verifying `0` `sorryAx`, `0` `Lean.ofReduceBool`, and **`569` (`94.2%`) completely `Classical.choice`-free proofs** (`[propext, Quot.sound]` or `0` axioms).
- **Layer 2 (`lean-bridge/PvPBridge/`, `8` modules + root, `2,858` LOC):**
  Requires `PvPCore` (`path = "../lean"`) alongside [`google-deepmind/formal-papers`](https://github.com/google-deepmind/formal-papers) (`PaperLib` `v4.36.0`, pulling in `Mathlib4`, `TauCeti`, `cslib`, and `cslib-frontier`). Hydrated via `PaperLib`'s lazy artifact cache (`fetch_lake_cache.sh`), `PvPBridge` compiles across `9,703` upstream jobs in `~15s` with `0` `PvPBridge` warnings, `0` `sorryAx`, and `0` `.megatheoremAx` ([`BridgeAudit.lean`](lean-bridge/PvPBridge/BridgeAudit.lean), `76` audited theorems).

---

## 3. High-Velocity Zero-Dependency Rust Engine (`rust/` — `pvp-core-rs`)

Pure Rust 2024 (`rustc 1.98`, empty `[dependencies]`, cold `--release` build `1.4s`, full 6-target test suite `0.49s`):

- **[`dvr_snf.rs`](rust/src/dvr_snf.rs):** Exact `i128` $\mathbb{Z}[\sqrt{2}]$ arithmetic and Hensel/Newton $\bmod\,2^{32}/2^{64}/2^{128}$ DVR Smith Normal Form computing $\mathcal{V}_{\sqrt{2}}(U)$ in `4.0 µs` per $32 \times 32$ matrix (`4,000` random causal `FinGoI` contractions verified in `16.0 ms` with `0` violations).
- **[`cubic_f2.rs`](rust/src/cubic_f2.rs):** `{Toffoli, CCZ, CNOT, CZ, H, X, Z}` hypergraph compiler, `0.63 ms` `512`-variable bit-sliced Dickson + Arf Clifford solver, `[u64; 4]` 256-way Gray-code cubic exponential-sum sweeper (`1.50 ms` for $v = 24$, $1.67 \times 10^7$ points = **`11.16 × 10^9` pts/sec** on 1 core), and exhaustive `373,024`-involution verification of $\mathrm{AGL}(6, \mathbb{F}_2)$ refutation witnesses.
- **[`mq_yz.rs`](rust/src/mq_yz.rs):** `GF(2^m)` Reed–Solomon + Berlekamp–Welch dual decoder, mask-free `P` verifier, and `0.54 ms` `u64`-packed common-isotropic-subspace linearizer breaking $N = 112$-bit quadratic YZ hashes (`10/10` solved) vs. `0%` forgeries on degree-15 inversion hashes.
- **[`bent_impostor.rs`](rust/src/bent_impostor.rs):** `5.42 ms` `u64` `popcnt` Walsh scanner over all $\binom{128}{4} = 10,668,000$ weight-4 tuples at $m = 6$ ($N = 64$ cubic bent pairs, verifying $\Delta_4 = (2^{m-1}-1)^{-1} = 1 \to 1/7 \to 1/31$), plus exact `u128` / $\mathbb{Z}[\phi]$ frame potentials across the $k = 1 \dots 5$ impostor hierarchy up to all `120` golden icosians of $2I$.
- **[`tensor_pricing.rs`](rust/src/tensor_pricing.rs):** Exhaustive 2D $L \times L$ grid cut-isoperimetry verifier (`65,536` cuts at $L=4$), Gray-code Ryser `O(2^n n)` `i128` permanent vs. Bareiss determinant, Pólya $3 \times 3$ sign-mask refuter (`0 / 512`), and Boolean $x^2 = x$ multilinearization engine (`0.02s`).
- **[`mcsp_quantum.rs`](rust/src/mcsp_quantum.rs):** Bit-sliced exact BFS synthesizer over all `256` ($n=3$, `32 ms`) and `65,536` ($n=4$, `37 ms`) Boolean truth tables comparing classical reversible, catalytic `CMCSP` ($S_4$ vs. $O(4, \mathbb{Z}[1/\sqrt{2}])$), and quantum `MQCSP` sizes alongside exact vs. greedy OPS19 anticheckers.

---

## 4. Repository Layout

```text
├── paper/
│   ├── quantum_catalytic_space_monogamy.typ  # Typst manuscript (Two-Rung URASC, PromiseBQL <= PromiseCLP, 2-wire trees)
│   ├── quantum_catalytic_space_monogamy.pdf  # Compiled 13-page PDF (typst 0.15+)
│   └── refs.bib                              # Verified bibliography
├── lean/                                     # Layer 1: Zero-dep Lean 4.36.0 constructive kernel (33,275 LOC)
│   ├── PvPCore.lean                          # Root umbrella (25 modules, 0 deps, 0 sorryAx)
│   └── PvPCore/
│       ├── Algebra.lean                      # CommRingOps, LinearOrderedCommRing, polymorphic finSum/Mat
│       ├── Tactics.lean                      # Choice-free reflective sparse-polynomial normalizer poly_ring_r
│       ├── Dyadic.lean                       # Z[1/sqrt(2)], DyadicQ, canonical reduce, sde_spec
│       ├── ZPhi.lean                         # Unified Z[phi] ordered ring & Zeta10 bridge
│       ├── GoldenTL.lean                     # Z[zeta_10], JW_4 q-dim units, Kauffman-Artin braids
│       ├── GaloisJW4.lean                    # SU(2)<->SU(1,1), sigma^10=1, 14-diagram TL_4(phi) & JW_4
│       ├── Crystallographic.lean             # Master r in {3,4,6} rational-root dichotomy & SU(p,q) flips
│       ├── FinGoI.lean                       # Nilpotent trace trap, SubPerm closure, phase-oracle invisibility
│       ├── PositivMonotone.lean              # Householder GoI master eq, Lie-tangent kills, octagon, minor sde, prime birth
│       ├── Syntax.lean                       # QReg, {H,X,Z,CNOT,Toffoli} AST, RealizesCatalytic, path-gap, Cramer BQL->CLP
│       ├── Catalytic.lean                    # Perm DQC1 cardinality collapse & fractional ctrlH4 witness
│       ├── CatalyticMonogamy.lean            # Ordered-ring Bareiss Gram, H=2J^T J, BCKLS, 2-wire AND/OR vs S_4
│       ├── SensitivityBounds.lean            # N <= 12 T 2^s OR bound, Walsh double count, trace cancellation
│       ├── ExactSpaceCollapse.lean           # Rung 1 Dictator, Chebyshev-T3, 4-query DQC1 self-dual trace, k-design ladder
│       ├── MetaCAPP.lean                     # CAPP vs PromiseGap, 2-design 1-cut vs r-cut variance cliff, hybrid blindness
│       ├── WAYCatalytic.lean                 # Product WAY, Aberg marginal catalysis lock, finite-L ladder, dual-rail DFS
│       ├── KoszulGoI.lean                    # Z_2 super-matrices, Koszul hexagon, GoI superselection, 4-Majorana matchgates
│       ├── TensorIdempotence.lean            # Steiner cut pricing, 2D grid isoperimetry, Polya 3x3, Boolean x^2=x collapse
│       ├── QuantumNaturalProofs.lean         # Unitary/state natural barrier, ipr4 Lipschitz trap, O(3) sde evasion
│       ├── QuantumMCSP.lean                  # UMCSP gate-peeling search-to-decision, Cantor anti-largeness, CMCSP/MQCSP
│       ├── QuantumKolmogorovEFI.lean         # StateKt/GapH, EFI<->1-PRS, Kretschmer CAPP schism, oracle incompressibility
│       ├── CubicPhase.lean                   # Cubic F_2 compiler, rad(B_a), 3-rung coPromiseBQP, Gold APN n=6,10
│       ├── TotalSearchMQ.lean                # Constructive F_2 isotropic MQ collapse, RS root-pinning, YZ purity
│       ├── KrylovSquier.lean                 # CommRingOps FK Krylov invariance & ChainComplex3 H_2/H^2
│       └── AxiomAudit.lean                   # Unified #print axioms audit (604 theorems, 569 Choice-free)
├── lean-bridge/                              # Layer 2: Dual-layer bridge to PaperLib, CslibFrontier, & Mathlib (2,858 LOC)
│   ├── PvPBridge.lean                        # Root bridge entry point
│   └── PvPBridge/
│       ├── MathlibExports.lean               # Zero-warning Lean 4.36 module boundary shim
│       ├── DyadicCrtBQL.lean                 # CommRing ZSqrt2/DyadicQ, Matrix adjugate minors, PrimorialCrt BQL->CLP
│       ├── CatalyticQuantumBridge.lean       # BCKLS Program over ZSqrt2 -> Z compiler, Kitaev catalystQubit & RealEncoding
│       ├── BentDesignBridge.lean             # Universal PaperLib IsBentFunction hyperplane law & ZPhi -> R 5-design bridge
│       ├── NaturalProofsBridge.lean          # Phase-oracle pullback to Cslib.Circuits.Boolean.not_isUseful_PPoly_of_isNatural
│       ├── QuantumMCSPBridge.lean            # Sparse quantum antichecker bridge (#Y <= 16b) to Cslib.MCSP.IsAntiChecker
│       ├── KolmogorovEFIBridge.lean          # Poly-time Levin-Kt conservation & Aaronson-Kuperberg GapMKtP pullback
│       └── BridgeAudit.lean                  # 76-theorem #print axioms audit (0 sorryAx, 0 .megatheoremAx)
├── rust/                                     # Zero-dep Rust 2024 bit-sliced engine (pvp-core-rs, 8,216 LOC)
│   ├── Cargo.toml
│   ├── src/{lib,dvr_snf,cubic_f2,mq_yz,bent_impostor,tensor_pricing,mcsp_quantum}.rs
│   └── tests/{test_dvr_snf,test_cubic_f2,test_mq_yz,test_bent_impostor,test_tensor_pricing,test_mcsp_quantum}.rs
├── src/pvp_core/                             # Spectral, continuous-group, & Z3 Python modules
├── notes/                                    # Mathematical derivations & empirical benchmark ledgers
└── tests/                                    # Deterministic Python/Z3 test suites
```

---

## 5. Verification

```bash
# 1. Layer 1: Zero-dep Lean 4.36.0 kernel + 604-theorem #print axioms audit (569 Choice-free)
cd lean && lake build && cd ..

# 2. Layer 2: Dual-layer PaperLib + CslibFrontier + Mathlib bridge (76 audited theorems)
cd lean-bridge
lake update --keep-toolchain
bash .lake/packages/PaperLib/scripts/fetch_lake_cache.sh --root .
lake build
cd ..

# 3. Zero-dep Rust 1.98 narrow --release integration & benchmark suites (< 0.5s runtime)
cd rust
for t in test_dvr_snf test_cubic_f2 test_mq_yz test_bent_impostor test_tensor_pricing test_mcsp_quantum; do
    cargo test --release --test "$t"
done
cd ..

# 4. Compile Typst manuscript
cd paper && typst compile quantum_catalytic_space_monogamy.typ && cd ..

# 5. Python/Z3 verification suites
for t in tests/test_*.py; do PYTHONPATH=src python3 "$t"; done
```
