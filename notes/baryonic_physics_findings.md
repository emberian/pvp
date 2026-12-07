# Baryonic Physical Complexity Bounds: Local-Depolarizing $D_C$-Cancellation, 3-Rung Gauss-Law Catalytic Rigidity, & 3+1D Schwarzschild/Landauer Limits

Companion Lean 4 formalization: `lean/PvPCore/BaryonicPhysicsBounds.lean` (`48` flagship theorems audited in `PvPCore/AxiomAudit.lean`, `100%` `Classical.choice`-free, zero `sorryAx`, zero `Lean.ofReduceBool`).

---

## 1. Realistic Local 1-Qubit Depolarizing Noise, Exact $D_C$-Cancellation, & Open-Box Pumping

### 1.1 Exact $m$-Qubit Pauli-Weight Contraction (`local_depol_pauli_frobenius_contraction`)

Consider an $m$-qubit system ($D = 2^m$) evolving under arbitrary joint orthogonal/unitary gates $U_t$ interleaved with **independent local 1-qubit depolarizing noise** $\mathcal{N}_\eta := \mathcal{E}_\eta^{\otimes m}$, where on a single qubit
$$\mathcal{E}_\eta(\sigma) = (1 - \eta)\sigma + \frac{\eta}{2}\operatorname{Tr}(\sigma)\,I_2.$$
In `PvPCore/BaryonicPhysicsBounds.lean`, we construct $\mathcal{E}_\eta^{\otimes m}$ recursively over any `CommRingOps R` equipped with `inv2` (`inv2 + inv2 = 1`) and prove its exact Kraus equivalence with the 3-Pauli error channel (`depol1_eq_kraus_sum`):
$$4\,\mathcal{E}_\eta(A) = (4 - 3\eta) A + \eta\!\left(X A X^\top + (iY) A (iY)^\top + Z A Z^\top\right),$$
noting that the real antisymmetric matrix $\tilde{Y} = iY = \begin{pmatrix}0 & 1 \\ -1 & 0\end{pmatrix}$ satisfies $\tilde{Y} A \tilde{Y}^\top = Y A Y^\dagger$ identically on all matrices $A$.

Spanning $\mathrm{Mat}_{2^m}(R)$ by the $4^m$ real-orthogonal Pauli strings $P \in \{I, X, iY, Z\}^{\otimes m}$ (`pauliStrMat`, `pauliStrMat_orthogonality`: $\operatorname{Tr}(P^\top Q) = 2^m \delta_{P,Q}$) with Hamming weight $w(P)$ (`pauliStrWeight`), we prove:
1. **Exact Eigenoperator Law (`localDepol_pauliStrMat`)**: $\mathcal{E}_\eta^{\otimes m}(P) = (1 - \eta)^{w(P)} P$.
2. **Frobenius Self-Adjointness (`localDepol_selfAdjoint`)** and **Exact Parseval Identity (`pauli_parseval_frobNormSq`, `frobNormSq_localDepol_pauli_sum`)**: writing $\alpha_P(A) := 2^{-m}\operatorname{Tr}(P^\top A)$,
   $$\|A\|_F^2 = 2^m \sum_{P} \alpha_P(A)^2, \qquad \|\mathcal{E}_\eta^{\otimes m}(A)\|_F^2 = 2^m \sum_{P} (1 - \eta)^{2 w(P)} \alpha_P(A)^2.$$
3. **Uniform Traceless Contraction (`local_depol_pauli_frobenius_contraction`)**: Whenever $\operatorname{Tr}(A) = 0$, the weight-$0$ coefficient vanishes ($\alpha_{I^{\otimes m}}(A) = 0$), and every $P \neq I^{\otimes m}$ has $w(P) \ge 1$ (`pauliStrWeight_pos_of_ne_zero`). Hence for $0 \le 1 - \eta \le 1$, $(1 - \eta)^{2 w(P)} \le (1 - \eta)^2$ termwise, yielding
   $$\|\mathcal{E}_\eta^{\otimes m}(A)\|_F^2 \;\le\; (1 - \eta)^2 \|A\|_F^2.$$

### 1.2 Exact Catalytic-Dimension $D_C$-Cancellation & Closed-Box `BQCL` Depth Collapse

Let $m = s + c$ ($D_S = 2^s$ clean work qubits, $D_C = 2^c$ catalytic qubits, $D = D_S D_C$) with initial state $\rho_0 = \rho_S \otimes \frac{I_{D_C}}{D_C}$ ($\operatorname{Tr}(\rho_S) = 1$, $\|\rho_S\|_F^2 \le 1$, equality for any pure state $|\psi_0\rangle\langle\psi_0|$) and any balanced symmetric measurement projector $P_{\mathrm{acc}}$ ($P_{\mathrm{acc}}^\top = P_{\mathrm{acc}}$, $P_{\mathrm{acc}}^2 = P_{\mathrm{acc}}$, $\operatorname{Tr}(P_{\mathrm{acc}}) = D/2$; concrete witness `qubit0AcceptProj_balanced`).

1. **Exact $D_C$-Cancellation (`closed_box_noisy_bqcl_dc_cancellation`)**:
   Set $\Delta_t := \rho_t - \frac{I_D}{D}$ and $M := P_{\mathrm{acc}} - \frac{1}{2} I_D$. Using orthogonal Frobenius invariance (`frobNormSq_conj_orthogonal`), induction gives $\|\Delta_T\|_F^2 \le (1 - \eta)^{2T} \|\Delta_0\|_F^2 \le (1 - \eta)^{2T} \frac{2^s - 1}{D}$ (`noisyCircuitState_traceless_frob_bound`), while $\|M\|_F^2 = D/4$. Constructive Frobenius Cauchy–Schwarz (`matTrace_mul_sq_le_frob_of_symm`, proved via Lagrange's polynomial identity `lagrange_identity`) cancels $D = 2^{s+c}$ and $D_C = 2^c$ identically:
   $$4\left(\Pr_{\mathrm{acc}}(T) - \frac{1}{2}\right)^2 \;\le\; (2^s - 1)(1 - \eta)^{2T}.$$
2. **Pure-to-Mixed Convexity Pullback (`universal_pure_catalyst_implies_maximally_mixed`)**:
   By linearity of `noisyCircuitState` and $I_{2^c}/2^c = 2^{-c} \sum_{\tau \in \{0,1\}^c} |\tau\rangle\langle\tau|$, the acceptance probability on the maximally mixed catalyst equals the exact uniform average over all $2^c$ pure computational-basis catalysts $|\tau\rangle\langle\tau|$. Hence any circuit achieving $\Pr_{\mathrm{acc}} \ge p_{\mathrm{lo}}$ (or $\le p_{\mathrm{hi}}$) on **every** pure basis catalyst achieves the same bound on $I_{2^c}/2^c$.
3. **Unconditional Closed-Box Depth Collapse (`closed_box_noisy_bqcl_depth_collapse`)**:
   For bounded error ($\Pr_{\mathrm{acc}} \ge 2/3$ or $\le 1/3$ across all basis catalysts), $1 \le 9(2^s - 1)(1 - \eta)^{2T}$. Combining this with our constructive Bernoulli decay bound $(1 - \eta)^k(1 + k\eta) \le 1$ (`bernoulli_decay_bound`), for any half-life block $B \in \mathbb{N}$ satisfying $2 B \eta \ge 1$ we obtain the logarithm-free, choice-free unconditional depth cap
   $$T \;<\; B(s + 4) \;=\; O\!\left(\frac{s + 1}{\eta}\right),$$
   completely independent of $c$ (even for $c = \mathrm{poly}(n)$ or $c = 2^n$ catalytic qubits).

### 1.3 Open-Box Thermodynamic Pumping & 3+1D Boundary-Cooling Area Law

When an open-box noisy computer injects $r$ fresh clean qubits per step (or $s$ clean qubits every $T_{\mathrm{run}}$ steps), the von Neumann negentropy $N(\rho) := D(\rho \,\|\, I/d^m) = m \log_2 d - S(\rho)$ contracts multiplicatively under $\mathcal{E}_\eta^{\otimes m}$ by factor $\alpha$:
- For **qubits ($d = 2$)**, the sharp tensorized modified log-Sobolev inequality (MLSI) constant $\alpha_1(2) = 2$ of **Beigi–Datta–Rouzé** (*Commun. Math. Phys.* **376**, 753–794, 2020) gives $\alpha = (1 - \eta)^2$.
- For **general qudits ($d \ge 2$)**, **Müller-Hermes–Stilck França–Wolf** (*Commun. Math. Phys.* **346**, 857–883, 2016) gives $\alpha_1(d) \ge 1$, i.e. $\alpha = 1 - \eta$. *(Candid numerical note: for $d \ge 3$, $(1-\eta)^2$ is strictly violated on skewed mixtures $(1-p)|0\rangle\langle 0| + p I_d/d$, e.g. $d=3, \eta=0.05$ reaches contraction ratio $0.9043 > 0.9025 = (1-\eta)^2$; thus $\alpha = (1-\eta)^2$ is strictly qubit-specific, and the multiplicative MLSI step itself is an analytic external theorem whose exact algebraic recurrence consequences we mechanize.)*

Over any `LinearOrderedCommRing R`, we mechanize:
- **General Affine Contraction Recurrence (`open_pump_steady_state_bound`)**: $N_{t+1} \le \alpha N_t + r$ ($0 \le \alpha < 1$) implies
  $$(1 - \alpha) N_t \;\le\; (1 - \alpha)\alpha^t N_0 + r(1 - \alpha^t).$$
- **Qubit Steady-State & Episodic Ceilings (`open_pump_negentropy_ceiling`, `open_pump_episodic_ceiling`)**: At $\alpha = (1 - \eta)^2$, $\eta(2-\eta) N_t \le r$ whenever $\eta(2-\eta) N_0 \le r$ (e.g. $N_0 = 0$), and episodically $(1 - \alpha^{T_{\mathrm{run}}}) N_k \le (1 - \alpha^{T_{\mathrm{run}}})\alpha^{k T_{\mathrm{run}}} N_0 + s(1 - \alpha^{k T_{\mathrm{run}}})$.
- **3+1D Boundary-Cooling Area Law (`boundary_cooling_area_law_sub_volume`)**: If 2D surface cooling across $\partial B_R$ caps fresh qubit intake at $r \le C_{\mathrm{surf}} R^2$, then for every radius $R > C_{\mathrm{surf}} / (c_{\mathrm{bulk}} \eta)$ the steady-state negentropy is strictly sub-volumetric: $N_{\mathrm{steady}} < c_{\mathrm{bulk}} R^3$.

---

## 2. The 3-Rung Global vs. Local Gauss-Law Catalytic Rigidity Hierarchy

In `PvPCore/WAYCatalytic.lean`, we mechanized **Åberg's (`PRL 2014`)** finite-dimensional marginal-catalysis first-moment lock (`aberg_marginal_catalysis_locks_first_moment`). Subsequently, marginal catalysis with residual system–catalyst correlations (developed systematically by **Takagi–Shiraishi**, *Phys. Rev. Lett.* **128**, 240501, 2022, and in catalytic quantum resource/embezzlement frameworks such as **Wakaura–Tanimae**, `arXiv:2603.25774`) raises a sharp structural question: *how much charge structure can marginal catalysis unlock once we move from global symmetries to local lattice gauge theories?*

We mechanize the complete **3-Rung Hierarchy** constructively (`100%` `Classical.choice`-free):

| Rung | Symmetry / Constraint | Catalyst Protocol | Charge / Moment Behavior | Lean Theorem |
|:---|:---|:---|:---|:---|
| **Rung 1** | Global $\mathbb{Z}_2$: $[W, Z_R \otimes Z_C] = 0$ | Exact **product** catalysis ($W = X_R \otimes X_C$, $\sigma_C = \frac{1}{2}I_2$) | **UNLOCKED:** $\langle Z_R \rangle : +1 \to -1$, zero entanglement, zero drift | `rung1_global_z2_product_catalysis_flips_parity` |
| **Rung 2** | Global $U(1)$: $[W, Q_R + Q_C] = 0$ | Exact **marginal** catalysis (`rung2W` swap $(0,0)\leftrightarrow(-1,1)$, $(0,1)\leftrightarrow(+1,0)$) | **FIRST MOMENT ONLY:** $\langle Q_R \rangle : 0 \to 0$ locked, **$\langle Q_R^2 \rangle : 0 \to 1$ UNLOCKED!** | `rung2_global_u1_marginal_catalysis_unlocks_second_moment` |
| **Rung 3** | Local Graph Gauss's Law ($\nabla_v \cdot E = q_v$ for $U(1)$; $(\prod_{e \ni v} X_e) Z_v = +1$ for $\mathbb{Z}_2$) | Arbitrary gauge-invariant $W$ on $\mathcal{H}_{\mathrm{phys}}$ (incl. Wilson lines $c_u^\dagger U_e c_v$ crossing $\partial R$) | **EXACT ALL-MOMENTS & DISTRIBUTION LOCK:** $\forall f$, $\langle f(Q_R)\rangle' = \langle f(Q_R)\rangle$; $\mathrm{TV}(Q_R) \le \mathrm{TV}(\mathbf{E}_{\partial R}) \le \frac{1}{2}\|\mathrm{diag}(\sigma'-\sigma)\|_1$ | `rung3_local_gauss_marginal_catalysis_locks_all_moments`, `rung3_local_z2_gauss_locks_parity`, `rung3_local_gauss_tv_data_processing_bound` |
| **Escape** | Local Gauss's Law, neutral interior / closed loop | Interior dipole ($Q_R$ invariant) or closed 4-plaquette Wilson loop ($q_v$ invariant) + dual-rail $H_L$ | Preserves Gauss's law at all vertices, preserves $Q_R$, leaves **all** boundary fluxes & $\sigma_{\mathrm{ext}}$ untouched | `interior_dipole_preserves_gauss_and_boundary`, `closed_plaquette_wilson_loop_preserves_gauss_and_boundary`, `neutral_dipole_and_wilson_loop_preserve_gauss_and_boundary` |

### Key Mechanism of Rung 3 (Casini–Huerta–Rosabal Electric Center)

On an arbitrary finite oriented graph `LatticeGraph V E` partitioned into interior $R$ (`inR : Fin V → Bool`) and exterior $\bar{R}$, we prove both discrete divergence theorems:
- **$U(1)$ (`gauss_law_region_sum_eq_boundary_flux`)**: local Gauss's law $\nabla_v \cdot E = q_v$ ($\forall v \in R$) forces interior links to cancel identically, giving $Q_R = \sum_{v \in R} q_v = \sum_{e \in \partial R} \mathrm{sign}_{\partial R}(e)\, E_e = \Phi_{\partial R}$ (and on a closed graph, $\sum_v q_v = 0$ and $Q_R = -Q_{\bar{R}}$, `u1_closed_graph_total_charge_zero`).
- **$\mathbb{Z}_2$ (`gauss_law_region_parity_eq_boundary_flux`)**: local star parity equals vertex charge ($\forall v \in R$), forcing $P_R = \bigoplus_{v \in R} q_v = \bigoplus_{e \in \partial R} l_e = \Phi_{\partial R}^{(2)}$ (and $\bigoplus_v q_v = \mathrm{false}$ on a closed graph, `z2_closed_graph_total_parity_false`).

In the electric-center decomposition (**Casini–Huerta–Rosabal**, *Phys. Rev. D* **89**, 085012, 2014), the boundary electric fluxes $\{E_e : e \in \partial R\}$ live in the center $\mathcal{Z}(\mathcal{A}_R) = \mathcal{Z}(\mathcal{A}_{\bar{R}}) \subseteq \mathcal{A}_{\bar{R}}$. Consequently, on `U1GaugeSubspace V E dInt dExt`, **every** function $f(Q_R)$ of interior charge—including every power $Q_R^k$ ($k \ge 1$) and every spectral indicator $\mathbf{1}[Q_R = q_0]$—factors identically into the exterior algebra (`u1_gauss_charge_op_factors_to_boundary`):
$$f(Q_R) \;=\; I_{d_{\mathrm{int}}} \otimes \operatorname{diag}\!\big(f \circ \Phi_{\partial R}\big).$$
Hence **even arbitrary charge-transporting Wilson-line unitaries $W$ on $\mathcal{H}_{\mathrm{phys}}$** obey the exact data-processing chain (`rung3_local_gauss_tv_data_processing_bound`):
$$\sum_q \big|p'(Q_R = q) - p(Q_R = q)\big| \;\le\; \sum_{\mathbf{e}} \big|p'(\mathbf{E}_{\partial R} = \mathbf{e}) - p(\mathbf{E}_{\partial R} = \mathbf{e})\big| \;\le\; \sum_x \big|\sigma'_{x,x} - \sigma_{x,x}\big|,$$
shutting down both Rung 1's $\mathbb{Z}_2$ parity flip and Rung 2's $U(1)$ variance embezzlement whenever the exterior/boundary marginal is restored. We also instantiate this on a concrete 2-site, 2-link boundary cut (`twoLinkU1Subspace`, `wilson_line_disturbs_boundary_flux`) showing an explicit Wilson-line transport unitary that preserves Gauss's law everywhere, shifts $\langle Q_R \rangle : 0 \to 1$, and forces exterior $L_1$ disturbance $= 2 > 0$.

---

## 3. 3+1D Baryonic Rest Mass, Surface Landauer Cooling, Schwarzschild Staircase, & de Sitter Ceiling

Over any `LinearOrderedCommRing R`, combining spatial geometry, relativistic lightcone causality ($R_{\mathrm{ball}} T \le c T_{\mathrm{phys}}$), 2D boundary Landauer cooling, and nonzero baryonic rest mass ($m_B > 0$) yields a strict three-tier polynomial exponent staircase plus a hard cosmological ceiling:

1. **Tier 1 — 3D Lightcone Packing Cubic Tax (`lightcone_packing_cubic_tax`)**:
   From 3D volume packing $n \le \kappa_3 R_{\mathrm{ball}}^3$ and $R_{\mathrm{ball}} T \le c T_{\mathrm{phys}}$,
   $$n T^3 \;\le\; \kappa_3 c^3 T_{\mathrm{phys}}^3 \qquad \bigl(T_{\mathrm{phys}} = \Omega(n^{1/3} T)\bigr).$$
2. **Tier 2 — 2D Surface Landauer Cooling Quadratic Tax (`landauer_surface_cooling_quadratic_tax`)**:
   From 2D boundary entropy exhaust $\varepsilon_L n \le \phi_{\max} R_{\mathrm{ball}}^2$ and $R_{\mathrm{ball}} T \le c T_{\mathrm{phys}}$,
   $$\varepsilon_L n T^2 \;\le\; \phi_{\max} c^2 T_{\mathrm{phys}}^2 \qquad \bigl(T_{\mathrm{phys}} = \Omega(\sqrt{n}\, T)\bigr).$$
3. **Tier 3 — Schwarzschild / Thorne Hoop Horizon Linear Tax (`schwarzschild_hoop_linear_tax`)**:
   From nonzero baryonic rest mass $M \ge m_B n$ and no black-hole horizon collapse $2 G M < c^2 R_{\mathrm{ball}}$,
   $$2 G m_B n T \;<\; c^3 T_{\mathrm{phys}} \qquad \bigl(T_{\mathrm{phys}} = \Omega(n T)\bigr).$$
4. **Strict Exponent Staircase Dominance (`baryonic_exponent_staircase_dominance`)**:
   Above explicit algebraic thresholds—$\phi_{\max}^3 < \varepsilon_L^3 \kappa_3^2 n$ for Tier 2 over Tier 1, and $\varepsilon_L c^4 < 4 \phi_{\max} G^2 m_B^2 n$ for Tier 3 over Tier 2—the cleared lower-bound scales satisfy strict polynomial dominance ($\Omega(n^{1/3} T) < \Omega(n^{1/2} T) < \Omega(n T)$), and any computer obeying the Schwarzschild horizon bound above threshold strictly satisfies $\varepsilon_L n T^2 < \phi_{\max} c^2 T_{\mathrm{phys}}^2$.
5. **Finite de Sitter Cosmological Qubit Ceiling (`desitter_finite_qubit_ceiling`, `no_unbounded_baryonic_qubits_in_desitter`)**:
   Confining a baryonic computer inside a finite de Sitter cosmological horizon ($R_{\mathrm{ball}} \le R_{\mathrm{dS}}$) without gravitational collapse ($2 G M < c^2 R_{\mathrm{ball}}$) imposes a hard finite ceiling on total qubit count:
   $$2 G m_B n \;<\; c^2 R_{\mathrm{dS}}, \qquad \text{and when } \Lambda R_{\mathrm{dS}}^2 = 3,\quad 4 \Lambda G^2 m_B^2 n^2 \;<\; 3 c^4.$$

---

## 4. Provenance & Scope Notes

- **Fully mechanized in Lean 4 (`0` `sorryAx`, `0` `Classical.choice`, `0` `Lean.ofReduceBool`)**:
  All 48 audited theorems in `lean/PvPCore/BaryonicPhysicsBounds.lean`—including the exact $m$-qubit local 1-qubit depolarizing Pauli Parseval theorem and $D_C$-cancellation bound, pure-to-mixed convexity pullback, logarithm-free closed-box noisy `BQCL` depth collapse $T < B(s+4)$, open-pump geometric/episodic recurrences and 3+1D area-law comparison, all three rungs of the global-vs-local Gauss-law rigidity hierarchy (both $U(1)$ and $\mathbb{Z}_2$ on arbitrary finite graphs), the quantitative $L_1$/TV data-processing chain, the concrete 2-link Wilson-line disturbance and 5-vertex plaquette/dipole escapes, and all four 3+1D relativistic/Schwarzschild/de Sitter bounds.
- **External analytic / physical hypotheses clearly delimited**:
  - In Part 1B, the single-step von Neumann MLSI inequality $N(\mathcal{E}_\eta^{\otimes m}(\rho)) \le (1-\eta)^2 N(\rho)$ for qubits ($d=2$) is cited from Beigi–Datta–Rouzé (`CMP 2020`) and enters as the recurrence hypothesis `hStep` of `open_pump_negentropy_ceiling` (whereas Part 1A's Frobenius Pauli contraction is proved from first principles without any external analytic hypothesis).
  - In Part 2C, the quantitative chain proves $L_1(Q_R) \le L_1(\mathbf{E}_{\partial R}) \le \|\mathrm{diag}(\sigma' - \sigma)\|_1$ constructively over any ordered ring; linking $\|\mathrm{diag}(\sigma' - \sigma)\|_1 \le 2 D_{\mathrm{tr}}(\rho'|_{\mathcal{A}_{\bar{R}}}, \rho|_{\mathcal{A}_{\bar{R}}})$ follows standard trace-norm pinching monotonicity over $\mathbb{C}$.
  - In Part 3, the physical postulates (3D packing density, 2D surface cooling flux, lightcone causality, Schwarzschild hoop bound, de Sitter horizon containment) enter as explicit algebraic hypotheses over any `LinearOrderedCommRing R`, isolating the exact deductive consequences without hidden real-analysis assumptions.
