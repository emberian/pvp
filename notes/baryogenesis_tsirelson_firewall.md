# Baryogenesis No-Go, `SM15 → SM16` ($\nu_R$) Anomaly Cancellation, & the Tsirelson–van Dam Nonlocality Firewall

Companion Lean 4 formalization: `lean/PvPCore/BaryogenesisTsirelsonFirewall.lean` (`92` public theorems, theorems audited in `PvPCore/AxiomAudit.lean`, `Classical.choice`-free, zero `sorryAx`, zero `Lean.ofReduceBool`).

---

## 1. Baryogenesis vs. Rung-3 Local Gauss Locking, Sakharov Unitarity/$CPT$ Cancellation, & Nanopoulos–Weinberg Interference

### 1.1 Local Lattice Gauss-Law Exclusion (`btf_local_gauss_forbids_net_charge_and_moment_generation`)

Linking directly to `PvPCore.u1_closed_graph_total_charge_zero`, `PvPCore.z2_closed_graph_total_parity_false`, and `PvPCore.rung3_local_gauss_marginal_catalysis_locks_all_moments` (`PvPCore/BaryonicPhysicsBounds.lean`), we establish a sharp algebraic obstruction separating massive baryonic matter from unbroken local gauge charges:

1. **Closed-Graph Net-Charge Exclusion**: On any finite closed spatial lattice `G : LatticeGraph V E`, every integer charge distribution $q : \mathrm{Fin}\, V \to \mathbb{Z}$ obeying an unbroken local $U(1)$ Gauss law ($\nabla_v \cdot E = q_v$ at every vertex $v$) has identically zero total charge ($\sum_v q_v = 0$) and exact region-complement cancellation ($Q_R = -Q_{\bar{R}}$). Contrapositively (`btf_nonzero_net_baryon_excludes_unbroken_local_gauss`), any nonzero net cosmic baryon asymmetry ($\sum_v B_v > 0$, required for a massive 3D bulk matter sector rather than pure $B = 0$ radiation) **forbids $B$ from being an unbroken local $U(1)$ Gauss-law charge** (and analogously odd net baryon parity forbids any unbroken local $\mathbb{Z}_2$ Gauss law, `btf_local_z2_gauss_forbids_odd_net_parity`).
2. **All-Moments & Distribution Lock**: On any physical local-Gauss subspace `S : U1GaugeSubspace V E dInt dExt`, arbitrary gauge-invariant dynamics $W$ (including charge-transporting Wilson lines crossing $\partial R$) that restore exterior/boundary marginal diagonals freeze **every** observable $\langle f(Q_R) \rangle$, **every** integer moment $\langle Q_R^k \rangle$, and **every** charge-eigenvalue probability $p(Q_R = q_0)$. Escaping Rung 3 requires baryon number $B$ to be **ungauged / anomalous** (violated by $S U(2)_L$ sphalerons, Section 2) rather than locked to a boundary electric center $\Phi_{\partial R}$.

### 1.2 Toussaint–Treiman–Wilczek–Zee Doubly-Stochastic Unitarity & Sakharov's Three Conditions

Over any commutative ring `CommRingOps R` and complex extension `ComplexPair R`, let $P_{i \to f} := |S_{f, i}|^2$ (`btf_transProb S i f`) be the scattering transition probability matrix of a unitary $S$-matrix (`IsUnitaryMat S`), and let `conjState : Fin n → Fin n` be any $CPT$ particle–antiparticle involution (`conjState (conjState i) = i`) with $CPT$-odd baryon number $B(\bar{i}) = -B(i)$ (`btf_cpt_odd_total_charge_zero`: $2 \sum_i B(i) = 0$).

1. **Doubly-Stochastic Unitarity (`btf_unitary_transProb_doubly_stochastic`)**:
   - $S^\dagger S = I_n \implies \forall i, \sum_f P_{i \to f} = 1$ (`btf_unitary_transProb_col_sum`).
   - $S S^\dagger = I_n \implies \forall f, \sum_i P_{i \to f} = 1$ (`btf_unitary_transProb_row_sum`).
2. **Unitarity Alone Kills Max-Entropy & Energy-Shell Equilibrium Baryogenesis (`btf_unitarity_alone_kills_maxent_baryogenesis`, `btf_unitarity_doubly_stochastic_zero_baryogenesis`)**:
   **Without assuming $CP$-invariance ($P_{i \to f} \neq P_{\bar{i} \to \bar{f}}$ allowed) or $B$-conservation**, row-sum unitarity alone yields
   $$2 \sum_{i, f} P_{i \to f} B(f) \;=\; 2 \sum_f B(f) \Big(\sum_i P_{i \to f}\Big) \;=\; 2 \sum_f B(f) \;=\; 0,$$
   and $\sum_{i, f} P_{i \to f} (B(f) - B(i)) = 0$ identically. On energy-conserving shells ($w(i) P_{i \to f} = w(f) P_{i \to f}$) with $CPT$-equal masses ($w(\bar{i}) = w(i)$), both $\sum_{i,f} w(i) P_{i \to f}(B(f) - B(i)) = 0$ and $2 \sum_{i,f} w(i) P_{i \to f} B(f) = 0$ hold identically.
3. **Sakharov's Three Algebraic Necessary Conditions + Non-Vacuity Witness**:
   - **Condition 1 ($B$-violation, `btf_sakharov1_b_conservation_kills_baryogenesis`)**: $\forall i\, f,\; P_{i \to f}(B(f) - B(i)) = 0 \implies \langle \Delta B \rangle = 0$ for all ensembles $w$.
   - **Condition 2 ($CP$-violation, `btf_sakharov2_cp_invariance_kills_baryogenesis`)**: $P_{i \to f} = P_{\bar{i} \to \bar{f}}$ with $w(\bar{i}) = w(i)$ forces $2\langle \Delta B \rangle = 0$ **even far from equilibrium** (no energy-shell balance or double stochasticity needed).
   - **Condition 3 (Out-of-Equilibrium Entropy Export, `btf_stochastic_cpt_implies_doubly_stochastic`, `btf_cpt_reciprocity_boltzmann_zero_baryogenesis`, `btf_cpt_boltzmann_equilibrium_zero_baryogenesis`)**: Even without complex amplitudes, any outgoing-stochastic kernel ($\sum_f P_{i \to f} = 1$) satisfying $CPT$ reciprocity ($P_{i \to f} = P_{\bar{f} \to \bar{i}}$) is **automatically doubly stochastic** ($\sum_i P_{i \to f} = \sum_i P_{\bar{f} \to \bar{i}} = \sum_j P_{\bar{f} \to j} = 1$), annihilating net baryon generation on thermal Boltzmann energy shells ($w(i) P_{i \to f} = w(\bar{f}) P_{\bar{f} \to \bar{i}}$). Non-unital departure from equilibrium ($w(i) \neq w(f)$) is algebraically mandatory for $\langle \Delta B \rangle \neq 0$.
   - **Concrete 6-State Witness (`btf_sakharov_out_of_equilibrium_witness`)**: On states $(X, \bar{X}, f_1, \bar{f}_1, f_2, \bar{f}_2)$ with $B(f_1) = +1$, $B(\bar{f}_1) = -1$, and $B = 0$ otherwise, we construct the parametric doubly-stochastic $CPT$-reciprocal transition matrix `btf_sakharovP6 p q` (whose `f1 → f2` entry $p - q$ is the Weinberg / Kolb–Wolfram on-shell $2 \to 2$ scattering subtraction mandated by unitarity + $CPT$). It yields $\langle \Delta B \rangle = 0$ in uniform equilibrium $w_{\mathrm{eq}} = (1,1,1,1,1,1)$, yet produces exact net baryon asymmetry $\langle \Delta B \rangle = p - q \neq 0$ under out-of-equilibrium $CP$-symmetric heavy-boson decay $w_{\mathrm{neq}} = (1,1,0,0,0,0)$.

### 1.3 Nanopoulos–Weinberg (`1979`) Quantum Interference Law

Modeling a transition amplitude $\mathcal{A}_{i \to f} = \sum_a g_a A_a$ and its $CP$-conjugate amplitude $\mathcal{A}_{\bar{i} \to \bar{f}} = \sum_a \bar{g}_a A_a$ over `ComplexPair R`:
- **Tree-Level / Single-Path Vanishing (`btf_tree_level_cp_asymmetry_zero`)**: $|g A|^2 - |\bar{g} A|^2 = 0$ identically.
- **Exact Two-Path Interference Identity (`btf_two_path_cp_asymmetry_interference_law`)**:
  $$|g_1 A_1 + g_2 A_2|^2 \;-\; |\bar{g}_1 A_1 + \bar{g}_2 A_2|^2 \;=\; -4 \cdot \operatorname{Im}(g_1 \bar{g}_2) \cdot \operatorname{Im}(A_1 \bar{A}_2).$$
- **General $K$-Path Extension (`btf_multi_path_cp_asymmetry_interference_law`)**:
  $$\Big|\sum_{a} g_a A_a\Big|^2 - \Big|\sum_{a} \bar{g}_a A_a\Big|^2 \;=\; -2 \sum_{a, b} \operatorname{Im}(g_a \bar{g}_b) \cdot \operatorname{Im}(A_a \bar{A}_b).$$
- **Dual Phase Requirement (`btf_two_path_cp_asymmetry_requires_both_phases`)**: Over any `LinearOrderedCommRing`, nonzero two-path $CP$ asymmetry requires **both** a complex relative coupling phase ($\operatorname{Im}(g_1 \bar{g}_2) \neq 0$) **and** a nontrivial absorptive quantum loop phase ($\operatorname{Im}(A_1 \bar{A}_2) \neq 0$), witnessed over `Int` by `btf_two_path_cp_asymmetry_witness` ($g_1 = A_1 = 1, g_2 = A_2 = i \implies \Delta = -4$).

---

## 2. Standard Model Chiral Anomaly Table: `SM15` vs. `SM16` ($\nu_R^c$) & Cubic Anomaly Cancellation

Encoding one generation of left-handed Weyl multiplets (`BtfWeylMultiplet`) with cleared integer charges $Y_6 := 6 Y$, $B_3 := 3 B$, $L_3 := 3 L$, $(B - L)_3 := B_3 - L_3$, $(B + L)_3 := B_3 + L_3$:

| Multiplet | $S U(3)_c \times S U(2)_L$ | Mult | $Y_6$ | $(B-L)_3$ | $(B+L)_3$ |
|:---|:---|:---:|:---:|:---:|:---:|
| $Q_L$ | $(\mathbf{3}, \mathbf{2})$ | $6$ | $+1$ | $+1$ | $+1$ |
| $u_R^c$ | $(\bar{\mathbf{3}}, \mathbf{1})$ | $3$ | $-4$ | $-1$ | $-1$ |
| $d_R^c$ | $(\bar{\mathbf{3}}, \mathbf{1})$ | $3$ | $+2$ | $-1$ | $-1$ |
| $L_L$ | $(\mathbf{1}, \mathbf{2})$ | $2$ | $-3$ | $-3$ | $+3$ |
| $e_R^c$ | $(\mathbf{1}, \mathbf{1})$ | $1$ | $+6$ | $+3$ | $-3$ |
| **$\nu_R^c$ (16th)** | $(\mathbf{1}, \mathbf{1})$ | $1$ | $0$ | $+3$ | $-3$ |

Kernel-verified anomaly audit (`btf_sm15_all_hypercharge_anomalies_vanish`, `btf_sm15_su3_cubic_witten_and_mixed_y_bl_free`, `btf_sm_b_plus_l_su2_sphaleron_anomaly`, `btf_sm15_bl_grav_and_cubic_anomalous`, `btf_sm16_nuR_cancels_all_anomalies`):

| Anomaly Trace | `SM15` (15 Weyl) | `SM16 = SM15 + ν_R^c` (16 Weyl) | Physical Role |
|:---|:---:|:---:|:---|
| $S U(3)_c^3$ & Witten $S U(2)_L$ doublets | $0$ & $4$ (even) | $0$ & $4$ (even) | Vectorlike QCD; no global $S U(2)_L$ anomaly |
| $S U(3)_c^2 U(1)_Y$, $S U(2)_L^2 U(1)_Y$, $\mathrm{Grav}^2 U(1)_Y$, $U(1)_Y^3$ | $0, 0, 0, 0$ | $0, 0, 0, 0$ | Hypercharge $Y$ is an exact anomaly-free local gauge symmetry |
| $S U(2)_L^2 U(1)_{B+L}$ | **$+12 \neq 0$** | **$+12 \neq 0$** | Electroweak sphalerons violate $B+L$ (evading Rung-3 Gauss lock on $B$) |
| $S U(3)_c^2 U(1)_{B-L}$, $S U(2)_L^2 U(1)_{B-L}$ | $0, 0$ | $0, 0$ | Sphalerons conserve $B - L$ identically |
| $U(1)_Y^2 U(1)_{B-L}$, $U(1)_Y U(1)_{B-L}^2$ | $0, 0$ | $0, 0$ | Mixed $Y$–$(B-L)$ triangles cancel identically |
| $\mathrm{Grav}^2 U(1)_{B-L}$ | **$-3 \neq 0$** | **$0$** | Fails in `SM15`; cancelled uniquely by $\nu_R^c$ |
| $U(1)_{B-L}^3$ | **$-27 \neq 0$** | **$0$** | Exact cubic cancellation $(-27) + 3^3 = 0$ |

**Exact Singlet Uniqueness (`btf_int_cube_eq_27_iff`, `btf_unique_singlet_completing_sm16`)**:
Appending any single $S U(3)_c \times S U(2)_L \times U(1)_Y$-neutral left-handed Weyl singlet with arbitrary integer charge $(B-L)_3 = q \in \mathbb{Z}$ to `SM15` yields $\mathrm{Grav}^2 U(1)_{B-L} = -3 + q$ and $U(1)_{B-L}^3 = -27 + q^3$. Using the constructive factorization $4(q^2 + 3q + 9) = (2q + 3)^2 + 27 > 0$, we prove
$$-3 + q = 0 \;\Longleftrightarrow\; q = 3 \;\Longleftrightarrow\; -27 + q^3 = 0.$$
Thus a single right-handed neutrino $\nu_R^c$ ($(B-L)_3 = +3$, i.e. $B - L = -1$ for $\nu_R$, completing the $S O(10)$ spinor $\mathbf{16}$) is the **unique** sterile singlet solving either anomaly equation—simultaneously canceling all eight gauge/gravitational anomalies and supplying the heavy Majorana $\nu_R$ sector for out-of-equilibrium leptogenesis converted into net $B > 0$ via $S U(2)_L$ sphalerons.

---

## 3. The 4-Level Nonlocality Stratification & Holographic Firewall

### 3.1 Landau's Identity & Tsirelson's $2\sqrt{2}$ Sum-of-Squares Decomposition

For symmetric involutions $A_0, A_1, B_0, B_1 \in \mathrm{Mat}_n(R)$ ($A_i^\top = A_i$, $B_j^\top = B_j$, $A_i^2 = B_j^2 = I_n$) obeying microcausality $[A_i, B_j] = 0$, define $C := A_0 B_0 + A_0 B_1 + A_1 B_0 - A_1 B_1$:

1. **Landau's Exact Operator Identity (`btf_landau_chsh_sq_identity`)**: Over any `CommRingOps R`,
   $$C^2 \;=\; 4 I_n \;-\; (A_0 A_1 - A_1 A_0)(B_0 B_1 - B_1 B_0).$$
   Whenever either Alice's observables commute ($[A_0, A_1] = 0$) or Bob's commute ($[B_0, B_1] = 0$), $C^2 = 4 I_n$, so Cauchy–Schwarz gives $\langle \psi, C \psi \rangle^2 \le 4 \|\psi\|^4$ (`btf_classical_commuting_chsh_le_two`).
2. **Tsirelson's Exact Sum-of-Squares Identity (`btf_tsirelson_sum_of_squares`, `btf_tsirelson_sum_of_squares_neg`)**: Over any `CommRingOps R` with $s_2^2 = 2$ and $2 \cdot \mathrm{inv}_2 = 1$, setting $S_0 := A_0 - s_2 \mathrm{inv}_2 (B_0 + B_1)$ and $S_1 := A_1 - s_2 \mathrm{inv}_2 (B_0 - B_1)$ (and $S_0^-, S_1^-$ with $+$) gives
   $$S_0^\top S_0 + S_1^\top S_1 \;=\; 4 I_n - s_2 C, \qquad (S_0^-)^\top S_0^- + (S_1^-)^\top S_1^- \;=\; 4 I_n + s_2 C.$$
   Over any `LinearOrderedCommRing` with $s_2 > 0$, this implies (`btf_tsirelson_quadratic_bound`):
   $$4\|\psi\|^2 - s_2 \langle \psi, C \psi \rangle = \|S_0 \psi\|^2 + \|S_1 \psi\|^2 \ge 0, \qquad \langle \psi, C \psi \rangle \le 2 s_2 \|\psi\|^2, \qquad \langle \psi, C \psi \rangle^2 \le 8 \|\psi\|^4.$$
3. **Concrete $4 \times 4$ Two-Qubit Bell-Pair Saturation (`btf_tsirelson_bell_pair_saturation`)**: Over `DyadicQ = Z[1/sqrt(2)]`, with $A_0 = Z \otimes I$, $A_1 = X \otimes I$, $B_0 = I \otimes \frac{Z+X}{\sqrt{2}}$, $B_1 = I \otimes \frac{Z-X}{\sqrt{2}}$, and $|\Phi^+\rangle = \frac{1}{\sqrt{2}}(|00\rangle + |11\rangle)$, we prove $S_0 |\Phi^+\rangle = 0$, $S_1 |\Phi^+\rangle = 0$, $\|\Phi^+\|^2 = 1$, and
   $$2 \;<\; \langle \Phi^+, C \Phi^+ \rangle \;=\; 2\sqrt{2} \;<\; 4.$$

### 3.2 Popescu–Rohrlich (`PR-Box`) No-Signaling vs. van Dam's 1-Bit Holographic Collapse

For the Popescu–Rohrlich correlation box $2 P_{\mathrm{PR}}(a, b \mid x, y) := \mathbf{1}[a \oplus b = x \wedge y]$:
- **Exact No-Signaling & `CHSH = 4` (`btf_prbox_exact_nosignaling`, `btf_prbox_n_tuple_exact_nosignaling`)**: Single-box marginals equal $1/2$ identically independent of the partner's input, $N$-box marginals are strictly uniform $2^{-N}$ (unique partner completion $b_j = a_j \oplus (x_j \wedge y_j)$), and $2\,\mathrm{CHSH}_{\mathrm{PR}} = 8$ ($\mathrm{CHSH}_{\mathrm{PR}} = 4$).
- **van Dam's (`2005`) 1-Bit Exact `IP_2` & Universal Collapse (`btf_vandam_prbox_1bit_ip2_exact`, `btf_vandam_prbox_1bit_universal_boolean_eval`)**: Transmitting a **single classical bit** $m = \bigoplus_{j=1}^N a_j$ lets Bob output $m \oplus \bigoplus_j b_j = \bigoplus_j (x_j \wedge y_j) = \mathrm{IP}_2(x, y)$ with 100% certainty on every valid $N$-box outcome tuple—and via one-hot truth-table encoding, evaluates **every** distributed Boolean function $F(x, y)$ in $1$ bit.
- **Constructive Classical & Quantum Entanglement-Assisted Lower Bounds (`btf_ip2_classical_1way_needs_N_bits`, `btf_quantum_entanglement_assisted_channel_capacity_le_dM_sq`, `btf_oneway_quantum_ip2_requires_half_N_qubits`, `btf_ip2_walsh_orthogonality`, `btf_vandam_prbox_1bit_ip2_collapse`)**:
  1. **Classical 1-Way Exact `IP_2`**: Evaluating on unit vectors $e_j$ forces `msg` to be injective on $\{0,1\}^N$, hence $2^N \le 2^c \implies c \ge N$ bits.
  2. **Quantum Entanglement-Assisted Superdense-Coding Bound (Elementary Operator Cauchy–Schwarz, Zero Spectral Theorem / Zero Logs)**: For any message Hilbert dimension $d_M = 2^q$, arbitrary pre-shared entanglement of **any** dimension $d_B$ with no-signaling reduced state $\mathrm{Tr}_M(\rho_x) = \rho_B$, and any POVM $\sum_x \Pi_x = I_{d_M d_B}$, operator Cauchy–Schwarz yields
     $$\sum_{x=1}^K \operatorname{Tr}(\Pi_x \rho_x) \;\le\; d_M^2 \operatorname{Tr}(\rho_B).$$
     With $\mathrm{Tr}(\rho_B) = 1$, exact decoding of $K = 2^N$ messages (recovered from coherent `IP_2` via exact Walsh–Hadamard kickback `btf_ip2_walsh_orthogonality`) forces $2^N \le 2^{2q} \implies q \ge \lceil N/2 \rceil$ qubits.

### 3.3 The 4-Level Nonlocality Stratification

| Level | Regime | Correlation / Algebraic Law | Communication & Holographic Consequence |
|:---|:---|:---|:---|
| **1. Commuting / Local** | $[A_0, A_1] = 0$ or $[B_0, B_1] = 0$ | $C^2 = 4 I_n \implies |\langle C \rangle| \le 2$ (`btf_classical_commuting_chsh_le_two`) | `IP_2` requires $c \ge N$ classical bits (`btf_ip2_classical_1way_needs_N_bits`); no `QNC^0` Bell holonomy |
| **2. Local Gauss Electric Center** | Rung-3 $\nabla_v \cdot E = q_v$ | $f(Q_R) = I_{\mathrm{int}} \otimes f(\Phi_{\partial R})$ (`btf_local_gauss_forbids_net_charge_and_moment_generation`) | Closed-graph $\sum q_v = 0$; boundary flux locks all interior charge moments |
| **3. Quantum / Tsirelson Goldilocks** | Non-commuting $[A_0, A_1] \neq 0 \neq [B_0, B_1]$ | $S_0^\top S_0 + S_1^\top S_1 = 4 I_n - \sqrt{2}\,C \implies |\langle C \rangle| \le 2\sqrt{2}$ (`btf_tsirelson_quadratic_bound`, `btf_tsirelson_bell_pair_saturation`) | Supports `QNC^0` Bell holonomy & 2x superdense coding, yet `IP_2` still requires $q \ge N/2$ qubits (`btf_oneway_quantum_ip2_requires_half_N_qubits`), preserving the $O(R^2)$ holographic causal boundary |
| **4. Super-Quantum `PR-Box`** | Exact no-signaling, $a \oplus b = x \wedge y$ | $\mathrm{CHSH} = 4 > 2\sqrt{2}$ (`btf_prbox_exact_nosignaling`) | Collapses $N$-bit `IP_2` & all distributed Boolean functions to **$1$ bit** (`btf_vandam_prbox_1bit_ip2_exact`, `btf_vandam_prbox_1bit_ip2_collapse`), shattering any fixed $O(R^2)$ holographic boundary ($q \le 3$ broken for all $N \ge 7$) |
