# Quantum State Description Complexity (`StateKt` / `GapH`), `EFI` / `1-PRS` Equivalence Core, Kretschmer's `CAPP` Schism, and Aaronson–Kuperberg Oracle `Kt` Conservation

Companion Lean 4.36.0 formalizations:
- **Constructive Zero-Dependency Core**: `lean/PvPCore/QuantumKolmogorovEFI.lean` (`1,768` lines, `38` kernel-audited flagship theorems in `lean/PvPCore/AxiomAudit.lean`, `100%` `Classical.choice`-free: `[propext, Quot.sound]` only, `0` `sorryAx`).
- **Dual-Layer `Cslib.Kolmogorov` & `Mathlib` Bridge**: `lean-bridge/PvPBridge/KolmogorovEFIBridge.lean` (`513` lines, `12` kernel-audited flagship theorems in `lean-bridge/PvPBridge/BridgeAudit.lean`, `0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` custom axioms).

---

## 1. Quantum State Description Complexity (`StateKt`) and Smoothed `GapH` (`arXiv:2510.07859`, `2610.18799`)

Classical meta-complexity centers on Levin's time-bounded Kolmogorov complexity $\mathrm{Kt}(x)$ and the gap problem `GapMKtP`. Lifting description complexity from bitstrings $x \in \{0, 1\}^n$ to pure $n$-qubit quantum states $|\psi\rangle \in \mathcal{H}_D$ ($D = 2^n$) introduces a fundamental geometric subtlety: exact state synthesis (`StateKt`) is brittle under continuous gate approximations and physical noise, so cryptographically meaningful state complexity (`GapH`, Bostanci–Qian–Spooner–Yuen / Khurana–Tomita `arXiv:2510.07859`, `2610.18799`) separates **short exact** (or high-fidelity) synthesis on `YES` instances from **smoothed fidelity incompressibility** on `NO` instances.

Working constructively over `ComplexPair R` ($R[i] = R \times R$) for any `LinearOrderedCommRing R` (instantiated by $\mathbb{Z}$, $\mathtt{DyadicQ} = \mathbb{Z}[1/\sqrt{2}]$, $\mathtt{ZPhi} = \mathbb{Z}[\varphi]$, $\mathbb{Q}$, and $\mathbb{R}$), `PvPCore/QuantumKolmogorovEFI.lean` establishes the division-free projective Hilbert geometry underlying `StateKt` and `GapH`:

### 1.1 Division-Free Cauchy–Schwarz and Projective Infidelity Triangle Stability

1. **Exact Rank-1 Projector Frobenius Identity (`cFrobNormSq_projKet_sub`, `cFrobNormSq_projKet_sub_unit`)**:
   For the rank-1 complex projector $\Pi_\psi = |\psi\rangle\langle\psi|$ (`cProjKet ψ`) and Frobenius norm squared $\|A\|_F^2 = \sum_{i,j} |A_{i,j}|^2$ (`cFrobNormSq`),
   $$\bigl\||\psi\rangle\langle\psi| - |\varphi\rangle\langle\varphi|\bigr\|_F^2 \;=\; (\|\psi\|^2)^2 + (\|\varphi\|^2)^2 - 2\,|\langle \psi \mid \varphi \rangle|^2.$$
   For unit vectors $\|\psi\|^2 = \|\varphi\|^2 = 1$, this simplifies to the phase-invariant Fuchs–van de Graaf identity
   $$\bigl\||\psi\rangle\langle\psi| - |\varphi\rangle\langle\varphi|\bigr\|_F^2 \;=\; 2\,\bigl(1 - |\langle \psi \mid \varphi \rangle|^2\bigr) \;=\; 2\,d_{\mathrm{tr}}(|\psi\rangle, |\varphi\rangle)^2.$$

2. **General Division-Free Cauchy–Schwarz (`cInner_normSq_le_mul_cNormSq`)**:
   Over any `LinearOrderedCommRing R` without division or square roots, splitting on $\|\psi\|^2 > 0$ vs. $\|\psi\|^2 = 0$ (`cNormSq_eq_zero_iff`) and expanding $\|(\|\psi\|^2)\varphi - \langle\psi\mid\varphi\rangle\psi\|^2 = \|\psi\|^2(\|\psi\|^2\|\varphi\|^2 - |\langle\psi\mid\varphi\rangle|^2) \ge 0$ yields
   $$|\langle u \mid v \rangle|^2 \;\le\; \|u\|^2 \cdot \|v\|^2$$
   with zero `Classical.choice`.

3. **Quadratic Frobenius & Infidelity Triangle Law (`cFrobNormSq_sub_triangle_sq`, `fidelity_loss_triangle_bound`)**:
   From the exact complex Apollonius/parallelogram identity $|z + w|^2 + |z - w|^2 = 2(|z|^2 + |w|^2)$ (`normSq_parallelogram`), $\|A - C\|_F^2 \le 2(\|A - B\|_F^2 + \|B - C\|_F^2)$. Specializing to rank-1 projectors of unit states $u, v, w$ and cancelling $2 > 0$ gives the phase-invariant infidelity triangle inequality:
   $$1 - |\langle u \mid w \rangle|^2 \;\le\; 2\,\Bigl(\bigl(1 - |\langle u \mid v \rangle|^2\bigr) + \bigl(1 - |\langle v \mid w \rangle|^2\bigr)\Bigr).$$

### 1.2 `StateKt`, Smoothed `StateKt`, and `InStateGapH` Disjointness

Given an abstract synthesizer `S : StateSynthesizer P D R` (`P → CState D R`) and description length `descLen : P → Nat`:
- **Exact `StateKt` (`HasStateKtLe descLen S k ψ`)**: $\exists p : P,\; \mathrm{descLen}(p) \le k \;\wedge\; S(p) = \psi$.
- **Squared-Overlap Fidelity (`HasFidelityAtLeast fidMin ψ φ`)**: $\mathrm{fidMin} \le |\langle \psi \mid \varphi \rangle|^2$, symmetric (`HasFidelityAtLeast_symm`), unitarily invariant (`HasFidelityAtLeast_unitary_iff`), reflexive on unit states whenever $\mathrm{fidMin} \le 1$ (`HasFidelityAtLeast_refl_unit`), and impossible on unit states whenever $1 < \mathrm{fidMin}$ (`no_fidelity_gt_one_unit`).
- **Smoothed `StateKt` (`HasSmoothStateKtLe descLen S fidMin k ψ`)**: $\exists p : P,\; \mathrm{descLen}(p) \le k \;\wedge\; |\langle S(p) \mid \psi \rangle|^2 \ge \mathrm{fidMin}$.
- **Triangle Stability (`HasSmoothStateKtLe_stability`)**: If `S` outputs unit states, $\psi$ has $(1 - \varepsilon_1)$-smoothed `StateKt` $\le k$, and $|\langle \psi \mid \varphi \rangle|^2 \ge 1 - \varepsilon_2$, then $\varphi$ has $(1 - 2(\varepsilon_1 + \varepsilon_2))$-smoothed `StateKt` $\le k$.
- **`GapH` Promise Disjointness (`stateGapH_yes_no_disjoint`)**: Defining `InStateGapHYes` ($\|\psi\|^2 = 1 \wedge \mathrm{HasStateKtLe}\;k_{\mathrm{yes}}\;\psi$) and `InStateGapHNo` ($\|\psi\|^2 = 1 \wedge \neg\mathrm{HasSmoothStateKtLe}\;\mathrm{fidMin}\;k_{\mathrm{no}}\;\psi$), whenever $k_{\mathrm{yes}} \le k_{\mathrm{no}}$ and $\mathrm{fidMin} \le 1$, $\mathrm{YES} \cap \mathrm{NO} = \emptyset$.

---

## 2. `EFI` Purification Pairs, Single-Copy `1-PRS`, and the `GapH` Equivalence Core

### 2.1 Bipartite Purifications, Partial Trace Marginals, and `EFIPair`

Using `partialTraceCat` from `PvPCore/WAYCatalytic.lean`, `reducedSysState ψ := partialTraceCat (projKet ψ)` maps any bipartite pure state $\psi \in \mathcal{H}_S \otimes \mathcal{H}_E$ to its reduced system density operator $\rho_S = \mathrm{Tr}_E(|\psi\rangle\langle\psi|)$.
- **Born Duality (`purification_local_measurement_eq_marginal`)**: $\langle \psi \mid (M \otimes I_E) \mid \psi \rangle = \mathrm{Tr}(M \cdot \rho_S)$.
- **Information-Theoretic Obstruction (`efi_requires_restricted_observables`)**: An `EFIPair Obs dS dE R` packages two unit purifications $\psi_0, \psi_1$ whose reduced marginals satisfy $0 < \Delta_{\mathrm{stat}} \le \|\rho_0 - \rho_1\|_F^2$ while every observable $O \in \mathrm{Obs}$ satisfies $|\mathrm{Tr}(O\rho_0) - \mathrm{Tr}(O\rho_1)| \le \varepsilon_{\mathrm{comp}}$. If $\mathrm{Obs}$ contains the optimal Helstrom difference operator $\rho_0 - \rho_1$ itself and $\varepsilon_{\mathrm{comp}} < \Delta_{\mathrm{stat}}$, `efi_requires_restricted_observables` derives `False` because $\mathrm{Tr}((\rho_0 - \rho_1)(\rho_0 - \rho_1)) = \|\rho_0 - \rho_1\|_F^2 \ge \Delta_{\mathrm{stat}}$. Thus `EFI` indistinguishability genuinely requires computational restrictions on $\mathrm{Obs}$.
- **Concrete `DyadicQ` Circuit Witnesses (`dyadic_efi_marginals_and_purity`, `bell_marginal_not_high_fidelity_any_pure_state`, `dyadic_plus_vs_bell_efiPair`)**:
  Evaluating 2-qubit circuits in `PvPCore/Syntax.lean`:
  - `efiProdCircuit = []` prepares $|00\rangle$ with pure marginal $\rho_0 = |0\rangle\langle 0|$ ($\mathrm{Tr}(\rho_0^2) = 1$, rank-1 `StateKt = 0` via `rhoProd0_rank1_stateKt_zero`).
  - `efiPlusProdCircuit = [H₀]` prepares $|+0\rangle$ with pure marginal $\rho_+ = |+\rangle\langle +|$ ($\mathrm{Tr}(\rho_+^2) = 1$).
  - `efiBellCircuit = [H₀, CNOT_{0→1}]` prepares $(|00\rangle + |11\rangle)/\sqrt{2}$ with maximally mixed marginal $\rho_1 = I_2 / 2$ ($\mathrm{Tr}(\rho_1^2) = 1/2$, $\|\rho_0 - \rho_1\|_F^2 = \|\rho_+ - \rho_1\|_F^2 = 1/2$).
  - By `maximally_mixed_pure_state_fidelity`, $\langle \varphi \mid (I_2 / 2) \mid \varphi \rangle = 1/2$ identically for **every** unit state $|\varphi\rangle \in (\mathtt{DyadicQ}[i])^2$, so **no** pure state of any description complexity achieves fidelity $> 1/2$ with $\rho_1$ (`bell_marginal_not_high_fidelity_any_pure_state`).
  - `dyadic_plus_vs_bell_efiPair` inhabits `EFIPair` over `DyadicQ` with $\Delta_{\mathrm{stat}} = 1/2 > 0$ and **exact zero distinguishing error** ($\varepsilon_{\mathrm{comp}} = 0$) against **all** classical computational-basis ($Z$-diagonal) observables $\mathrm{diag}(d_0, d_1)$ (bridged into Mathlib `Matrix (Fin 2) (Fin 2) DyadicQ` in `dyadic_efi_marginals_matrix_bridge`).

### 2.2 Single-Copy `1-PRS` vs. `GapH` Distinguisher Equivalence (`gapH_decider_breaks_1prs`, `secure_1prs_implies_gapH_hardness`)

Let $G : \mathrm{Fin}\;K \to \mathrm{CState}\;D\;R$ be a keyed unit-state family whose states each admit exact synthesis of length $\le k_{\mathrm{yes}}$, and let $H : \mathrm{Fin}\;M \to \mathrm{CState}\;D\;R$ be a reference ensemble with a certified `InStateGapHNo` subset covering fraction $\ge 1 - \delta$. Then any single-copy `GapH` decider `dec`:
1. Accepts $100\%$ of $G$ (`prsAcceptCount dec G = K`),
2. Accepts at most $\delta M$ of $H$ (`prsAcceptCount dec H ≤ δ * M`), and
3. Breaks `1-PRS` security with cross-scaled advantage
   $$M \cdot \mathrm{Acc}(G) - K \cdot \mathrm{Acc}(H) \;\ge\; (1 - \delta)\,K\,M.$$
Contrapositively (`secure_1prs_implies_gapH_hardness`), $\varepsilon_{\mathrm{prs}}$-security of $(G, H)$ against any distinguisher class $\mathcal{D}$ with $\varepsilon_{\mathrm{prs}} < 1 - \delta$ rules out any `GapH` decider in $\mathcal{D}$.

---

## 3. Kretschmer's Schism (`arXiv:2103.09320`): Why `CAPP` / `PP` Breaks Every Bounded-Key `PRS` While `PromiseBQP` and Classical `NP` Queries Fail

William Kretschmer (`arXiv:2103.09320`) constructed a quantum oracle relative to which **`P = NP`** (hence `PromiseBPP` collapses and no classical one-way functions exist), yet **single-copy pseudorandom quantum states (`1-PRS`) exist**. Conversely, **`PP` (`PostBQP` / `CAPP`) unconditionally breaks every bounded-key `PRS`**. Part 3 of `QuantumKolmogorovEFI.lean` formalizes the exact algebraic mechanism of both sides of this schism:

### 3.1 Exact 1-Design Ensemble Mean of the Keyed Overlap Observable

For any keyed unit-state family $G : \mathrm{Fin}\;K \to \mathrm{CState}\;D\;R$, define the summed squared-overlap observable:
$$\mathrm{prsMembershipScore}(G, \varphi) \;:=\; \sum_{k=0}^{K-1} |\langle G_k \mid \varphi \rangle|^2.$$
- **Completeness on `PRS` Keys (`prsMembershipScore_ge_one_on_family`)**: For every $k_0 \in \mathrm{Fin}\;K$, $|\langle G_{k_0} \mid G_{k_0} \rangle|^2 = 1$ and all remaining $K - 1$ norm-squared terms are $\ge 0$, so
  $$1 \;\le\; \mathrm{prsMembershipScore}(G, G_{k_0}).$$
- **Exact Mean $K / D$ on Any Projective 1-Design (`prsMembershipScore_exact_mean_on_1design`)**: Defining `ComplexProj1Design M D R` ($\sum_{m < M} |E_m\rangle\langle E_m| = (M/D) I_D$, strictly weaker than `ComplexProj2Design` via `to1Design` and inhabited in every dimension $D$ by `compBasis1Design D`), swapping the finite sums gives the exact division-free identity:
  $$D \sum_{m=0}^{M-1} \mathrm{prsMembershipScore}(G, E_m) \;=\; K \cdot M \qquad \left(\mathbb{E}_{m \leftarrow \mathrm{Fin}\;M}\!\bigl[\mathrm{prsMembershipScore}(G, E_m)\bigr] = \frac{K}{D}\right).$$

### 3.2 `capp_breaks_bounded_key_prs` vs. `OffPromiseZone` Blindness of `PromiseBQP`

| Oracle / Distinguisher Model | Access to Input State $\|\varphi\rangle$ | Behavior on Bounded-Key `1-PRS` ($2K \le D$, e.g. $\kappa \le n - 1$ key bits) | Formal Theorem in `QuantumKolmogorovEFI.lean` |
|:---|:---|:---|:---|
| **Classical `NP` Query (`BQP` without quantum-input oracle)** | Classical query strings $q \in Q_{\mathrm{cl}}$ only | State-independent queries achieve exact **`0`** `PRS` advantage | `classical_oracle_query_state_blind` |
| **Uniform-Key Swap Test + `PromiseGapOracle` (`PromiseBQP`)** | Physical Swap Test $p(\varphi) = \frac{K + \mathrm{score}(\varphi)}{2K}$ | For all $K \ge 4$ and $\mathrm{score}(\varphi) \le 1$, $p(\varphi) \in \bigl[\frac{1}{2}, \frac{1}{2} + \frac{1}{2K}\bigr] \subset (\frac{1}{3}, \frac{2}{3})$ (**`OffPromiseZone`**); `PromiseGap` guarantee is vacuous | `swapTest_uniform_key_in_offPromiseZone` |
| **`CAPPOracle` (`PP` / `#P` / `PostBQP`)** | Approximates $\mathrm{prsMembershipScore}(G, \varphi)$ within $\varepsilon < 1/4$ | Threshold $4\,\mathrm{est}(\varphi) \ge 3$ accepts **$100\%$** of $G$, satisfies $(3 - 4\varepsilon)\mathrm{Acc}(E) \le 2M$ (and $\mathrm{Acc}(E) \le M/2$ when $4K \le D$), breaking every bounded-key `PRS` in **1 call** | `capp_breaks_bounded_key_prs`, `dyadic_capp_breaks_prs_witness` |

Specifically, `capp_breaks_bounded_key_prs` proves constructively over any decidably-ordered `LinearOrderedCommRing R` that whenever $2K \le D$ and $4\varepsilon < 1$, the 1-call `CAPP` threshold distinguisher `cappPrsDecider O` ($\mathrm{est}(\varphi) \ge 3/4$):
1. Accepts **every** key state $G_{k_0}$ (`prsAcceptCount = K`),
2. Bounds 1-design false positives via Markov's inequality $D(3 - 4\varepsilon)\mathrm{Acc}(E) \le 4KM$, giving $(1 - 4\varepsilon)M \le (3 - 4\varepsilon)\mathrm{Rej}(E)$ and $(1 - 4\varepsilon)KM \le (3 - 4\varepsilon)\,\mathrm{prsScaledAdvantage}$ for $2K \le D$,
3. Rejects **at least half** of any 1-design ($2\,\mathrm{Acc}(E) \le M$, $\mathrm{Acc}(E) \le \mathrm{Rej}(E)$, and $2\,\mathrm{prsScaledAdvantage} \ge KM$) whenever $4K \le D$ (e.g., any $(n - 2)$-bit key $K \le 2^{n-2} = D/4$), and
4. Achieves continuous scaled `CAPP` estimator gap $\ge KM\bigl((D - K) - 2D\varepsilon\bigr)$ (`capp_prs_continuous_scaled_gap`).

---

## 4. Aaronson–Kuperberg Boolean-Oracle Synthesis and Classical Levin `Kt` Conservation

Can an efficient quantum algorithm with query access to a **classical Boolean oracle** $O : \{0, 1\}^q \to \{0, 1\}$ ($Q = 2^q$ table entries) synthesize quantum states of arbitrarily high complexity without encoding that complexity into the classical truth table of $O$ itself? Part 4 of `QuantumKolmogorovEFI.lean` and `PvPBridge/KolmogorovEFIBridge.lean` prove **no**: classical Boolean-oracle synthesis (`synthFromOracle : (Fin Q → Bool) → CState D R`) strictly absorbs state separation into classical Kolmogorov and `GapMKtP` hardness.

### 4.1 Constructive Pigeonhole and Prefix-Free / Plain Incompressibility (`PvPCore`)

1. **Strict Oracle Injectivity & Capacity Bound (`separated_states_require_distinct_oracles`, `separated_states_require_distinct_oracles_fidelity`)**:
   If a target family $\psi : \mathrm{Fin}\;N \to \mathrm{CState}\;D\;R$ is pairwise $(2\varepsilon)$-separated under any relation satisfying the symmetric $2\varepsilon$ triangle law (instantiated constructively by complex $L_1$ distance `StateCloseL1_triangle_two` and phase-invariant projective fidelity `separated_states_require_distinct_oracles_fidelity` at overlap $< 1 - 4\delta$), and $O_{\mathrm{for}} : \mathrm{Fin}\;N \to (\mathrm{Fin}\;Q \to \mathrm{Bool})$ $\varepsilon$-approximates each $\psi_i$, then $O_{\mathrm{for}}$ is **strictly injective** ($O_{\mathrm{for}}(i) = O_{\mathrm{for}}(j) \implies i = j$), forcing $N \le 2^Q$ via constructive finite pigeonhole (`fin_card_le_of_inj` + `Syntax.basisIndex`).
2. **5-Line Constructive Prefix-Free Cylinder Bound (`prefixFree_short_code_card_le`, `aaronson_kuperberg_prefixFree_incompressibility`)**:
   Padding codewords of length $\le L$ with `false` to `Fin L → Bool` (`padBoolListTo`) injects any pairwise prefix-incomparable family `short : Fin C → List Bool` into `Fin L → Bool`, proving $C \le 2^L$ without real/rational Kraft sums. Setting $L = \lfloor \log_2 N \rfloor - 1$ (`natLog2Floor N - 1`), at most $2^{\lfloor \log_2 N \rfloor - 1} \le N / 2$ of the $N$ distinct oracle tables admit prefix-free classical descriptions of length $< \lfloor \log_2 N \rfloor$; hence **at least half** ($N \le 2 \cdot \mathrm{count}$) require prefix-free description length $\ge \lfloor \log_2 N \rfloor$ (and plain description length $\ge \lfloor \log_2 N \rfloor - 1$ via Ladner bijection `bitstringIndex` in `aaronson_kuperberg_plain_incompressibility`).

### 4.2 Turing-Machine Levin `Kt` Conservation and `GapMKtP` Pullback (`PvPBridge`)

In `lean-bridge/PvPBridge/KolmogorovEFIBridge.lean`, we prove two complementary polynomial-time pushforward theorems directly over `CslibFrontier`'s multi-tape Turing machine hierarchy (`Cslib.Kolmogorov.levinKtNat`, `GapMKtP.noSet`, `MKtPAt`):

1. **Sharp Coefficient-`1` Oracle-Table `Kt` Bound (`exists_levinKtNat_le_length_add_clog_of_computableInPolyTime`)**:
   For any `sim : List Bool → List Bool` satisfying `ComputableInPolyTime sim encBits encBits`, there exist a monotone polynomial $p_{\mathrm{Sim}}$ and constant $c$ such that for all $O : \mathrm{List\;Bool}$,
   $$\mathrm{Kt}(\mathrm{sim}(O)) \;\le\; |O| + c + \bigl\lceil \log_2 p_{\mathrm{Sim}}(|O|) \bigr\rceil.$$

2. **Full Levin `Kt` Randomness Conservation Theorem (`exists_levinKtNat_comp_le_of_computableInPolyTime`)**:
   Composing `computableInPolyTime_universalTMRunFor` with `sim` via `ComputableInPolyTime.optionElimWithInput` and applying exponential-step unary padding (`ComputableInPolyTime.exists_computableInO_pad`) on inputs $(m, p)$ encoded with `encPair encUnary encBits` ($|(m, p)| = 2m + 1 + |p|$) yields a single multi-tape Turing machine running in time $T(m, p) = O\bigl(2^{D m} (2m + |p| + 2)^D\bigr)$. Evaluating at an optimal `Kt`-witness $(p, s)$ of $O$ (`exists_length_add_clog_eq_levinKtNat O`, $m = \lceil \log_2 s \rceil$, $|p| + m = \mathrm{Kt}(O)$) yields constants $A = 3D + 2 \ge 1$ and $B$ depending **only on `sim`** (independent of $|O|$!) such that for **every** $O : \mathrm{List\;Bool}$:
   $$\mathrm{Kt}(\mathrm{sim}(O)) \;\le\; A \cdot \mathrm{Kt}(O) + B.$$

3. **`GapMKtP.noSet` Pullback & End-to-End Quantum State Seed Hardness (`gapMKtP_noSet_pullback`, `aaronson_kuperberg_states_force_gapMKtP_hard_oracles`, `aaronson_kuperberg_polytime_seed_gapMKtP_hard`)**:
   - Whenever $\mathrm{sim}(O) \in \mathrm{GapMKtP.noSet}(s_2)$ and $A \cdot s_1(|O|) + B \le s_2(|\mathrm{sim}(O)|)$, the oracle table itself satisfies $O \in \mathrm{GapMKtP.noSet}(s_1)$ ($O \notin \mathrm{MKtPAt}(s_1)$).
   - Bridging `PvPCore.separated_states_require_distinct_oracles` with `Cslib.Kolmogorov.encard_setOf_ecomplexity_le_lt`, any family of $N \ge 2^{k+1}$ pairwise $(2\varepsilon)$-separated quantum states synthesized within $\varepsilon$ from $Q$-bit Boolean oracles forces at least $N + 1 - 2^{k+1} \ge 1$ oracle tables into `GapMKtP.noSet (fun _ => k)` ($k < \mathrm{plainNat}(O_i) \le \mathrm{levinKtNat}(O_i)$); and if any poly-time classical seed expander `sim` generates those oracle tables from classical seeds `seed i`, at least one seed lies in `GapMKtP.noSet (fun _ => s_seed)` whenever $A \cdot s_{\mathrm{seed}} + B \le k$.
