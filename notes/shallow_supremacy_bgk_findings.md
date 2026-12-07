# Unconditional Oracle-Free Shallow Quantum Supremacy (`QNC^0` vs. `NC^0` / `RNC^0`): Bravyi–Gosset–König 2D Hidden Linear Function Separation

Companion artifacts:
- **Constructive Zero-Dependency Lean 4.36.0 Proof**: `lean/PvPCore/ShallowSupremacyBGK.lean` (`3,930` lines, `46` kernel-audited flagship theorems in Pillar 23 of `lean/PvPCore/AxiomAudit.lean`, `100%` `Classical.choice`-free: `[propext, Quot.sound]` or `[propext]`, `0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` warnings).
- **Executable Rust Stabilizer & Constructive `NC^0` Refuter Engine**: `rust/src/bgk_hlf.rs` (`1,295` lines, zero external crates) + `rust/tests/test_bgk_hlf.rs` (`203` lines, `5/5` tests passing in `0.82s` release mode, `0` warnings).

---

## 1. Significance: First Unconditional, Unrelativized, Oracle-Free Separation in `PvPCore`

Prior separations in `PvPCore` separate quantum and classical computation relative to oracles, catalytic/geometric constraints, or cryptographic assumptions. `PvPCore/ShallowSupremacyBGK.lean` establishes `PvPCore`'s first **100% unconditional, unrelativized, oracle-free** separation between constant-depth quantum circuits (`QNC^0`) and constant-depth classical circuits (`NC^0` / `RNC^0`), formalizing Bravyi–Gosset–König (*Science* 2018, "Quantum advantage with shallow circuits") end-to-end from first principles over `ComplexPair DyadicQ` ($\mathbb{Z}[1/\sqrt{2}, i]$) and any `LinearOrderedCommRing R`:

1. **Quantum Upper Bound (`depth6_qnc0_solves_2d_hlf_with_certainty`)**: A single explicit **depth-6, 2D nearest-neighbor Clifford circuit** on an $L \times L$ grid solves **every** 2D-grid-supported Hidden Linear Function (`2D-HLF`) relation instance with **exact probability $1$** (`100%` zero-error certainty).
2. **Classical Lower Bounds (`nc0_cannot_solve_2d_hlf`, `rnc0_fixed_cone_max_three_quarters`, `nc0_average_case_2d_hlf_bound`, `rnc0_mixture_average_case_2d_hlf_bound`)**: For **every** depth $d \in \mathbb{N}$ and **every** arbitrary (non-geometric, unrestricted-wire) fan-in-2 classical Boolean circuit of depth $d$ on $L = 4m + 1$:
   - **Worst-case deterministic (`m ≥ 25 · 2^d + 1`)**: There constructively exists a valid `2D-HLF` instance on which the classical circuit fails while the depth-6 `QNC^0` circuit succeeds with probability $1$.
   - **Shared-randomness fixed-cone `RNC^0` (`m ≥ 25 · K + 1`)**: There exists a fixed 3-quadrant star instance family on which every randomized depth-$d$ circuit with fixed light cones of size $\le K$ wins at most `3/4` of trials.
   - **Average-case arbitrary-mixture `RNC^0` (`m ≥ 50 · 2^d + 1`)**: Even for **arbitrary probability mixtures** over completely different depth-$d$ classical circuit architectures (different wire topologies per random seed!), the weighted success probability over the uniform distribution of $4 m^6$ valid `2D-HLF` instances is at most
     $$\frac{3}{4} + \frac{6 \cdot 2^d}{m} + \frac{3 \cdot 2^d}{4 m^2} \;\le\; \frac{7}{8} \;<\; 1,$$
     converging to $3/4$ as $m \to \infty$, while the single depth-6 `QNC^0` circuit achieves **exact $100\%$** on every instance in the support.

---

## 2. Part 1 — Exact 3-Partite GHZ / Mermin Non-Local Parity Game over `ComplexPair DyadicQ`

Working over `Mat 8 8 (ComplexPair DyadicQ)` with exact complex unitaries (`cHad2_unitary`, `cSdag2_unitary`, `cLocalGHZGate_unitary`, `ghzH0_unitary`, `ghzCnot01_unitary`, `ghzCnot02_unitary`, `ghzMeasureLayer_unitary`):

- **Promise & Winning Relation**:
  $$\mathrm{ValidGHZInput}(x_0, x_1, x_2) :\iff x_0 \oplus x_1 \oplus x_2 = \mathrm{false},$$
  $$\mathrm{WinsGHZ}(x_0, x_1, x_2, z_0, z_1, z_2) :\iff z_0 \oplus z_1 \oplus z_2 = (x_0 \lor x_1 \lor x_2).$$
- **Explicit Depth-3 Quantum Circuit (`ghzPrepState`, `ghzMeasureLayer`, `ghzOutState`)**:
  1. Prepare $|\mathrm{GHZ}_3\rangle = (|000\rangle + |111\rangle)/\sqrt{2}$ via $H_0$, $\mathrm{CNOT}_{0\to 1}$, $\mathrm{CNOT}_{0\to 2}$ (`ghzPrepState_closed_form`, `ghzPrepState_unit`).
  2. Apply the local input-controlled layer $U(x_0) \otimes U(x_1) \otimes U(x_2)$ where $U(\mathrm{false}) = H$ and $U(\mathrm{true}) = H \cdot S^\dagger$ with $S^\dagger = \mathrm{diag}(1, -i)$.
  3. **`ghz_quantum_circuit_wins_every_valid_input_with_certainty`**: For all $4$ valid inputs $(x_0, x_1, x_2)$ and every $3$-bit output $(z_0, z_1, z_2)$ violating `WinsGHZ`, the output amplitude vanishes identically (`0`), and the total Born probability over winning outputs is identically **`1 : DyadicQ`**.
- **Classical Local Ceilings**:
  - **`no_local_classical_strategy_wins_all_ghz`**: For any local functions $f_0, f_1, f_2 : \mathrm{Bool} \to \mathrm{Bool}$, XORing $f_0(x_0) \oplus f_1(x_1) \oplus f_2(x_2)$ across the $4$ valid inputs cancels every $f_k(b)$ twice to yield $\mathrm{false}$, whereas $\mathrm{false} \oplus \mathrm{true} \oplus \mathrm{true} \oplus \mathrm{true} = \mathrm{true}$.
  - **`local_deterministic_strategy_wins_at_most_three`**: Every deterministic local triple $(f_0, f_1, f_2)$ wins at most $3$ of the $4$ valid inputs.
  - **`local_probabilistic_strategy_max_three_quarters`**: Over any `LinearOrderedCommRing R` and any finite nonnegative distribution $w : \mathrm{Fin}\;S \to R$ over local strategies, $4 \sum_s w_s \cdot \mathrm{wins}(s) \le 3 \cdot 4 \sum_s w_s$ (success rate $\le 3/4$).

---

## 3. Part 2 — General $n$-Qubit Hidden Linear Function (`HLF`) Exact `100%` Quantum Solver

For arbitrary $n \in \mathbb{N}$, symmetric binary matrix $A \in \{0,1\}^{n \times n}$ (`HLFInstance n`), and linear vector $b \in \{0,1\}^n$:
- **Kernel & Quadratic Form Mod 4**:
  $$y \in \ker_{\mathbb{F}_2}(A) \iff \forall i,\; \bigoplus_{j < n} (A_{ij} \land y_j) = \mathrm{false},$$
  $$q(y) := \Bigl(2 \sum_{i < j} A_{ij} y_i y_j + \sum_i A_{ii} y_i + 2 \sum_i b_i y_i\Bigr) \bmod 4.$$
- **Polarization & Hidden Linearity (`hlfQuadMod4_xor`, `hlfQuadMod4_even_on_kernel`, `hlfHiddenLinear_xor`)**:
  For every $u, v \in \{0,1\}^n$,
  $$q(u \oplus v) \equiv q(u) + q(v) + 2 \langle u, A v \rangle \pmod 4.$$
  Restricting to $y \in \ker_{\mathbb{F}_2}(A)$ forces $q(y) \equiv 0 \pmod 2$ (`hlfQuadMod4_even_on_kernel`), so $\ell(y) := (q(y) / 2 = 1)$ is an exact $\mathbb{F}_2$-linear functional on $\ker_{\mathbb{F}_2}(A)$: $\ell(u \oplus v) = \ell(u) \oplus \ell(v)$.
- **Exact Amplitude Symmetry & Certainty (`hlf_quantum_symmetry_identity`, `hlf_quantum_zero_on_invalid_output`, `hlf_quantum_wins_with_certainty`)**:
  Defining $|\psi_{\mathrm{HLF}}\rangle := H^{\otimes n} U_q H^{\otimes n} |0^n\rangle$ over `ComplexPair DyadicQ` (where $U_q |x\rangle = i^{q(x)} |x\rangle$ is proved unitary in `diagPhaseOp_unitary` and $H^{\otimes n}$ unitary in `hadLayerN_unitary` via exact $2^n$ Walsh orthogonality `walsh_char_sum_complex`):
  - For every $y \in \ker_{\mathbb{F}_2}(A)$ and every output string $z \in \{0,1\}^n$, substituting $x \mapsto x \oplus y$ in the exact Walsh sum proves
    $$\langle z | \psi_{\mathrm{HLF}} \rangle \;=\; (-1)^{\ell(y) \oplus \langle z, y \rangle}\,\langle z | \psi_{\mathrm{HLF}} \rangle.$$
  - Consequently, whenever $\langle z, y \rangle \neq \ell(y)$, we have $\psi(z) = -\psi(z)$ and hence $\psi(z) = 0$ identically (`hlf_quantum_zero_on_invalid_output`).
  - Summing $|\psi(z)|^2$ over all valid outputs (`SolvesHLF inst z`) equals the full unit norm `1 : DyadicQ` (`hlf_quantum_wins_with_certainty`).

---

## 4. Part 3 — Explicit Depth-6 2D Nearest-Neighbor `QNC^0` Factorization

On the 2D $L \times L$ grid (`Grid2DSite L := Fin L × Fin L`), an instance `inst : HLFInstance (L * L)` is `IsGridSupported L inst` if every off-diagonal $A_{ij} = \mathrm{true}$ connects horizontally or vertically adjacent grid sites (`IsGridNeighbor`).

- **4-Edge-Coloring Partition (`gridColorPartner`, `gridColorPartner_matching`, `gridColorEdge_partition`)**:
  Partition all nearest-neighbor edges of the $L \times L$ grid into $4$ disjoint parallel matchings (`color : Fin 4`): horizontal-even (`0`), horizontal-odd (`1`), vertical-even (`2`), and vertical-odd (`3`). Each color defines a single parallel layer of non-overlapping nearest-neighbor $\mathrm{CZ}$ gates (`gridColorCZLayer`).
- **Exact Depth-6 Operator Identity (`depth6QNC0Mat`, `grid_hlf_factors_depth6_qnc0`, `depth6_qnc0_solves_2d_hlf_with_certainty`)**:
  $$\mathtt{depth6QNC0Mat}(L, \mathrm{inst}) \;=\; H^{\otimes L^2} \cdot \mathrm{CZ}_3 \cdot \mathrm{CZ}_2 \cdot \mathrm{CZ}_1 \cdot \mathrm{CZ}_0 \cdot \Bigl(\bigotimes_v S^{A_{vv}} Z^{b_v}\Bigr) \cdot H^{\otimes L^2} \;=\; H^{\otimes L^2} U_q H^{\otimes L^2}.$$
  Layer depth is strictly $6$ (layer 1: $H^{\otimes L^2}$; layer 2: local $S^{A_{vv}} Z^{b_v}$ — or merged into depth 5 with $H$; layers 3–6: the 4 parallel nearest-neighbor `CZ` matchings; final layer: $H^{\otimes L^2}$), proving `depth6_qnc0_solves_2d_hlf_with_certainty`: **100% exact Born success** on every 2D-grid-supported instance.

---

## 5. Parts 4 & 5 — 3-Quadrant Subdivided-Star Embedding & Constructive `NC^0` / `RNC^0` Lower Bounds

To defeat **arbitrary non-geometric** depth-$d$ fan-in-2 classical circuits (`NC0Grid2DCircuit L d`, whose output light cones satisfy `|cone w| ≤ K = 2^d` by `BoolGateExpr.support_length_le`), we embed the 3-partite GHZ game into `2D-HLF` on a $(4m + 1) \times (4m + 1)$ grid (`starL m := 4 * m + 1`) via a **3-quadrant subdivided star**:

1. **Disjoint Quadrant Boxes & L-Shaped Arms (`star3_arms_disjoint`, `star3HLF_gridSupported`)**:
   - Fix the star center at $c = (2m, 2m)$.
   - Define three disjoint $m \times m$ boxes of even-coordinate leaf sites (`QBox m := Fin m × Fin m`):
     $$Q_0 = \{(2a, 2b)\}, \qquad Q_1 = \{(2a, 2m+2+2b)\}, \qquad Q_2 = \{(2m+2+2a, 2m+2+2b)\}.$$
   - For any leaf triple $(q_0, q_1, q_2) \in (\mathrm{QBox}\;m)^3$, connect each leaf $L_k(q_k)$ to $c$ via an explicit L-shaped nearest-neighbor grid path $\mathrm{Arm}_k(q_k)$ of length $\le 4m$ (`arm0List`, `arm1List`, `arm2List`). The three arms are strictly vertex-disjoint away from $c$ and share zero inter-arm grid edges (`star3_arms_disjoint`).
   - Encode the 3-bit GHZ input $(x_0, x_1, x_2)$ solely on the three leaf diagonal entries $A_{L_k, L_k} = x_k$, with all other diagonals and $b$ set to `false` (`star3HLF`).

2. **Exact Kernel & Hidden Linear Value (`star3Kernel_in_kernel`, `bipartite_kernel_upperEdge_even`, `star3Kernel_hiddenLinear`)**:
   - Because the 2D grid is bipartite with even center $c = (2m, 2m)$, distance parity from $c$ along every arm is $(r + c) \bmod 2$. Setting $y_p = 1$ on even star vertices and $y_p = x_k$ on odd vertices of $\mathrm{Arm}_k$ satisfies $A y = 0 \pmod 2$ at every grid site whenever $x_0 \oplus x_1 \oplus x_2 = \mathrm{false}$ (`star3Kernel_in_kernel`).
   - By our general **Bipartite Kernel Handshaking Lemma** (`bipartite_kernel_upperEdge_even`), orienting every active edge from its odd endpoint proves $\sum_{i < j} A_{ij} y_i y_j \equiv 0 \pmod 2$, so the cross-edge term $2 \sum_{i < j} A_{ij} y_i y_j \equiv 0 \pmod 4$ vanishes identically! Thus
     $$q(y) \equiv x_0 + x_1 + x_2 \pmod 4 \quad\Longrightarrow\quad \ell(y) = x_0 \lor x_1 \lor x_2.$$

3. **Clean Triple Local GHZ Reduction (`clean_triple_local_ghz_decomp`, `clean_triple_wins_at_most_three`)**:
   - Call $(q_0, q_1, q_2)$ **clean** (`isCleanTriple C q0 q1 q2`) for a bounded-light-cone circuit $C$ if:
     1. The center output wire's cone $C.\mathrm{cone}(c)$ avoids all three leaves $\{L_0, L_1, L_2\}$;
     2. For each arm $k \in \{0, 1, 2\}$ and every site $w \in \mathrm{Arm}_k(q_k)$, $C.\mathrm{cone}(w)$ avoids both foreign leaves $\{L_j \mid j \neq k\}$.
   - On any clean triple, every output bit $z_w$ along $\mathrm{Arm}_k$ depends **only** on $x_k$ (and $z_c$ is constant in $(x_0, x_1, x_2)$). Because the kernel inner product $\langle z, y \rangle$ is supported exclusively on $\{c\} \cup \mathrm{Arm}_0 \cup \mathrm{Arm}_1 \cup \mathrm{Arm}_2$, grouping terms by arm yields three **purely local functions** $f_0(x_0), f_1(x_1), f_2(x_2)$ with
     $$\langle z(x_0, x_1, x_2), y(x_0, x_1, x_2) \rangle \;=\; f_0(x_0) \oplus f_1(x_1) \oplus f_2(x_2).$$
   - Immediately, Part 1 (`local_deterministic_strategy_wins_at_most_three`) forces the classical circuit to win at most $3$ of the $4$ valid GHZ inputs on every clean star!

4. **Constructive Bad-Triple Counting (`badTripleCount_le`, `exists_clean_triple_of_large_grid`)**:
   - Across all $m^6$ leaf triples $(q_0, q_1, q_2) \in (\mathrm{QBox}\;m)^3$:
     - Center hits ($3$ terms): each $C.\mathrm{cone}(c)$ has size $\le K$, hitting at most $K$ sites in $Q_k$, contributing $\le 3 K m^4$ bad triples.
     - Cross-arm hits ($6$ ordered pairs $k \neq j$): fixing $q_k$ determines $\mathrm{Arm}_k(q_k)$ of length $\le 4m$, whose union of cones has size $\le 4 m K$, hitting at most $4 m K$ sites in $Q_j$, contributing $\le 6 \cdot (4 K m^5) = 24 K m^5$ bad triples.
   - Total bad triples are strictly bounded by **`24 K m^5 + 3 K m^4`** (`badTripleCount_le`).
   - Whenever $m \ge 25 K + 1$, `star3_threshold_lt` proves $24 K m^5 + 3 K m^4 < m^6$, constructively extracting a clean triple (`exists_clean_triple_of_large_grid`), refuting every depth-$d$ `NC^0` circuit (`nc0_cannot_solve_2d_hlf`), bounding fixed-cone `RNC^0` by $3/4$ (`rnc0_fixed_cone_max_three_quarters`), and bounding arbitrary-mixture `RNC^0` by $7/8$ once $m \ge 50 \cdot 2^d + 1$ (`rnc0_mixture_average_case_2d_hlf_bound`).

---

## 6. Rust Stabilizer Engine & Constructive Refuter Verification (`rust/src/bgk_hlf.rs`)

`rust/src/bgk_hlf.rs` implements a self-contained (zero external crates) word-parallel bit-sliced Aaronson–Gottesman stabilizer tableau (`StabilizerTableau`), exact bit-sliced $\mathbb{F}_2$ Gaussian elimination for `kernel_basis()`, the depth-6 2D nearest-neighbor `QNC^0` sampler (`sample_depth6_qnc0`), exact 3-qubit complex statevector GHZ verification, and constructive refuters for arbitrary non-geometric depth-$d$ `NC^0` circuits (`find_clean_triple_and_refute` and BGK pair-spread `find_noninteracting_rectangle`).

Empirical verification from `cargo test --release --test test_bgk_hlf` (`5 passed; 0 failed` in `0.82s`, `0` warnings):

| Test | Coverage | Result |
|:---|:---|:---|
| `test_ghz_exact_quantum_100pct_vs_classical_three_quarters` | Exact 3-qubit GHZ amplitudes on all 4 valid inputs vs. exhaustive scan of all $4^3 = 64$ local deterministic strategies | `min_win_prob = 1.0`, `max_lose_amp < 1e-12`, classical max = `3/4` |
| `test_stabilizer_cz_matches_h_cnot_h_and_ghz_tableau` | 80-gate random 10-qubit Clifford sequence (`CZ` vs. $H \cdot \mathrm{CNOT} \cdot H$) + `4,000` GHZ stabilizer shots | Identical measurement outcomes & `4,000 / 4,000` (`100.0%`) wins |
| `test_2d_hlf_qnc0_10000_random_instances_l3_to_l12` | **`10,000`** random valid `2D-HLF` instances (`1,000` per $L \in \{3, \dots, 12\}$, up to $144$ qubits) verified against full $\mathbb{F}_2$ kernel basis | **`10,000 / 10,000` (`100.0%`)** satisfied by depth-6 `QNC^0` |
| `test_3quadrant_star_embedding_and_qnc0_exact_satisfaction` | 3-quadrant star embeddings for $m \in \{1, 2, 3\}$ ($L \in \{5, 9, 13\}$, up to $169$ qubits) $\times$ all 4 GHZ inputs $\times$ 25 shots | `300 / 300` (`100.0%`) kernel & hidden-linear satisfaction |
| `test_constructive_nc0_refuter_and_noninteracting_rectangle` | Non-geometric depth-1 ($K=2, m=3$), depth-2 ($K=4, m=5$), depth-3 ($K=8, m=7$) random `NC^0` circuits ($5$ trials each, grids up to $29 \times 29 = 841$ qubits) | `15 / 15` constructively refuted ($\le 3/4$ wins on clean star, exact failing witness where depth-6 `QNC^0` verifies, plus clean non-interacting rectangle) |

---

## 7. Audited Theorem Inventory — `PvPCore/ShallowSupremacyBGK.lean` (`46` Theorems, `100%` `Classical.choice`-Free)

Every theorem in Pillar 23 of `lean/PvPCore/AxiomAudit.lean` passes full `lake build` (`60` jobs) with **`0` `Classical.choice`**, **`0` `sorryAx`**, and **`0` `Lean.ofReduceBool`**:

| Section | Theorems | Statement Summary | Axioms |
|:---|:---|:---|:---|
| **Part 1: GHZ** | `cHad2_unitary`, `cSdag2_unitary`, `cLocalGHZGate_unitary`, `ghzH0_unitary`, `ghzCnot01_unitary`, `ghzCnot02_unitary`, `ghzMeasureLayer_unitary` | Exact unitarity of all 1- and 3-qubit GHZ Clifford gates over `ComplexPair DyadicQ` | `[propext, Quot.sound]` |
| | `ghzPrepState_closed_form`, `ghzPrepState_unit`, `ghz_quantum_circuit_wins_every_valid_input_with_certainty` | Exact $|\mathrm{GHZ}_3\rangle$ closed form, `0` losing amplitude, `100%` exact Born win weight | `[propext, Quot.sound]` |
| | `no_local_classical_strategy_wins_all_ghz`, `local_deterministic_strategy_wins_at_most_three`, `local_probabilistic_strategy_max_three_quarters` | Classical local impossibility, $\le 3/4$ deterministic ceiling, & shared-randomness $\le 3/4$ bound | `[propext]` / `[propext, Quot.sound]` |
| **Part 2: HLF** | `hlfQuadMod4_xor`, `hlfQuadMod4_even_on_kernel`, `hlfHiddenLinear_xor` | Quadratic polarization mod 4, evenness on $\ker_{\mathbb{F}_2}(A)$, & hidden $\mathbb{F}_2$-linearity | `[propext, Quot.sound]` |
| | `walsh_char_sum_complex`, `hadLayerN_unitary`, `diagPhaseOp_unitary`, `hlfQuantumState_unit` | $2^n$ Walsh orthogonality & unitarity of $H^{\otimes n}$ and $U_q$ for all $n$ | `[propext, Quot.sound]` |
| | `hlf_quantum_symmetry_identity`, `hlf_quantum_zero_on_invalid_output`, `hlf_quantum_wins_with_certainty` | Exact amplitude symmetry, `0` weight on invalid strings, & `100%` exact probability for all HLF instances | `[propext, Quot.sound]` |
| **Part 3: 2D `QNC^0`** | `gridColorPartner_matching`, `gridColorEdge_partition` | 4-edge-coloring parallel matching involution & partition of all 2D grid edges | `[propext, Quot.sound]` |
| | `depth6QNC0Mat_unitary`, `grid_hlf_factors_depth6_qnc0`, `depth6_qnc0_solves_2d_hlf_with_certainty` | Exact depth-6 nearest-neighbor Clifford factorization & `100%` certainty on every `2D-HLF` instance | `[propext, Quot.sound]` |
| **Part 4: 3-Star** | `star3_arms_disjoint`, `star3HLF_gridSupported`, `star3Kernel_in_kernel` | Disjointness of the 3 quadrant arms, 2D-grid support, & exact kernel membership | `[propext, Quot.sound]` |
| | `bipartite_kernel_upperEdge_even`, `star3Kernel_hiddenLinear` | Bipartite handshaking cancellation & exact $\ell(y) = x_0 \lor x_1 \lor x_2$ | `[propext, Quot.sound]` |
| **Part 5: `NC^0`/`RNC^0`** | `BoolGateExpr.support_length_le`, `BoolGateExpr.eval_eq_of_support_agree` | Concrete depth-$d$ fan-in-2 circuit light-cone bound $\le 2^d$ & support locality | `[propext, Quot.sound]` / `[propext]` |
| | `clean_triple_local_ghz_decomp`, `clean_triple_wins_at_most_three`, `clean_triple_refutes_deterministic` | Local GHZ reduction on clean stars, $\le 3/4$ bound, & constructive failing input | `[propext, Quot.sound]` |
| | `countFinHitList_le`, `badTripleCount_le`, `star3_threshold_lt`, `exists_clean_triple_of_large_grid` | Constructive $\le 24 K m^5 + 3 K m^4$ bad-triple bound & clean-triple existence for $m \ge 25 K + 1$ | `[propext, Quot.sound]` |
| | `nc0_cannot_solve_2d_hlf`, `rnc0_fixed_cone_max_three_quarters`, `nc0_average_case_2d_hlf_bound`, `rnc0_mixture_average_case_2d_hlf_bound` | Unconditional `QNC^0` vs. `NC^0` worst-case, fixed-cone `RNC^0` ($\le 3/4$), & arbitrary-mixture average-case ($\le 7/8$) separations | `[propext, Quot.sound]` |
