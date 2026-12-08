# Wigner–Araki–Yanase Conservation Obstructions, Åberg's Marginal Catalysis Lock, Battery Drain, & the Dual-Rail Degenerate Escape Hatch

Companion Lean 4 formalization: `lean/PvPCore/WAYCatalytic.lean` (`41` theorems, all constructive / free of `Classical.choice`).

---

## 1. Polymorphic Bipartite Operator, Partial-Trace, & Unconditional PSD Foundation

`PvPCore/WAYCatalytic.lean` establishes a reusable bipartite operator and density-matrix calculus over any commutative ring `CommRingOps R` (and ordered ring `LinearOrderedCommRing R`, instantiated constructively by `Int`, `DyadicQ = Z[1/√2]`, and `ZPhi = Z[φ]`):

1. **Division-Free Product Fubini & Kronecker Algebra (`finSum_prod_encodePair`, `matKron`)**:
   Every witness in `Fin (dS * dC)` constructively witnesses `0 < dC` (`PvPCore.finProd_pos_right` in `FinProd.lean`), providing a total inverse `splitIdx : Fin (dS * dC) → Fin dS × Fin dC` to `encodePair`. Structural induction on `dS` via `finSum_split` proves the universal nested-sum identity (`finSum_prod_encodePair`) for all `dS, dC : Nat` (including `0`) with zero division/modulo arithmetic:
   $$\sum_{u \in \mathrm{Fin}(d_S d_C)} f(u) = \sum_{i \in \mathrm{Fin}(d_S)} \sum_{\tau \in \mathrm{Fin}(d_C)} f(\mathrm{enc}(i, \tau)).$$
   From this follow rectangular mixed-product multiplicativity `(A ⊗ B)(C ⊗ D) = (AC) ⊗ (BD)` (`matKron_mul`), transpose/trace compatibility (`transpose_matKron`, `matTrace_matKron`), and tensor ket identities (`matVec_matKron`, `ketDot_vecKron`, `matKron_projKet`).
2. **Partial-Trace Expectation Law & Charge Conservation (`trace_additiveCharge_decomp`, `conserved_charge_trace_invariant`)**:
   With reduced states `partialTraceCat ρ = Tr_C(ρ)` and `partialTraceSys ρ = Tr_S(ρ)` and additive charge $Q_{\mathrm{tot}} = Q_S \otimes I_C + I_S \otimes Q_C$ (`additiveCharge`), every bipartite operator $\rho$ satisfies:
   $$\operatorname{Tr}(Q_{\mathrm{tot}} \rho) = \operatorname{Tr}\!\bigl(Q_S \operatorname{Tr}_C(\rho)\bigr) + \operatorname{Tr}\!\bigl(Q_C \operatorname{Tr}_S(\rho)\bigr).$$
   Whenever $W^\top W = I$ and $W Q_{\mathrm{tot}} = Q_{\mathrm{tot}} W$, cyclic trace invariance yields $\operatorname{Tr}(Q_{\mathrm{tot}} W \rho W^\top) = \operatorname{Tr}(Q_{\mathrm{tot}} \rho)$ (`conserved_charge_trace_invariant`), hence the universal marginal balance (`conserved_charge_marginal_balance`):
   $$\operatorname{Tr}(Q_S \rho'_S) - \operatorname{Tr}(Q_S \rho_S) = \operatorname{Tr}\!\bigl(Q_C (\sigma_C - \sigma'_C)\bigr).$$
3. **Unconditional Partial-Trace PSD Gram Factorization (`partialTraceCat_gram`, `partialTraceCat_conj_kron_gram`)**:
   Reshaping $F \in R^{(d_S d_C) \times K}$ into $M = \mathrm{partialTraceFactor}(F) \in R^{d_S \times (d_C K)}$ via $M_{i, \mathrm{enc}(\tau, k)} = F_{\mathrm{enc}(i, \tau), k}$ proves unconditionally over any `CommRingOps R`:
   $$\operatorname{Tr}_C(F F^\top) = M M^\top = \sum_{u} |M_{\cdot, u}\rangle\langle M_{\cdot, u}|.$$
   In particular, for any factorized positive semidefinite inputs $P_S = A_S A_S^\top$ and $P_C = B_C B_C^\top$, the reduced evolved system state $\operatorname{Tr}_C\!\bigl(W (P_S \otimes P_C) W^\top\bigr)$ is unconditionally a sum of rank-1 squares—eliminating any external positivity axiom.

---

## 2. Exact Product-State WAY Obstruction (`way_product_catalysis_commutes`)

1. **Single-Input Expectation Lock (`way_product_state_expectation_eq`)**:
   Over any `CommRingOps R`, if $W^\top W = I$, $[W, Q_S \otimes I_C + I_S \otimes Q_C] = 0$, $\langle \tau \mid \tau \rangle = 1$, and $W(\psi \otimes \tau) = \psi' \otimes \tau$ on even a **single** input vector $\psi$ (without assuming $\langle \psi \mid \psi \rangle = 1$), isometry forces $\langle \psi' \mid \psi' \rangle = \langle \psi \mid \psi \rangle$, cancelling $\langle \psi \mid \psi \rangle \langle \tau \mid Q_C \mid \tau \rangle$ identically in the additive charge trace to give:
   $$\langle \psi' \mid Q_S \mid \psi' \rangle = \langle \psi \mid Q_S \mid \psi \rangle.$$
2. **Operator Commutation via Polarization (`way_product_catalysis_pullback_eq`, `way_product_catalysis_commutes`)**:
   Over any `LinearOrderedCommRing R` (`2` is torsion-free) with symmetric $Q_S$, if $W(|i\rangle \otimes \tau) = (U|i\rangle) \otimes \tau$ across all computational basis vectors $|i\rangle$, linearity extends catalysis to $|i\rangle + |j\rangle$ and polarization (`symm_eq_zero_of_basis_and_pair_quad`) forces $U^\top Q_S U = Q_S$; when $U U^\top = I_S$, **$[U, Q_S] = 0$ identically**.
3. **Impossibility of Exact Catalytic Hadamard (`no_exact_catalytic_hadamard_any_finite_catalyst`)**:
   Over `DyadicQ`, since $\langle 0 \mid Z \mid 0 \rangle = 1 \neq 0 = \langle + \mid Z \mid + \rangle$, **no** finite catalyst dimension $d_C$, **no** catalyst observable $Q_C \in \mathrm{Mat}_{d_C}(\mathbb{Z}[1/\sqrt{2}])$, **no** unit state $\tau$, and **no** charge-conserving isometry $W$ can map $|0\rangle \otimes \tau \mapsto (H|0\rangle) \otimes \tau$.

---

## 3. Johan Åberg's (`PRL 2014`) Entangled Marginal Catalysis Lock & Extremal Freezing

In infinite dimensions, Åberg (*Phys. Rev. Lett.* **113**, 150402, 2014) catalyzes coherence under conserved energy using an unbounded doubly-infinite/semi-infinite ladder state with $\operatorname{Tr}(Q_C \sigma_C) = +\infty$, where $\infty - \infty$ prevents cancelling the catalyst expectation. In **every finite dimension $d_C < \infty$**, $\operatorname{Tr}(Q_C \sigma_C) \in R$ is an honest ring element and cancels identically—even when the output $\rho' = W(\rho_S \otimes \sigma_C)W^\top$ retains **arbitrary system-catalyst entanglement**:

1. **Entangled First-Moment Lock (`aberg_marginal_catalysis_locks_first_moment`)**:
   Whenever $\operatorname{Tr}(\rho_S) = 1$, $\operatorname{Tr}(\sigma_C) = 1$, and $\operatorname{Tr}_S(\rho') = \sigma_C$ (**exact marginal catalyst restoration**), $\operatorname{Tr}(Q_S \rho'_S) = \operatorname{Tr}(Q_S \rho_S)$ over any `CommRingOps R`.
2. **Extremal Eigenstate Freezing (`aberg_extremal_eigenstate_frozen`, `aberg_unique_max_eigenstate_frozen`)**:
   Over any `LinearOrderedCommRing R`, if $\rho'_S = M M^\top$ satisfies $\operatorname{Tr}(\rho'_S) = 1$ and $\operatorname{Tr}(Z \rho'_S) = 1$, subtracting $\rho'_{00} - \rho'_{11} = 1$ from $\rho'_{00} + \rho'_{11} = 1$ yields $2\rho'_{11} = 0 \implies \rho'_{11} = \sum_k M_{1,k}^2 = 0$. By ordered-ring sum-of-squares positivity (`finSum_sq_eq_zero_iff`), $M_{1,k} = 0$ for every $k$, which kills the off-diagonal coherences $\rho'_{01} = \rho'_{10} = 0$ (`gram_diag_zero_vanish`) and locks **$\rho'_S = |0\rangle\langle 0|$ identically**. More generally (`aberg_unique_max_eigenstate_frozen`), any state achieving the unique maximum eigenvalue $q_S(i_0)$ of $\operatorname{diag}(q_S)$ in any finite dimension $d_S$ is locked to $|i_0\rangle\langle i_0|$.
3. **Failure Even at Bounded Error (`aberg_no_marginal_catalytic_hadamard`)**:
   Combining unconditional PSD factorization (`partialTraceCat_conj_kron_gram`) with extremal freezing over `DyadicQ`, starting from $|0\rangle\langle 0| \otimes (B B^\top)$ under $[W, Z_S \otimes I_C + I_S \otimes Q_C] = 0$ and $\sigma'_C = \sigma_C$ forces $\rho'_S = |0\rangle\langle 0|$, squared Frobenius error $\|\rho'_S - |+\rangle\langle +|\|_F^2 = 1$, and Born acceptance overlap $\langle + \mid \rho'_S \mid + \rangle = \tfrac{1}{2} < \tfrac{2}{3}$ (`3 * overlap < 2`).

---

## 4. Quantitative Battery Drain, Tight Finite-`L` Ladder Saturation, & Dual-Rail DFS

| Regime / Construction | Conserved Charge | Catalyst Dim / Norm | Marginal Drift $\|\sigma_C - \sigma'_C\|_1$ | Achievable $|\Delta\langle Q_S\rangle|$ | Lean Theorem |
|:---|:---|:---:|:---:|:---:|:---|
| Exact product catalysis | $Q_S \otimes I + I \otimes Q_C$ | Any finite $d_C$ | $0$ (product) | $0$ on eigenstates (`[U, Q_S] = 0`) | `way_product_catalysis_commutes` |
| Entangled marginal catalysis | $Z_S \otimes I + I \otimes Q_C$ | Any finite $d_C$ | $0$ ($\sigma'_C = \sigma_C$) | **$0$** ($\rho'_S \equiv |0\rangle\langle 0|$ frozen) | `aberg_no_marginal_catalytic_hadamard` |
| Bounded-charge battery drain | $Q_S \otimes I + I \otimes \operatorname{diag}(q_C)$ | $|q_C(\tau)| \le C_{\max}$ | $\delta_1$ | **$\le C_{\max} \cdot \delta_1$** | `way_battery_drain_bound` |
| Åberg $L$-rung block ladder ($V$) | $Z_S \otimes I_L + I_2 \otimes \operatorname{diag}(2\tau - (L-1))$ | $L \ge 2$, $C_{\max} = L - 1$ | $\dfrac{2|V_{1,0}|^2}{L}$ (`2/L` for $X$, `1/L` for $H$) | **$= (L - 1) \cdot \delta_1$ (tight)** | `aberg_ladder_general_drift`, `way_battery_drain_tight_aberg_ladder` |
| 2-qubit Dual-Rail DFS (`uDualH4Q`) | $Z \otimes I + I \otimes Z = \operatorname{diag}(2, 0, 0, -2)$ | **Zero catalyst** ($d_C = 1$) | $0$ | Logical $\langle Z_L \rangle : 1 \mapsto 0$ (**exact**) | `dual_rail_dfs_exact_hadamard` |

1. **Quantitative Battery-Drain Bound (`way_battery_drain_bound`, `way_battery_min_l1_drift`)**:
   For any diagonal catalyst charge $Q_C = \operatorname{diag}(q_C)$ with $|q_C(\tau)| \le C_{\max}$ (e.g., $c$ additive Pauli-$Z$ catalyst qubits where $C_{\max} = c$),
   $$|\operatorname{Tr}(Q_S \rho'_S) - \operatorname{Tr}(Q_S \rho_S)| = |\operatorname{Tr}(Q_C(\sigma_C - \sigma'_C))| \le C_{\max} \sum_{\tau} |\sigma_C(\tau,\tau) - \sigma'_C(\tau,\tau)|.$$
   Thus shifting $\langle Z_S \rangle$ by $\Delta > 0$ requires catalyst diagonal $\ell_1$ drift at least $\Delta / C_{\max}$ ($\Delta / c$ for $c$ additive qubits).
2. **Åberg's Finite-$L$ Shift & Block-Ladder Saturation (`cyclicShift_conserves_charge_away_from_boundary`, `abergLadderUnitary_orthogonal`, `way_battery_drain_tight_aberg_ladder`)**:
   - The cyclic shift $X \otimes \Delta_L$ on $\mathrm{Fin}\,2 \times \mathrm{Fin}\,L$ is orthogonal (`cyclicShiftMat_orthogonal`) and conserves $Z_S \otimes I_L + I_2 \otimes \operatorname{diag}(2\tau)$ on every interior rung $0 \le \tau < L - 1$ (`cyclicShift_conserves_charge_away_from_boundary`), failing only at the wrap-around boundary $\tau = L - 1$.
   - Partitioning $\mathrm{Fin}\,2 \times \mathrm{Fin}\,L$ by exact charge sector $k(b, \tau) \in \{0, \dots, L\}$ yields the strictly charge-conserving block-ladder unitary `abergLadderUnitary L V`, which commutes **identically** with $Q_{\mathrm{tot}}$ (`abergLadderUnitary_commutes_charge`), is orthogonal whenever $V^\top V = I_2$ (`abergLadderUnitary_orthogonal`), leaves every interior rung $0 < \tau < L - 1$ of the uniform mixture $\sigma_C = \frac{1}{L} I_L$ untouched while shifting $\tau \in \{0, L-1\}$ by $\mp |V_{1,0}|^2 / L$ for exact trace-norm drift $2|V_{1,0}|^2 / L$ (`2/L` for $V = X$, `1/L` for $V = H$), and **saturates `way_battery_drain_bound` with exact equality** at $C_{\max} = L - 1$ (`way_battery_drain_tight_aberg_ladder`).
3. **Dual-Rail Decoherence-Free Subspace Escape Hatch (`dual_rail_dfs_exact_hadamard`)**:
   WAY and Åberg lock transformations only across **distinct** eigenspaces of the conserved system charge. Encoding a logical qubit into the degenerate $0$-charge subspace $\operatorname{span}\{|0_L\rangle = |01\rangle, |1_L\rangle = |10\rangle\}$ of the 2-qubit additive charge $Q_{S,2} = Z \otimes I + I \otimes Z = \operatorname{diag}(2, 0, 0, -2)$, the $4 \times 4$ dual-rail beam-splitter `uDualH4Q` over `DyadicQ` is symmetric, orthogonal, commutes **identically** with $Z \otimes I + I \otimes Z$, and maps $|0_L\rangle \mapsto |+_L\rangle = (|01\rangle + |10\rangle)/\sqrt{2}$ ($\langle Z_L \rangle : 1 \mapsto 0$) with **zero catalyst and zero error**.
