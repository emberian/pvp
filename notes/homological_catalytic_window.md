# The Homological Poincaré–Peierls Catalytic Window ($d \in \{2, 3\}$): Cubical $(d, k)$ Toric Codes vs. Ising Surface Tension, 4D Meta-Check Rigidity, & the Finite-Scale `BDL26` Threshold

Companion formalization and computational engine:
- **Lean 4**: `lean/PvPCore/HomologicalCatalyticWindow.lean` (`36` flagship theorems audited in `lean/PvPCore/AxiomAudit.lean`, `100%` of all `hpw_` declarations `Classical.choice`-free, zero `sorryAx`, zero `Lean.ofReduceBool`, zero warnings).
- **Rust ($\mathbb{F}_2$ Homology Engine)**: `rust/src/homological_peierls.rs` and `rust/tests/test_homological_peierls.rs` (zero external dependencies, zero warnings).

---

## 1. Overview & Motivation

In thermal statistical mechanics and topological quantum error correction, a sharp dimensional asymmetry governs passive thermal storage of classical vs. quantum information on smooth $d$-dimensional lattices:

1. **Classical $0$-form Ising order ($d \ge 2$)**: Flipping a $d$-dimensional droplet $D_{d,\ell,m} \subset \mathbb{T}_\ell^d$ of side length $m$ violates ferromagnetic edge checks along its $(d-1)$-dimensional boundary, paying Peierls surface tension $2 d m^{d-1}$ ($2$ in 1D, $4m$ in 2D, $6m^2$ in 3D). Classical thermal stability therefore turns on at **$d \ge 2$**.
2. **Smooth cubical $(d, k)$ Toric / TQFT stabilizer codes ($d \le 3$ vs. $d \ge 4$)**: Placing physical qubits on the $k$-cells of $\mathbb{T}_\ell^d$ ($1 \le k \le d - 1$) with $H_X = \partial_k$ and $H_Z = \delta_k$ produces a commuting CSS code whose conjugate logical operators are $k$-cycles and $(d-k)$-cycles (equivalently $k$-cocycles). By Poincaré duality, every code with $d \in \{2, 3\}$ satisfies $\min(k, d - k) = 1$, forcing at least one conjugate sector to admit a string-like logical trajectory of constant syndrome weight $2$ (pointlike excitations that thermally proliferate at any $T > 0$; Dennis–Kitaev–Landahl–Preskill 2002; Castelnovo–Chamon 2008; Bravyi–Terhal 2009). Only at **$d \ge 4$** does a self-dual membrane degree $k = 2$ exist with both $k \ge 2$ and $d - k \ge 2$, yielding the 4D $(2,2)$ Toric Code with $4m$ membrane perimeter tension and closed-loop meta-checks (Dennis–Kitaev–Landahl–Preskill 2002).
3. **The Unique Poincaré–Peierls Window ($d \in \{2, 3\}$)**: Combining both sides selects **$d \in \{2, 3\}$ uniquely** across all dimensions $d \ge 1$ as the exact window in which classical $0$-form Ising droplets exhibit unbounded Peierls surface tension while every smooth cubical $(d, k)$ Toric Code has a constant-energy-2 logical path.
4. **Post-May-2026 Translation-Breaking 3D Codes (`BDL26`)**: Because Bravyi–Haah (2013) capped the energy barrier of every 3D translation-invariant stabilizer code at $O(\log n)$, Balasubramanian–Davydova–Lin (`arXiv:2605.10943`, May 2026) achieved an asymptotic 3D self-correcting quantum memory by breaking translation invariance via alternating $R_X$ and $R_Z$ recursive subdivision/embedding steps. Auditing their explicit §3.4 randomized-embedding constant ($\lambda \approx 5.4 \times 10^{24}$ per step) against the de Sitter baryonic horizon bound (`PvPCore.BaryonicPhysicsBounds.no_unbounded_baryonic_qubits_in_desitter`) shows that even a single $(R_Z \circ R_X)$ simultaneous barrier-doubling round requires ambient 3D volume scaling $(\lambda^3)^2 > 10^{148} > 10^{122}$ (and per-square 2D subdivision $(\lambda^2)^2 > 10^{98} > 10^{80}$), whereas homogeneous 3D Ising reaches surface barrier $600$ inside $1000$ spins.

---

## 2. Mechanized Lean 4 Theorems (`PvPCore/HomologicalCatalyticWindow.lean`)

All constructions operate directly on genuine cellular chains $C_*(\mathbb{T}_\ell^d; \mathbb{F}_2)$ indexed by cubical cells `(mask : Fin d → Bool, base : Fin d → Fin ℓ)` with cell dimension `hpw_cellDim mask` $= \sum_i \mathbf{1}[\mathrm{mask}_i]$, structural $\mathbb{F}_2$ XOR sums, and structural `Nat` Hamming weight sums.

### Part 1 — General-$d$ Cubical Chain Complex, $\partial^2 = 0$, CSS Orthogonality, & Poincaré Duality

| Lean Theorem | Statement |
|:---|:---|
| `hpw_inner_boundary_eq_coboundary` | Exact $\mathbb{F}_2$ adjointness $\langle \partial c, c' \rangle = \langle c, \delta c' \rangle$ for all $d, \ell$ and all chains $c, c'$. |
| `hpw_cubical_boundary_sq_zero` | Exact chain-complex law $\partial(\partial c) = 0$ identically for all $d, \ell, c$, proved via symmetric zero-diagonal pairing of ordered axis pairs $(i, j)$ vs. $(j, i)$. |
| `hpw_cubical_coboundary_sq_zero` | Exact cochain-complex law $\delta(\delta c) = 0$ deduced via adjointness. |
| `hpw_css_orthogonality_all_d_k` | For all $d \ge 2$, $1 \le k \le d - 1$, $\ell \ge 1$: check rows $\delta(\mathbf{1}_\alpha) \in C_k$ and $\partial(\mathbf{1}_\beta) \in C_k$ satisfy $(H_X H_Z^\top)_{\alpha,\beta} = \langle \delta(\mathbf{1}_\alpha), \partial(\mathbf{1}_\beta) \rangle = \mathrm{false}$. |
| `hpw_dual_boundary_eq_coboundary`, `hpw_dual_coboundary_eq_boundary` | Exact cubical Poincaré–Hodge involution $\star(m, x) = (\neg m, \mathrm{rev}(x))$ mapping $C_k \xrightarrow{\sim} C_{d-k}$, preserving Hamming weights and $\mathbb{F}_2$ inner products, and intertwining $\star \circ \partial = \delta \circ \star$ and $\star \circ \delta = \partial \circ \star$. |
| `hpw_single_kcell_boundary_weight`, `hpw_single_kcell_coboundary_weight` | For every single $k$-cell $\sigma$ on $\mathbb{T}_\ell^d$ ($\ell \ge 2$), $\mathrm{weight}(\partial \mathbf{1}_\sigma) = 2k$ and $\mathrm{weight}(\delta \mathbf{1}_\sigma) = 2(d - k)$. |

### Part 2 — Classical $0$-Form Ising Droplet Exact Surface-Tension Law

For the axis-aligned spin-flip droplet $D_{d,\ell,m} \in C_0(\mathbb{T}_\ell^d)$ (`∀ i, (x i).val < m`), factoring the torus sum across coordinates (`hpw_torusNatSum_prod`) yields:

| Lean Theorem | Statement |
|:---|:---|
| `hpw_ising_droplet_volume_weight` | Exact droplet volume $\mathrm{weight}(D_{d,\ell,m}) = m^d$ for all $m \le \ell$. |
| `hpw_ising_droplet_boundary_weight` | Exact ferromagnetic edge-violation weight $\mathrm{weight}(\delta_0(D_{d,\ell,m})) = 2 d m^{d-1}$ for all $d \ge 1$ and $1 \le m < \ell$. |
| `hpw_ising_1d_constant_barrier_two` | At $d = 1$, $\mathrm{weight}(\delta_0(D_{1,\ell,m})) = 2$ for all $1 \le m < \ell$. |
| `hpw_ising_2d_linear_perimeter_4m`, `hpw_ising_3d_quadratic_surface_6m2` | Exact $4m$ perimeter in 2D and $6m^2$ surface area in 3D. |
| `hpw_ising_unbounded_iff` | For all $d \ge 1$, Ising droplet surface tension is unbounded ($\forall B, \exists \ell \ge 3, 1 \le m < \ell, \mathrm{weight}(\delta_0 D) > B$) if and only if $d \ge 2$. |

### Part 3 — Quantum $(d, k)$ String Paths ($d \le 3$), 4D Membrane & Girth-4 Meta-Checks, & Unique Window

| Lean Theorem | Statement |
|:---|:---|
| `hpw_toric_k1_string_step_weight_one`, `hpw_toric_k1_string_constant_energy_two` | Open $k = 1$ string $\gamma_m \in C_1(\mathbb{T}_\ell^d)$ moves by single-edge flips ($\mathrm{weight}(\gamma_{m+1} \oplus \gamma_m) = 1$) while interior vertices cancel via `true ^^ true = false`, holding exact syndrome weight $\mathrm{weight}(\partial_1 \gamma_m) = 2$ for every $1 \le m < \ell$. |
| `hpw_toric_k1_closed_string_cycle`, `hpw_dualSheet_cocycle`, `hpw_toric_k1_logical_not_boundary`, `hpw_toric_k1_logical_nontrivial` | At $m = \ell$, $\partial_1 \gamma_\ell = 0$; the dual sheet $S_0^* \in C_1$ obeys $\delta_1 S_0^* = 0$, annihilates every boundary ($\langle \partial b, S_0^* \rangle = \mathrm{false}$), and pairs non-trivially with $\gamma_\ell$ ($\langle \gamma_\ell, S_0^* \rangle = \mathrm{true}$), proving $\gamma_\ell \in \ker \partial_1 \setminus \mathrm{im}\,\partial_2$. |
| `hpw_toric_dk_dual_string_barrier_two` | Applying Poincaré duality $\star$ yields the identical single-cell weight-2 dual-string trajectory $\gamma_m^* \in C_{d-1}$ ending in $\gamma_\ell^* \in \ker \delta_{d-1} \setminus \mathrm{im}\,\delta_{d-2}$. |
| `hpw_every_d_le_3_toric_code_has_energy_2_logical_path` | For every $d \in \{2, 3\}$, every $1 \le k \le d - 1$, and every $\ell \ge 2$, either $k = 1$ or $k = d - 1$, giving a single-cell logical path of barrier $\le 2$. |
| `hpw_d_ge_4_k2_no_energy_2_logical_path` | For every $d \ge 4$, at $k = 2$ ($\ell \ge 2$), NO single-cell path from $0$ to any non-trivial homology or cohomology class can stay within syndrome weight $\le 2$ (first exit from $0$ hits $\mathrm{weight}(\partial \mathbf{1}_\sigma) = 4$ or $\mathrm{weight}(\delta \mathbf{1}_\sigma) = 2(d-2) \ge 4$). |
| `hpw_toric4d_membrane_perimeter_4m`, `hpw_toric4d_closed_membrane_logical_nontrivial` | On $\mathbb{T}_\ell^4$, the $m \times m$ open $X$-membrane $M_m \in C_2$ and Poincaré-dual $Z$-membrane $M_m^* = \star M_m \in C_2$ both have exact perimeter syndrome weight $4m$ for all $1 \le m < \ell$; at $m = \ell$, $M_\ell \in \ker \partial_2 \setminus \mathrm{im}\,\partial_3$. |
| `hpw_toric4d_metacheck_loop_conservation` | Local loop conservation $\partial_1(\partial_2 e_X) = 0$ and $\delta_3(\delta_2 e_Z) = 0$ for all $e_X, e_Z \in C_2(\mathbb{T}_\ell^4)$ (zero isolated pointlike excitations). |
| `hpw_toric_1cycle_min_weight_ge_4`, `hpw_toric4d_min_nonzero_syndrome_ge_4`, `hpw_toric4d_min_nonzero_dual_syndrome_ge_4` | For all $\ell \ge 4$ (girth-4 simple triangle-free torus), every nonzero $1$-cycle $s \in C_1(\mathbb{T}_\ell^d)$ has $\mathrm{weight}(s) \ge 4$ (constructively exhibiting 4 pairwise distinct edges); hence every nonzero 4D Toric Code $X$- or $Z$-syndrome has weight $\ge 4$. |
| `hpw_poincare_peierls_unique_window_2_3` | Across all $d \ge 1$, unbounded classical Ising droplet tension AND universal barrier-2 cubical Toric Codes hold simultaneously **if and only if $d \in \{2, 3\}$**. |

### Part 4 — Post-May-2026 Finite-Scale Cosmological Audit (`BDL26`)

| Lean Theorem | Statement |
|:---|:---|
| `hpw_bdl26_first_doubling_exceeds_desitter` | Exact integer proof that one $(R_Z \circ R_X)$ barrier-doubling round at $\lambda = 54 \times 10^{23}$ (`arXiv:2605.10943` §3.4 Eq. 115) requires 3D ambient volume factor $(\lambda^3)^2 = 54^6 \cdot 10^{138} > 10^{148} > 10^{122} = S_{\mathrm{dS}}$. |
| `hpw_bdl26_round_area_exceeds_baryons` | Exact integer proof that per-square 2D Tanner subdivision in one $(R_Z \circ R_X)$ round satisfies $(\lambda^2)^2 = 54^4 \cdot 10^{92} > 10^{98} > 10^{80}$. |
| `hpw_bdl26_desitter_baryonic_refutation` | Composes `hpw_bdl26_first_doubling_exceeds_desitter` directly with `BaryonicPhysicsBounds.no_unbounded_baryonic_qubits_in_desitter` over any `LinearOrderedCommRing R`: no baryonic realization with $n \ge (\lambda^3)^2$ can fit inside a $10^{122}$-capped de Sitter horizon without Schwarzschild collapse. |
| `hpw_ising_3d_compact_barrier_600_in_1000_spins` | Homogeneous 3D Ising droplet $D_{3,\ell,10}$ ($\ell \ge 11$) flips $1000$ spins and already reaches exact surface barrier $600$. |

---

## 3. Rust $\mathbb{F}_2$ Cubical Homology & CSS Verification (`rust/src/homological_peierls.rs`)

The companion bit-packed Rust engine (`rust/tests/test_homological_peierls.rs`) independently verifies:

1. **Exact CSS Orthogonality & Poincaré Duality**: Sparse $\partial_k \circ \partial_{k+1} = 0$, dense bit-packed $H_X H_Z^\top = 0 \pmod 2$, and exact $\star(\partial_k c) = \delta_{d-k}(\star c)$ across $(d, k) \in \{(2,1), (3,1), (3,2), (4,2)\}$.
2. **Exact $\mathbb{F}_2$ Homology Betti Numbers (Logical Qubit Counts)** via bit-sliced `u64` Gaussian elimination:
   - $\mathbb{T}_4^2$: $32$ edge qubits, $\beta_* = (1, 2, 1) \implies \beta_1 = 2$ logical qubits.
   - $\mathbb{T}_3^3$: $81$ edge / $81$ face qubits, $\beta_* = (1, 3, 3, 1) \implies \beta_1 = 3$ and $\beta_2 = 3$ logical qubits.
   - $\mathbb{T}_3^4$: $81$ vertices, $486$ physical 2-cell qubits, $\beta_* = (1, 4, 6, 4, 1) \implies \beta_2 = 6$ logical qubits.
   - $\mathbb{T}_4^4$: $256$ vertices, $1536$ physical 2-cell qubits, $\beta_2 = 6$ logical qubits.
3. **Ising Droplets & String / Membrane Paths**: Exact $2 d m^{d-1}$ for $d = 1..4$, barrier-2 logical trajectories in $(2,1), (3,1), (3,2)$ confirmed non-trivial by both dual-sheet pairing AND direct $\mathbb{F}_2$ rank increase ($\gamma_\ell \notin \mathrm{im}\,\partial_2$, $\gamma_\ell^* \notin \mathrm{im}\,\delta_1$), and $4m$ membrane tension on $\mathbb{T}_4^4, \mathbb{T}_5^4$.
4. **Exhaustive Girth-4 Meta-Check Audit**: Every single one of the $1536$ physical plaquette qubits on $\mathbb{T}_4^4$ has exact $X$- and $Z$-syndrome weight $4$; $2{,}000$ random multi-qubit errors of weights $1..25$ yield zero syndromes of weight $1, 2, 3$ and satisfy $\partial_1(\partial_2 e_X) = 0$ and $\delta_3(\delta_2 e_Z) = 0$; exhaustive enumeration of all $5{,}488$ weight-$\le 3$ edge subsets of $\mathbb{T}_4^2$ finds zero nonzero 1-cycles, while $\mathbb{T}_3^2$ exhibits a weight-3 wrap-around 1-cycle (confirming sharpness of $\ell \ge 4$).

---

## 4. Scope Notes & References

- **Scope discipline**: Our Lean theorems mechanize the exact cellular chain complexes, $\mathbb{F}_2$ homology/cohomology classes, single-cell energy barriers, girth-4 meta-checks, and exact integer resource inequalities. Dynamical Lindbladian memory lifetimes ($t_{\mathrm{mem}} = O(1)$ vs. $t_{\mathrm{mem}} \gtrsim \exp(\Theta(n^\eta))$) are external results of the cited literature. Furthermore, as Balasubramanian–Davydova–Lin (`arXiv:2605.10943`, §3.4 & §6) themselves emphasize, their explicit randomized-embedding constant $\lambda \approx 5.4 \times 10^{24}$ is unoptimized (merely establishing well-definedness of the Lovász local lemma argument), and they also propose a deterministic explicit embedding in §6 whose memory lifetime proof is left to future work; our finite-scale audit targets specifically the proved §3.4 constant.

### References
1. E. Dennis, A. Kitaev, A. Landahl, and J. Preskill, *Topological quantum memory*, J. Math. Phys. **43**, 4452–4505 (2002), `arXiv:quant-ph/0110143`.
2. C. Castelnovo and C. Chamon, *Topological order in a three-dimensional toric code at finite temperature*, Phys. Rev. B **78**, 155120 (2008), `arXiv:0804.3591`.
3. S. Bravyi and B. Terhal, *A no-go theorem for a two-dimensional self-correcting quantum memory based on stabilizer codes*, New J. Phys. **11**, 043029 (2009), `arXiv:0810.1983`.
4. S. Bravyi and J. Haah, *Quantum self-correction in the 3D cubic code model*, Phys. Rev. Lett. **111**, 200501 (2013), `arXiv:1112.3252`.
5. S. Balasubramanian, M. Davydova, and T.-C. Lin, *Three-dimensional self-correcting quantum memory*, `arXiv:2605.10943` (May 2026).
