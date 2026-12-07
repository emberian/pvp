# Metric Hyperedge Cut Pricing, 1D-vs-2D Grid Isoperimetry, Permanent-vs-Determinant Dichotomy, and Boolean Idempotence Collapse

**Lean Module:** `lean/PvPCore/TensorIdempotence.lean` (2,152 lines, 143 declarations, 34 audited flagship theorems)  
**Rust Engine:** `rust/src/tensor_pricing.rs` & `rust/tests/test_tensor_pricing.rs` (0 external dependencies, 0 warnings, `0.02s` release suite)  
**Axiom Footprint:** `[propext, Quot.sound]` / `[propext]` / `[]` (100% `Classical.choice`-free, zero `sorryAx`, zero `Lean.ofReduceBool`)  
**Verify:** `cd lean && lake env lean PvPCore/TensorIdempotence.lean` and `cd rust && cargo test --release --test test_tensor_pricing`

---

## 1. Executive Summary

`PvPCore/TensorIdempotence.lean` and `pvp_core_rs::tensor_pricing` formalize the geometric and algebraic boundary between algebraic circuit/tensor separations ($\mathsf{VF} \subsetneq \mathsf{VBP} \subsetneq \mathsf{VP} \subsetneq \mathsf{VNP}$) and Boolean complexity ($\mathsf{P}$ vs. $\mathsf{NP}$ / $\mathsf{PromiseBQP}$).

Four mechanized pillars structure the development:

1. **Metric/Euclidean Hyperedge & Steiner-Triangle Cut Pricing**:  
   Over any constructively ordered ring `LinearOrderedCommRing R` (`Int`, `DyadicQ`, `ZPhi`), `SiteMetric V R` prices 2-site wires by $d(u,v)$ and 3-site shared-fanout hyperedges by the doubled triangle half-perimeter $\mathrm{triPrice3}(u,v,w) = d(u,v) + d(v,w) + d(w,u)$ (and exact unscaled `triHalfPerim3` over `[InvTwo R]` such as `DyadicQ` via $\frac{1}{2} = (1/\sqrt{2})^2$). Every individual wire is bounded by the half-perimeter (`triPrice3_dominates_each_edge`), every physical 3-wire Steiner star routed through an arbitrary auxiliary gate $s \in V$ pays at least the half-perimeter (`triPrice3_steiner_star_lower_bound`), every non-monochromatic 3-hyperedge cut satisfies the tight 2-factor boundary sandwich $\mathrm{triPrice3} \le 2\,\partial_{\mathrm{wire}} \le 2\,\mathrm{triPrice3}$ (`triCut_boundary_sandwich`), and multi-edge cut pricing is submodular, subadditive under union and symmetric difference, and monotone under 1-Lipschitz contractions and vertex gluings (`cutEdgePrice_submodular`, `cutEdgePrice_subadditive`).

2. **1D Planar Matchgate $O(1)$ Cut Width vs. Constructive 2D $L \times L$ Grid $\Omega(L)$ Edge-Isoperimetry**:  
   Unifying 1D chain cuts and 2D row/column projections through a single constructive 1D boundary counter `lineCutCount`, we prove that every proper contiguous prefix $\{0,\dots,k\}$ of the $(M+1)$-site 1D chain cuts **exact $1$** nearest-neighbor wire (`chain1D_prefix_cut_eq_one`), whereas on the 2D $L \times L$ square lattice `GridSite L = Fin L × Fin L` **every** subset $S$ satisfies the constructive Discrete Grid Edge-Isoperimetric Inequality (`grid2D_isoperimetric_lower_bound`):
   $$\min(|S|,\, L^2 - |S|) \le L \cdot \mathrm{gridCutCount}(S).$$
   Combining this with `KoszulGoI` yields `matchgate_1D_vs_grid_2D_crossing_synthesis`: 1D planar networks simultaneously enjoy $O(1)$ prefix cut width and free-fermion Pfaffian closure (`IsMatchgate fSWAP`), whereas 2D $L \times L$ grids force both $\Omega(L)$ balanced cut perimeter (`K ≤ gridCutCount S` on $(2K)\times(2K)$) and non-Gaussian bosonic `SWAP`/`CZ` matchgate breakdown (`¬ IsMatchgate bosonicSWAP`).

3. **Permanent vs. Determinant: Characteristic-2 Collapse vs. Ordered-Ring Separation & Pólya's $K_{3,3}$ Obstruction**:  
   Defining `matPerm` via row-0 Laplace expansion parallel to `matDet`:
   - Over **every** `CommRingOps R` of characteristic $2$ (`(1 + 1 : R) = 0`, concretely instantiated by `GF2Ring`), $+1 = -1$ collapses `altSign` to $1$ and proves $\mathrm{matPerm}(A) = \mathrm{matDet}(A)$ for all $N$ and $A$ (`matPerm_eq_matDet_of_char_two`, `matPerm_eq_matDet_gf2`).
   - Over **every** `LinearOrderedCommRing R`, the all-ones matrix $J_N$ satisfies $\mathrm{matPerm}(J_N) = N!$ (`matPerm_allOnes_eq_factorial`) while $\mathrm{matDet}(J_{m+2}) = 0$ (`matDet_allOnes_eq_zero`), giving universal separation for all $N \ge 2$ (`matPerm_ne_matDet_allOnes_ordered`, including `matPerm_ne_matDet_int_2x2` and `matPerm_ne_matDet_int_3x3` over `Int` and `DyadicQ`).
   - While $2 \times 2$ permanent reduces to a signed determinant (`polya_2x2_signed_det_eq_perm`, planar $K_{2,2} = C_4$), **Pólya's $3 \times 3$ ($K_{3,3}$) Obstruction (`polya_3x3_no_hadamard_det_eq_perm`)** proves over every `LinearOrderedCommRing R` that **no** entrywise multiplier matrix $S \in M_3(R)$ can satisfy $\det(S \odot B) = \mathrm{perm}(B)$ even across the six $\{0,1\}$ Boolean permutation matrices of $S_3$.

4. **Why Boolean Idempotence ($x^2 = x$) Shields $\mathsf{P}$ vs. $\mathsf{NP}$/$\mathsf{PromiseBQP}$ from Formal-Degree Barriers**:  
   Formal multivariate polynomials `FormalPoly n d R = (Fin n → Fin (d + 1)) → R` distinguish arbitrary exponent vectors $e \in \{0,\dots,d\}^n$, whereas Boolean hypercube evaluation `evalBoolPoly` factors identically through `multilinearize` (`evalFormal_boolean_eq_multilinearize`). By constructive Möbius induction (`multilinear_poly_unique_on_cube`), two formal polynomials agree on $\{0,1\}^n$ **if and only if** their multilinearizations are coefficient-by-coefficient equal (`evalBoolPoly_eq_iff_multilinearize_eq`). Consequently, the explicit degree-$2n$ polynomial family
   $$\mathrm{idempVanishPoly}_n(x) = \prod_{i=0}^{n-1} (x_i^2 - x_i)$$
   possesses **$2^n$ nonzero formal monomials** and evaluates to **$2^n > 0$** at $x = (2,\dots,2)$, yet evaluates to **$0$ on all $2^n$ Boolean inputs** with identically zero multilinearization (`idempVanishPoly_nonzero_formal_yet_zero_on_cube`). Any complexity monotone sensitive to formal algebraic degree or formal monomial count without quotienting by $\langle x_0^2 - x_0, \dots, x_{n-1}^2 - x_{n-1}\rangle$ separates formal polynomials that compute the exact same Boolean function.

---

## 2. Constructive Proof Architecture Highlights

### 2.1 Choice-Free 2D Grid Edge-Isoperimetry via 3-Way Row Classification
Rather than invoking classical minimum-cut duality or real-valued Loomis-Whitney square roots, `grid2D_isoperimetric_lower_bound` classifies rows of $S : \mathrm{GridSite}\,L \to \mathrm{Bool}$ (`L = n + 1`) constructively by counting full rows (`rowCard S r = L`) and empty rows (`rowCard S r = 0`):
- **No full row (`∀ r, rowCard S r < L`)**: Every non-empty row $r$ (`0 < rowCard S r < L`) attains both `true` and `false`, so `lineCutCount_pos_of_mixed` yields $1 \le \mathrm{rowHCut}(S, r)$, giving $\mathrm{rowCard}(S, r) \le L \cdot \mathrm{rowHCut}(S, r)$ pointwise and $|S| \le L \cdot \mathrm{gridHCut}(S) \le L \cdot \mathrm{gridCutCount}(S)$.
- **Full row exists, no empty row (`∀ r, rowCard S r ≠ 0`)**: Passing to `complGrid S` (`|complGrid S| = L^2 - |S|`, `gridCutCount (complGrid S) = gridCutCount S`) reduces directly to the no-full-row lemma, giving $L^2 - |S| \le L \cdot \mathrm{gridCutCount}(S)$.
- **Both a full row $r_F$ and an empty row $r_E$ exist**: Every column $c \in \mathrm{Fin}\,L$ has $S(r_F, c) = \mathrm{true}$ and $S(r_E, c) = \mathrm{false}$, so `lineCutCount_pos_of_mixed` yields $1 \le \mathrm{colVCut}(S, c)$ in all $L$ columns, forcing $L \le \mathrm{gridVCut}(S) \le \mathrm{gridCutCount}(S)$ and $\min(|S|, L^2 - |S|) \le |S| \le L^2 \le L \cdot \mathrm{gridCutCount}(S)$.

### 2.2 Algebraic Proof of Pólya's $3 \times 3$ Obstruction on $\{0,1\}$ Permutation Matrices
In `polya_3x3_no_hadamard_det_eq_perm`, testing an arbitrary scalar mask $S \in M_3(R)$ on the three even permutation matrices $P_{\mathrm{id}}, P_{(012)}, P_{(021)}$ forces
$$(S_{00} S_{11} S_{22})(S_{01} S_{12} S_{20})(S_{02} S_{10} S_{21}) = 1 \cdot 1 \cdot 1 = 1,$$
while testing $S$ on the three odd transposition matrices $P_{(01)}, P_{(12)}, P_{(02)}$ forces
$$(-(S_{01} S_{10} S_{22}))(-(S_{00} S_{12} S_{21}))(-(S_{02} S_{11} S_{20})) = 1 \cdot 1 \cdot 1 = 1.$$
By commutative ring normalization (`poly_ring_r`), the sum of these two products is identically $0$, yielding $1 + 1 = 0$ and contradicting `0 < 1 + 1` in any `LinearOrderedCommRing R`.

---

## 3. Native Rust Verification Summary (`pvp_core_rs::tensor_pricing`)

| Component | Verification Scope | Empirical / Exact Result |
| :--- | :--- | :--- |
| **Euclidean & $L_1$ Steiner Pricing** | 500 random planar 4-tuples + `MetricHypergraph` plaquettes ($L = 2,3,4$) | $d(u,v) \le \mathrm{halfPerim} \le L_{\mathrm{star}}(s)$, submodularity & XOR subadditivity exact |
| **Exhaustive $2^{L^2}$ Grid Isoperimetry** | $L = 2$ ($16$), $L = 3$ ($512$), $L = 4$ ($65{,}536$ subsets) + $L = 5, 6$ ($50{,}000$ samples) | $100\%$ satisfy $L \cdot \mathrm{cut}(S) \ge \min(|S|, L^2 - |S|)$; exact balanced min cuts: $2$ ($L=2$), $4 = L+1$ ($L=3$, since $3 \nmid 4$), $4 = L$ ($L=4$) |
| **Ryser Perm vs. Bareiss Det & $\mathbb{F}_2$** | $J_n$ ($n = 0..10$), 175 random $n \times n$ integer matrices ($n = 1..7$) | $\mathrm{perm}(J_n) = n!$, $\det(J_{n \ge 2}) = 0$, $\mathrm{perm}(A) \equiv \det(A) \equiv \det_{\mathbb{F}_2}(A) \pmod 2$ |
| **Pólya Signing Audit** | All $16$ ($2 \times 2$) and $512$ ($3 \times 3$) $\{\pm 1\}$ sign masks | $4$ valid $2 \times 2$ signings; **$0 / 512$** valid $3 \times 3$ signings on $S_3$ (max $5 / 6$ permutations matched) |
| **Formal vs. Boolean Quotient** | `idemp_vanish_poly` ($n = 1..6$, up to $3^6 = 729$ slots) + degree-3 random tables ($n = 4, 5$) | $2^n$ nonzero formal terms, $P(2,\dots,2) = 2^n$, $P|_{\{0,1\}^n} \equiv 0$, `multilinearize(P) == 0`, exact invariance under $k(x_0^3 - x_0)$ |

---

## 4. Audited Flagship Theorems (`PvPCore/TensorIdempotence.lean`)

| Part | Theorem | Statement Summary | Axioms |
| :--- | :--- | :--- | :--- |
| **Part 1** | `triPrice3_symm` | Full $S_3$ symmetry of 3-site triangle perimeter | `[propext, Quot.sound]` |
| | `triPrice3_nonneg` | $0 \le \mathrm{triPrice3}\,M\,u\,v\,w$ | `[]` |
| | `triPrice3_dominates_each_edge` | $2\,d(u,v) \le d(u,v) + d(v,w) + d(w,u)$ for all 3 edges | `[propext, Quot.sound]` |
| | `triHalfPerim3_dominates_each_edge` | Unscaled $d(u,v) \le \mathrm{triHalfPerim3}$ over `[InvTwo R]` (`DyadicQ`) | `[propext, Quot.sound]` |
| | `triPrice3_steiner_star_lower_bound` | $\mathrm{triPrice3}(u,v,w) \le 2(d(s,u)+d(s,v)+d(s,w))$ for any Steiner hub $s$ | `[propext, Quot.sound]` |
| | `triCut_boundary_sandwich` | $\mathrm{cutTriPrice} \le 2\sum \mathrm{cutWirePrice} \le 2\,\mathrm{cutTriPrice}$ | `[propext, Quot.sound]` |
| | `cutEdgePrice_submodular` | $\mathrm{cut}(A \cup B) + \mathrm{cut}(A \cap B) \le \mathrm{cut}(A) + \mathrm{cut}(B)$ | `[propext]` |
| | `cutEdgePrice_subadditive` | Union/XOR subadditivity & 1-Lipschitz contraction monotonicity | `[propext]` |
| **Part 2** | `lineCutCount_pos_of_mixed` | Constructive 1D discrete intermediate-value boundary lemma | `[propext, Quot.sound]` |
| | `chain1D_prefix_cut_eq_one` | Every proper 1D prefix $\{0..k\}$ cuts exact $1$ nearest-neighbor wire | `[propext, Quot.sound]` |
| | `grid2D_isoperimetric_lower_bound` | $\min(|S|, L^2 - |S|) \le L \cdot \mathrm{gridCutCount}(S)$ on $L \times L$ | `[propext, Quot.sound]` |
| | `grid2D_monochromatic_or_mixed_dichotomy` | Proper cuts have $L \le \mathrm{vCut}$ (monochromatic rows) or $m \le \mathrm{hCut}$ | `[propext, Quot.sound]` |
| | `grid2D_balanced_cut_lower_bound` | Balanced $(2K)\times(2K)$ cuts satisfy $K \le \mathrm{cut}(S)$ vs. $1$ on 1D chain | `[propext, Quot.sound]` |
| | `matchgate_1D_vs_grid_2D_crossing_synthesis` | 1D `fSWAP` matchgate + cut $1$ vs. 2D `SWAP`/`CZ` defect + $\Omega(L)$ cut | `[propext, Quot.sound]` |
| **Part 3** | `matPerm_eq_matDet_of_char_two` | $(1 + 1 : R) = 0 \implies \mathrm{matPerm}\,A = \mathrm{matDet}\,A$ | `[propext, Quot.sound]` |
| | `matPerm_eq_matDet_gf2` | Concrete `GF2Ring` collapse $\mathrm{matPerm}\,A = \mathrm{matDet}\,A$ | `[propext, Quot.sound]` |
| | `matPerm_allOnes_eq_factorial` | $\mathrm{matPerm}(J_N) = N!$ over every `CommRingOps R` | `[propext, Quot.sound]` |
| | `matDet_allOnes_eq_zero` | $\mathrm{matDet}(J_{m+2}) = 0$ over every `CommRingOps R` | `[propext, Quot.sound]` |
| | `matPerm_ne_matDet_allOnes_ordered` | $\mathrm{matPerm}(J_{m+2}) \ne \mathrm{matDet}(J_{m+2})$ over any ordered ring | `[propext, Quot.sound]` |
| | `matPerm_ne_matDet_int_2x2` / `3x3` | Explicit $2 \ne 0$ ($J_2$) and $6 \ne 0$ ($J_3$) over `Int` and `DyadicQ` | `[propext, Quot.sound]` |
| | `polya_2x2_signed_det_eq_perm` | $\det(\mathrm{polyaSign2} \odot A) = \mathrm{matPerm}\,A$ on $2 \times 2$ | `[propext, Quot.sound]` |
| | `polya_3x3_no_hadamard_det_eq_perm` | No $S \in M_3(R)$ satisfies $\det(S \odot B) = \mathrm{perm}(B)$ on $\{0,1\}$ $S_3$ matrices | `[propext, Quot.sound]` |
| | `evalFormal_boolean_eq_multilinearize` | $P(\mathrm{boolVal}\,b) = (\mathrm{multilinearize}\,P)(\mathrm{boolVal}\,b)$ | `[propext, Quot.sound]` |
| | `multilinear_poly_unique_on_cube` | Multilinear $Q|_{B^n} \equiv 0 \implies Q = 0$ (Möbius uniqueness) | `[propext, Quot.sound]` |
| | `evalBoolPoly_eq_iff_multilinearize_eq` | $\mathrm{evalBoolPoly}\,P = \mathrm{evalBoolPoly}\,Q \iff \mathrm{multilinearize}\,P = \mathrm{multilinearize}\,Q$ | `[propext, Quot.sound]` |
| | `idempVanishPoly_nonzero_formal_yet_zero_on_cube` | $2^{m+1}$ formal monomials & $P(2,\dots,2) = 2^{m+1} > 0$, yet $P|_{B^{m+1}} \equiv 0$ | `[propext, Quot.sound]` |
