# Secret-GL(2m, F_2) White-Box Extremal Recovery, Dillon PS_ap vs. Kasami Cryptanalysis, and Kloosterman Non-Clifford Scrambling

This note summarizes the mechanized theorems in `lean/PvPCore/ScrambledExtremalAndKloosterman.lean` and the accompanying Rust cryptanalysis and spectral benchmarks in `rust/src/psap_kloosterman_frontier.rs` and `rust/tests/test_psap_kloosterman_frontier.rs`.

---

## 1. Coordinate-Free Secret-GL(2m, F_2) Extremal Recovery (Lean 4)

Earlier formalizations in `PvPCore.Width3ExtremalForrelation` proved single-query extremal recovery (`w3ef_mm_subspace_single_query_break`) only in unscrambled standard coordinates `(x_1, x_2)` and with an explicit complementary coset-balance hypothesis `hBalOther`. The module `PvPCore.ScrambledExtremalAndKloosterman` closes both gaps constructively (`Classical.choice`-free, zero `sorryAx`, zero `Lean.ofReduceBool`):

1. **Contragredient Bent Dual Transformation (`sek_affine_scrambled_bent_dual`):**
   For any bent function `f` on `n = m + m` bits with Walsh dual `fDual`, any mutually inverse pair `(A, Ainv)` over `F_2`, shift `b`, linear mask `c`, and constant `d`, the scrambled function
   $$F(z) = f(A z \oplus b) \oplus \langle c, z \rangle \oplus d$$
   is bent with exact dual
   $$F_{\mathrm{dual}}(w) = f_{\mathrm{dual}}\big(A^{-\top}(w \oplus c)\big) \oplus \langle b, A^{-\top}(w \oplus c) \rangle \oplus d.$$

2. **Automatic Parseval Coset-Balance (`sek_bent_affine_on_m_plane_forces_other_cosets_balanced`):**
   Suppose `F` is bent on `n = m + m` bits and affine on any secret affine `m`-plane `z_0 + E(u, 0)` (with invertible frame `E in GL(2m, F_2)`, constant `alpha`, and slope `l`):
   $$F\big(z_0 \oplus E(u, 0)\big) = \alpha \oplus \langle l, u \rangle \qquad \forall u \in \mathbb{F}_2^m.$$
   Summing `W_F(E^{-T}(l, t))^2 = 2^{2m}` over all `t in F_2^m` gives `2^{3m}` by bentness, while Parseval orthogonality over `t` equals `2^m \sum_{v \in \mathbb{F}_2^m} C(v)^2`, where `C(v)` is the `l`-twisted sum on the `v`-th coset `z_0 + E(u, v)`. Because `C(0)^2 = 2^{2m}` already saturates the budget, every non-zero coset `v \neq 0` satisfies `C(v) = 0` automatically over `Int`, eliminating `hBalOther` as a hypothesis.

3. **Coordinate-Free Single-Query Extremal Break (`sek_secret_flat_m_plane_single_query_break`):**
   For any extremal Forrelation pair `(F, G)` with `G(w) = fDual(w) \oplus \sigma`, setting `y* = E^{-T}(l, 0)` yields `fDual(y*) = \alpha \oplus \langle z_0, y* \rangle` and recovers the global sign bit
   $$\sigma = \alpha \oplus \langle z_0, y* \rangle \oplus G(y*)$$
   in a single evaluation of `G(y*)`. This applies uniformly to scrambled Maiorana-McFarland `M#`, scrambled Dillon `PS_ap`, and any normal bent function once a single flat affine `m`-plane is recovered.

4. **GL(n, F_2) Covariance of Derivatives, Subspaces, Cubic Kernels, and Extended Derivations:**
   - `sek_gl_iterDeriv_covariant_ge_2` and `sek_gl_derivative_degree_invariance`: every iterated derivative of order `k >= 2` annihilates the affine modulation `<c, z> + d` and transforms covariantly under `A`, certifying `V_{k+1}(F) = A^{-1}(V_{k+1}(f))`.
   - `sek_gl_second_derivative_kernel_covariance`: for cubic `f`, the trilinear slice kernel satisfies `ker(M_F(r)) = A^{-1}(ker(M_f(A r)))`, proving exact `GL(n, F_2) \ltimes F_2^n` + affine-modulation invariance of `Corank2-KernelRankHarvest` ranks.
   - `sek_gl_extDerivAlgebra_covariance` and `sek_scalar_symmetry_shift_equation`: for any `m >= 2` and `deg(f) <= m`, the top-degree `m`-form `T_F` is completely independent of `(b, c, d)`, its extended derivation algebra satisfies `(B, c) in der_ext(T_F) iff (A B A^{-1}, c) in der_ext(T_f)`, and any linear symmetry `M` of `f` (`f(M u) = f(u)`) linearizes the secret shift `z_0 = A^{-1} b` via `F(z_0 + M_A u) + F(z_0 + u) = <c, M_A u + u>` for `M_A = A^{-1} M A`.

---

## 2. Projective-Spread Cryptanalysis of Scrambled Dillon PS_ap vs. Kasami

### 2.1 Why Naive Centroids Fail and Why the Extended Derivation Lie Algebra Succeeds

For an affine-scrambled and affine-modulated Dillon partial-spread bent function
$$F(z) = g(x \cdot y^{2^m - 2}) \oplus \langle c, z \rangle \oplus d, \qquad (x, y) = A z \oplus b \in \mathbb{F}_{2^m}^2,$$
with balanced nonlinear `g : F_{2^m} -> F_2` (`g(0) = 0`), the function sits outside the completed Maiorana-McFarland class `M#` (`dim(V_2) = 0`), defeating both `LinearChain-DicksonArf` and cubic `Corank2-KernelRankHarvest`.

Let `T = D^m F_m` be the alternating `m`-form defined by the top-degree homogeneous component `F_m` of the opaque ANF of `F`.

- **Naive Centroid Collapse:** Testing the centroid equations `T(B u, v, w_3, ..., w_m) = T(u, B v, w_3, ..., w_m)` yields only the trivial 1-dimensional algebra `{0, I}` on both Dillon `PS_ap` and Kasami, because `T` is not `F_{2^m}`-multilinear in a single Frobenius embedding.
- **Extended Derivation Lie Algebra Recovery:** Define the purely linear homogeneous system in `n^2 + 1` variables over `F_2`:
  $$\mathfrak{der}_{\mathrm{ext}}(T) := \left\{ (B, c) \in \mathbb{F}_2^{2m \times 2m} \times \mathbb{F}_2 \;\middle|\; \sum_{j=1}^m T(v_1, \dots, B v_j, \dots, v_m) = c \cdot T(v_1, \dots, v_m) \right\}.$$
  Because `f(zeta x, zeta y) = f(x, y)` for all `zeta in F_{2^m}^*`, every degree-`m` monomial of `f_m` over `F_{2^m}` selects exactly one linear factor from each of the `m` Frobenius blocks `(x^{2^k}, y^{2^k})`, `k = 0, ..., m - 1`. Consequently, every conjugated field scalar `M_beta = A^{-1} (\beta I_2) A` (`beta in F_{2^m}`) acts on `T` by the eigenvalue sum `\sum_{k=0}^{m-1} \beta^{2^k} = \mathrm{Tr}_{\mathbb{F}_{2^m}/\mathbb{F}_2}(\beta) in F_2`, placing the entire `m`-dimensional commutative field algebra
  $$\mathcal{E} = \{ A^{-1} (\beta I_2) A : \beta \in \mathbb{F}_{2^m} \} \cong \mathbb{F}_{2^m}$$
  inside `\mathfrak{der}_{\mathrm{ext}}(T)` with scalar `c = \mathrm{Tr}(\beta)`.

### 2.2 Attack Pipeline (`psap_ext_deriv_attack`; cost relative to the input size is discussed in 2.4)

1. Solve the linear system for `\mathfrak{der}_{\mathrm{ext}}(T)` directly from the degree-`m` monomials of `F`.
2. Extract the Lie center `Z = Center(\mathfrak{der}_{\mathrm{ext}}(T))` and apply characteristic-2 Frobenius squaring `\Phi(B) = B^2` (which is `F_2`-linear on any commutative algebra in characteristic 2). This eliminates any nilpotent radical and projects onto the semisimple field `\mathcal{E} \cong \mathbb{F}_{2^m}`.
   - For `m = 5` (`n = 10`) and `m = 6` (`n = 12`), `\mathfrak{der}_{\mathrm{ext}}(T) = Z = \mathcal{E}` already has exact dimension `m` on 100 percent of tested random instances (`8/8` at `m = 5`, `4/4` at `m = 6`).
   - At the minimal dimension `m = 4` (`n = 8`), where `\binom{8}{4} = 70` is close to `8^2 = 64`, generic instances have `dim(\mathfrak{der}_{\mathrm{ext}}) = 5` (abelian, collapsing to exact `\mathcal{E}` of dimension `4` after one Frobenius squaring), while rare accidental Lie symmetries (`dim = 9` or `17`) expose a rank-4 nilpotent central element `N in ker(\Phi|_Z)` whose kernel `ker(N)` is directly an exact flat spread 4-plane `L_\alpha`.
3. **Shift Recovery:** Pick any `M in \mathcal{E} \setminus \{0, I\}` with `M + I` invertible. Setting `\delta = (M + I) z_0`, the difference `F(u + \delta) + F(M^{-1} u)` is affine by `sek_scalar_symmetry_shift_equation`, so its degree-`(m - 1)` component vanishes identically:
   $$(D_\delta F_m)_{m-1}(u) = \big(F(u) \oplus F(M^{-1} u)\big)_{m-1}.$$
   Evaluating the right-hand side directly on `(m - 1)`-subsets via submask XOR yields a full-rank `2m`-variable linear system for `\delta`, recovering the exact secret affine origin `z_0 = (M + I)^{-1} \delta`.
4. **Flat Spread Plane and Single-Query Break:** For any nonzero `v in F_2^{2m}`, the orbit `L(v) = \mathcal{E} \cdot v` is an exact spread `m`-subspace `L_\alpha`, which is `F`-affine on `z_0 + L(v)` for the `2^{m-1} + 1` slopes with `g(\alpha) = 0` (density `> 1/2`). Solving `\langle u_i, y* \rangle = F(z_0) \oplus F(z_0 \oplus u_i)` and making one query `G(y*)` recovers `\sigma = F(z_0) \oplus \langle z_0, y* \rangle \oplus G(y*)`.
   The probe vectors `v` come from `frob_orbit_probe_vectors`: `32` deterministic pseudo-random nonzero vectors first (each lands on an affine plane with probability `> 1/2`), then an exact transversal of the `2^m + 1` spread members. With `E_0 = \mathcal{E} e_0` and `u_0 \notin E_0` from pivot completion, every other member `L` satisfies `L \oplus E_0 = F_2^{2m}` and so meets the coset `u_0 + E_0` in exactly one point; `\{e_0\} \cup (u_0 + E_0)` therefore hits every member (checked at `n = 10, 12` by `test_psap_frob_spread_transversal_meets_every_member_n10_n12`). This replaces the earlier scan over all `2^n - 1` nonzero `v`. Verifying a candidate plane (`verify_affine_on_plane`) costs `2^m` ANF evaluations.

### 2.3 Empirical Separation: Maiorana-McFarland vs. Dillon PS_ap vs. Kasami

Measured by `cargo test --release --test test_psap_kloosterman_frontier`:

| Family | `n` | `deg` | `dim(V_2)` | `dim(Cent)` | `dim(der_ext)` | `dim(Z)` | `dim(Frob(Z))` | `z_0` rec. | 1-query break |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :---: | :---: |
| Girish-Servedio `M#` | 10 | 4 | 5 | 61 | 76 | 1 | 1 | no | via `V_2` |
| Gold-APN cubic `M#` | 10 | 3 | 0 | 1 | 21 | 1 | 1 | no | via Corank-2 |
| Dillon `PS_ap` | 8 | 4 | 0 | 1 | 5 | 5 | 4 | yes | **yes** (15/15 non-`M#`) |
| Dillon `PS_ap` | 10 | 5 | 0 | 1 | 5 | 5 | 5 | yes | **yes** (8/8) |
| Dillon `PS_ap` | 12 | 6 | 0 | 1 | 6 | 6 | 6 | yes | **yes** (4/4) |
| Kasami (`k = 3`) | 8 | 4 | 0 | 1 | 9 | 4 | 2 | yes | **yes** (normal at `n = 8`) |
| Kasami (`k = 3`) | 10 | 4 | 0 | 1 | **2** | **2** | **2** | yes (`F_4`) | **no** (escapes) |
| Kasami (`k = 5`) | 12 | 6 | 0 | 1 | **2** | **2** | **2** | yes (`F_4`) | **no** (escapes) |

Key structural takeaway for Kasami (`K(z) = Tr(\lambda (A z + b)^{2^{2k} - 2^k + 1}) + <c, z> + d`):
- At `n = 8` (`k = 3`), Kasami bent functions are normal (every instance admits affine 4-planes), and the nilpotent centralizer branch of `psap_ext_deriv_attack` breaks scrambled Kasami in 1 query.
- At `n = 10` (`k = 3`) and `n = 12` (`k = 5`), `\gcd(2^{2k} - 2^k + 1, 2^n - 1) = 3` induces only the constant-size subfield symmetry `\mathbb{F}_4 \subset \mathbb{F}_{2^n}`, so `\mathfrak{der}_{\mathrm{ext}}(T)` collapses to dimension `2` regardless of `m`. While `M_\omega \in \mathbb{F}_4 \setminus \mathbb{F}_2` still permits linear recovery of the secret shift `z_0 = A^{-1} b`, its orbits have dimension `2 < m`, leaving `A in GL(n, F_2)` and the extremal sign bit `\sigma` unbroken. Scrambled Kasami for `n >= 10` therefore survives all three white-box algebraic attacks (`LinearChain-DicksonArf`, `Corank2-KernelRankHarvest`, and `psap_ext_deriv_attack`). (It does not survive the dedicated `F_4`-symmetry and `stab(Q_K^even)` attacks of `rust/src/kasami_jet_crypt.rs`.)

### 2.4 Complexity Model: Degree-`m` Expanded ANFs Are Not a `poly(n)`-Size Input

Every family in the table above except the Maiorana-McFarland references has degree `m = n / 2` (Kasami `k = 3` at `n = 8` is the exception at degree `4 = m`). A dense expanded ANF of degree `m` has `S = \Theta(\binom{n}{n/2}) = \Theta(2^n / \sqrt{n})` monomials. On such input, a fast Moebius transform plus a fast Walsh-Hadamard transform computes `W_F(0)` in `O(n 2^n) = \tilde{O}(S)` time, quasilinear in the input length, and one query `G(0)` then yields `\sigma`. So `psap_ext_deriv_attack` is not a stronger attack than the FWHT in the expanded-ANF model: its linear algebra is polynomial in `S`, and its plane search uses `O(2^{n/2}) = O(\sqrt{S})` ANF evaluations. What it shows is structural: once the top-degree form `F_m` is in hand, `PS_ap` (and Dobbertin Niho, see `notes/kasami_frobenius_jet_cryptanalysis.md`) leak `\mathfrak{der}_{\mathrm{ext}}` symmetries that locate a flat `m`-plane without any transform of the full truth table.

A `poly(n)`-size white-box instance of a degree-`n/2` bent family has to be given as an opaque Boolean circuit `C_F \in P/poly`. In that model, extracting `F_m` from `C_F` is itself not known to be possible in `poly(n)` time, so none of the invariants of this section is known to be computable there. Payne `H`-class hyperovals sit at the same degree, with trivial `\mathfrak{der}_{\mathrm{ext}} = \mathrm{span}\{I\}` and trivial `stab(Q_F) = \mathfrak{gl}(n)`, while remaining `J_2^{(6)}`-distinguishable from random degree-`m` polynomials. The only family here with a genuinely `poly(n)` expanded ANF and a `poly(n)` break is constant-degree Kasami (degree `k + 1`, `S = O(n^{k+1})`), treated in `notes/kasami_frobenius_jet_cryptanalysis.md`. In particular, the "escapes" entries for Kasami in the table refer only to `psap_ext_deriv_attack`; the `F_4`-symmetry break of that note handles them.

---

## 3. Kloosterman / Weil Non-Clifford Scrambling vs. Heavy-Tail Bad Sets

### 3.1 Mechanized `c = 4` Separation (`F_{16}`)

In `PvPCore.ScrambledExtremalAndKloosterman`, we formalize general finite-field inversion involutions (`sek_field_inv_involutive`), certify `x \mapsto x^{2^c - 2}` (with `0 \mapsto 0`) on `F_8` and `F_{16}` (`sek_gf2c_pow_inv_bijection`), certify exact orthogonality and the Weil entry bound `|16 (W_\alpha)_{u, v}| <= 8 = 2 \sqrt{16}` for all `(u, v) \neq (t_\alpha, 0)` (`sek_kloosterman16_pure_weil_bound`), and prove via exact integer Sylvester-Lagrange square completion (`sek_quad4_nonneg_of_sylvester`):

- **Clifford/Hadamard Saturation vs. Single Bent-Modulated Kloosterman (`sek_kloosterman_c4_beats_stabilizer_retention`):**
  On the Lagrangian affine 2-plane `B_Lag = {0, 3, 12, 15}`, `H^{\otimes 4}` achieves exact operator norm `1`, whereas for every one of the `140` affine 2-planes `B \subset F_2^4`, the bent-modulated Kloosterman unitary `W_bent = H^{\otimes 4} D_q U_inv H^{\otimes 4}` (`q(x) = x_0 x_2 \oplus x_1 x_3`) satisfies
  $$\|\Pi_B W_{\mathrm{bent}} \Pi_B\|_{\mathrm{op}}^2 \le \frac{105}{128} \approx 0.8203 < 1 \qquad (\|\cdot\|_{\mathrm{op}} \le 0.9057).$$
- **4-Element Pure Kloosterman Basis Family (`sek_kloosterman_c4_basis_family_three_quarters`):**
  For every affine 2-plane `B \subset F_2^4`, at least one canonical basis multiplier `\alpha \in \{1, 2, 4, 8\}` satisfies
  $$\|\Pi_B W_\alpha \Pi_B\|_{\mathrm{op}}^2 \le \frac{3}{4} \qquad \Big(\|\cdot\|_{\mathrm{op}} \le \frac{\sqrt{3}}{2} \approx 0.8660\Big).$$

### 3.2 Scaling Benchmarks (`c = 6, 8, 10, 12`) and Adversarial Counterexample Analysis

Using matrix-free `O(c 2^c)` symmetric Lanczos singular-value computation (`test_kloosterman_heavy_tail_stabilizer_and_adversarial_benchmarks`), we obtain:

| `c` | Weil `2 \cdot 2^{-c/2}` | `max_{off} |W_\alpha|` | `max |W_bent|` | `H^{\otimes c}` Lag | Lag `min_S W_\alpha` | Lag `W_bent` | Union2 `min_S` | Subfield single `W_\alpha` | Subfield `min_S` | Subfield `W_bent` |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 6 | 0.2500 | 0.2500 | 0.4375 | 1.0000 | 0.5946 | 0.6447 | 0.8126 | 1.0000 | 0.5000 | 0.5768 |
| 8 | 0.1250 | 0.1250 | 0.2656 | 1.0000 | 0.4380 | 0.4779 | 0.6205 | 1.0000 | 0.3536 | 0.4689 |
| 10 | 0.0625 | 0.0625 | 0.1484 | 1.0000 | 0.3174 | 0.3589 | 0.4630 | 1.0000 | 0.2500 | 0.3223 |
| 12 | 0.0312 | 0.0312 | 0.0674 | 1.0000 | 0.2280 | 0.2425 | 0.3273 | 1.0000 | 0.1768 | 0.2393 |

Simulated `LMT00` heavy-tail bad sets (Marchenko-Pastur Haar reference `2\sqrt{\delta(1 - \delta)}`: `0.8660` at `\delta = 1/4`, `0.6614` at `1/8`, `0.4841` at `1/16`) and greedy adversarial singular-subspace probes:

| `c` | LMT `\delta=1/4` (`min_S` / `W_bent`) | LMT `\delta=1/8` (`min_S` / `W_bent`) | LMT `\delta=1/16` (`min_S` / `W_bent`) | Adv `|B|=\sqrt{N}` on `W_1` | Crushed by `min_S W_\alpha` | Adv `|B|=\sqrt{N}` on `W_bent` | Adv `\delta=1/8` on `W_bent` | Crushed by `min_S W_{bent,\alpha}` |
| ---: | :---: | :---: | :---: | ---: | ---: | ---: | ---: | ---: |
| 6 | 0.7851 / 0.8539 | 0.5261 / 0.6243 | 0.3176 / 0.3166 | 0.7450 | 0.5624 | 0.8061 | 0.7526 | 0.5259 |
| 8 | 0.8167 / 0.8023 | 0.6035 / 0.6637 | 0.4280 / 0.4603 | 0.6237 | 0.4105 | 0.6541 | 0.8192 | 0.6045 |
| 10 | 0.8219 / 0.8420 | 0.6270 / 0.6375 | 0.4461 / 0.4677 | 0.5311 | 0.3009 | 0.5358 | 0.8424 | 0.6256 |
| 12 | 0.8291 / 0.8391 | 0.6306 / 0.6474 | 0.4571 / 0.4573 | 0.4133 | 0.2266 | 0.4186 | 0.8463 | 0.6299 |

### 3.3 Assessment of the `\sqrt{D}` Barrier and Exact Obstructions

1. **Exact Traps for Any Single Pure Linear-Phase Kloosterman Unitary `W_\alpha`:**
   - *Spike trap:* Since `U_inv` fixes `|+>^{\otimes c}`, `(W_\alpha)_{t_\alpha, 0} = 1`, giving `\|\Pi_B W_\alpha \Pi_B\|_{\mathrm{op}} = 1` on the 2-element set `B = \{0, t_\alpha\}`.
   - *Subfield trap:* For even `c`, the subfield `F_{2^{c/2}} \subset F_{2^c}` is closed under inversion, so whenever `t_\alpha \in F_{2^{c/2}}^\perp`, `W_\alpha` maps `F_{2^{c/2}}^\perp` onto itself with exact operator norm `1.0000` (column `Subfield single W_\alpha`).
   - Both traps are eliminated simultaneously either by bent quadratic modulation (`W_bent`, zero unit spikes, zero subfield traps) or by selecting `\alpha` from the `c`-element canonical basis family `S = \{2^0, \dots, 2^{c-1}\}` (exact `2^{(2-c)/4} = \sqrt{2} N^{-1/4}` decay on `F_{2^{c/2}}^\perp`).
2. **Stabilizer & `LMT00` Heavy-Tail Behavior:**
   On all tested Lagrangian stabilizer bad sets (`|B| = \sqrt{N}`) and unions of two stabilizer planes, Kloosterman scrambling breaks the Clifford norm-1 obstruction with clean `\Theta(N^{-1/4}) = \Theta(\sqrt{|B|/N})` decay, and on `LMT00` heavy-tail bad sets of constant density `\delta \in \{1/4, 1/8, 1/16\}` it matches the Marchenko-Pastur free-probability limit `2\sqrt{\delta(1 - \delta)}`.
3. **Adversarial General-Set Counterexamples vs. Oblivious `O(c)`-Element Families:**
   Against a **single fixed** unitary (`W_1` or `W_bent`), greedy alternating singular-subspace selection constructs general bad sets of size `D = \sqrt{N}` or density `1/8` that exceed the Haar limit (`0.4186` vs. `0.2500` at `c = 12, D = 64`; `0.8463` vs. `0.6614` at `c = 12, \delta = 1/8`). Thus no single fixed Kloosterman unitary uniformly achieves Haar contraction against adaptive worst-case subsets `B`. However, for any fixed oblivious bad set `B` (including those adversarially constructed against `W_1` or `W_bent`), minimizing over the `c`-element basis family `S` immediately restores contraction below the Haar Marchenko-Pastur bound (`0.2266 < 0.2500` and `0.6299 < 0.6614` at `c = 12`).
