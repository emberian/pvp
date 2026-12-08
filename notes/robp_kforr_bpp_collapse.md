# Poly-Width Permuted ROBP k-Forrelation: PromiseBPP Collapse at k in {2, 3}, the k = 4 Sign-Problem Wall, Poly-k PromiseBQP-Completeness, and Derandomization Barriers

**Artifacts:**
- Lean 4 mechanization (3,590 lines, 33/33 audited theorems strictly `[propext, Quot.sound]`, zero `Classical.choice`, zero `sorryAx`, zero `Lean.ofReduceBool`): [`lean/PvPCore/ROBPForrelationBPPCollapse.lean`](../lean/PvPCore/ROBPForrelationBPPCollapse.lean)
- Axiom verification entries: [`lean/PvPCore/AxiomAudit.lean`](../lean/PvPCore/AxiomAudit.lean)
- Zero-dependency Rust engine (`I256` stack arithmetic, exact `O(N w)` Walsh evaluator, `O(N w^2)` Van den Nest doubled-transfer Fourier sampler, median-of-means `PromiseBPP` estimators, `k = 4` variance and derandomization probes): [`rust/src/robp_kforr_bpp.rs`](../rust/src/robp_kforr_bpp.rs)
- Release integration test and benchmark suite (7/7 passing in 1.10 s, 0 warnings, 0 external crates): [`rust/tests/test_robp_kforr_bpp.rs`](../rust/tests/test_robp_kforr_bpp.rs)

---

## 1. Prior-Art Attribution and Main Dichotomy

This work settles the constant-gap (`± 1 / poly(n)`) complexity of white-box `k`-Forrelation for polynomial-width permuted Read-Once Branching Programs (ROBPs), resolving the open question left by the width-4 `GapP`-completeness phase transition for exact/exponentially-scaled `2`-Forrelation in [`notes/permuted_robp_forrelation_findings.md`](permuted_robp_forrelation_findings.md).

- **Prior art credited explicitly:**
  - Computationally tractable (CT) states, sequential bit-by-bit Fourier sampling, and importance-sampled quantum overlap estimation follow **Van den Nest (`arXiv:0911.1624`)** and **Schwarz–Van den Nest (`arXiv:1210.0974`)**.
  - The universal `{H, Z, CZ, CCZ}` to `k`-fold Forrelation compilation follows **Aaronson–Ambainis (`STOC 2015`)** as formalized in `PvPCore.WhiteBoxForrelation`.
  - Bounded-degree polynomial PRGs follow **Viola (`2009`, sum of `d` small-bias generators)**; single-order and unordered ROBP PRGs follow **Nisan (`1992`)** and **Forbes–Kelley (`FOCS 2018`)**; local lightcone quantization follows **Fenner–Green–Homer–Zhang (`quant-ph/0312209`, *Theory of Computing* 2005)**.
- **New contributions established here:**
  1. **Unconditional `PromiseBPP` collapse for `k in {2, 3}` at arbitrary polynomial ROBP width `w = poly(n)` and arbitrary wire permutations:**
     - `WB-2-FORR(poly-width permuted ROBP, arbitrary P/poly)` lies in `PromiseBPP` via exact `O(n w)` Walsh transfer evaluation and exact Parseval unit second moment (`E[X^2] = 1`).
     - `WB-3-FORR(poly-width permuted ROBP, arbitrary P/poly, poly-width permuted ROBP)` also lies in `PromiseBPP` via Van den Nest doubled-transfer Fourier sampling (improved from `O(n w^4)` to `O(n w^2)` via a rank-1 suffix-Gram backward recurrence) and exact `W(f_1, y)^2` denominator cancellation (`E[Z^2] <= 1`).
  2. **Constant-gap `PromiseBQP`-completeness at `k = poly(n)` even for unpermuted width-2 (hence width-3 and width-4) ROBPs:**
     - Every `Junta3Gate` (`const0`, `Z`, `CZ`, `CCZ`) is computed by an unpermuted width-2 ROBP, so every `CircuitCode n` Loschmidt echo compiles into `<= 13 + 24 * c.length` width-2 (and width-3 / width-4) ROBP layers at scale `1` (zero folding decay, constant gap `± 1/3`).
  3. **Exact identification of `k = 4` as the CT-state sign-problem wall:**
     - Exact reduction `Phi_4(b_m, f_2, f_3, b_m) = Phi_2(b_m xor f_2, b_m xor f_3)` embedding `ROBP_4 xor ROBP_4` `2`-Forrelation inside width-4 `4`-Forrelation, accompanied by an exact `2^n` second-moment barrier across uniform, CT-product, arbitrary joint `(y, z)`, and nested estimators, plus order-independent `2^{Omega(sqrt(N))}` ROBP width blowup of `ROBP_4 xor ROBP_4` on the 2D brickwall lattice.
  4. **Sharp derandomization boundary for width-4 permuted ROBP `2`-Forrelation (`PromiseBPP` vs. `PromiseP`):**
     - Unconditional impossibility of fooling the raw estimator `X(y)` with any PRG of seed length `< n/2` (even at width 2), exact failure of `2^{-n/2}`-biased distributions (`S_0`) and exact `(sqrt(2n) - 1)`-wise independent self-dual Reed–Muller codes (`RM(r, 2r+1)`) even in the zero-spike bent regime, contrasted with deterministic `PromiseP` derandomization for bounded-degree width-4 ROBPs via Viola (2009).

---

## 2. Complexity Landscape Across `k` and ROBP Width `w`

| Regime (Additive Gap `± 1 / poly(n)`, Arbitrary Wire Permutations) | Complexity / Status | Mechanism | Lean 4 Certificate |
| :--- | :--- | :--- | :--- |
| `k = 1`, width `w = poly(n)` | Exact in `P` (`O(n w)`) | Single-layer transfer DP (`y = 0`) | `robpk_permuted_walsh_eq_transfer_prod` |
| `k = 2`, same order or width `w_1 = 2`, any `w_2 = poly(n)` | Exact in `L` / `GapL` | Kronecker transfer / `(n+1)`-term rank-1 tensor | `PermutedROBPForrelation.lean` |
| **`k = 2`, width `w_1 = poly(n)` permuted ROBP vs. arbitrary `P/poly` `g`** | **Unconditionally in `PromiseBPP`** | `O(n w)` Walsh transfer + Parseval `E[X^2] = 1` + Chebyshev | `robpk_2forr_estimator_second_moment_eq_one`, `robpk_2forr_chebyshev_sample_bound` |
| **`k = 3`, `(poly-ROBP, arbitrary P/poly, poly-ROBP)`** | **Unconditionally in `PromiseBPP`** | `O(n w^2)` doubled-transfer Fourier sampler + `W_1^2` cancellation (`E[Z^2] <= 1`) | `robpk_doubled_marginal_eq_quad_form`, `robpk_3forr_importance_second_moment_le_one`, `robpk_3forr_chebyshev_sample_bound` |
| **`k = 4`, four width-4 permuted ROBPs** | **Open (`PromiseBPP` vs. `PromiseBQP`); breaks CT-state, ROBP, Clifford, and FGHZ barriers** | `Phi_4(b_m, f_2, f_3, b_m) = Phi_2(b_m xor f_2, b_m xor f_3)`; exact `2^n` `(y, z)` sign-problem wall | `robpk_4forr_bent_reduction`, `robpk_4forr_bent_l1_sign_problem` |
| **`k = poly(n)`, unpermuted width-2 (hence width-3 / width-4) ROBPs** | **Constant-gap `PromiseBQP`-complete** | `Junta3Gate -> ROBP m 2` + scale-`1` Aaronson–Ambainis echo compiler | `robpk_poly_kforr_width2_universal`, `robpk_poly_kforr_width3_universal` |

---

## 3. Lean 4 Mechanization Inventory

All 33 flagship theorems in [`lean/PvPCore/ROBPForrelationBPPCollapse.lean`](../lean/PvPCore/ROBPForrelationBPPCollapse.lean) compile with zero warnings under `lake build` (84 jobs) and depend strictly on `[propext, Quot.sound]` (zero `Classical.choice`, zero `sorryAx`, zero `Lean.ofReduceBool`):

1. **Exact `O(n w^2)` Permuted ROBP Walsh Transfer Matrix:**
   - `robpk_permuted_walsh_eq_transfer_prod`: for any `P : ROBP n w`, any wire bijection `(σ, σ_inv)`, and any `y : Fin n -> Bool`, `boolWalshInt (robpk_permEval P σ) y` equals the native-order `n`-step `w x w` transfer-matrix product `∏_t (A^{(t)}_0 + bsign(y (σ t)) A^{(t)}_1)` contracted against `bsign ∘ P.accept`.
   - `robpk_walshTransferProd_row_l1_le`, `robpk_walshTransferProd_entry_abs_le`: every row of the transfer product has `L_1` norm at most `2^n`, certifying that all intermediate entries fit in signed `(n + 2)`-bit integer arithmetic.

2. **`2`-Forrelation Uniform-`y` Parseval Collapse (`PromiseBPP`):**
   - `robpk_2forr_estimator_expectation`: `cubeSum X_int = phaseSum (forrelationPhase f g)` and `(1/sqrt(2))^{3n} * cubeSum X_int = twoForrAmplitude f g`.
   - `robpk_2forr_estimator_second_moment_eq_one`: `cubeSum (fun y => X_int y * X_int y) = 2^{2n}` (exact unit second moment `E[(2^{-n/2} X_int)^2] = 1` for arbitrary `f` and `g`, independent of `n`, `w`, `σ`, and Fourier sparsity).
   - `robpk_2forr_estimator_variance_int`: `∑_y (2^n X_int(y) - S)^2 = 2^n (2^{3n} - S^2) <= 2^{4n}`.
   - `robpk_2forrBadBatch_iff_dyadic` and `robpk_2forr_chebyshev_sample_bound`: exact `B`-sample i.i.d. Chebyshev bound `B * num_bad_batches * ε_num^2 <= 2^{n * B} * ε_den^2` in integer arithmetic, linked by equivalence to the `DyadicQ` empirical-mean error threshold.

3. **`3`-Forrelation Doubled Transfer-Matrix Fourier Sampler and Exact Denominator Cancellation (`PromiseBPP`):**
   - `robpk_threeForrSum_eq_walsh_sum`, `robpk_kForrAmplitude_three`: proves `kForrAmplitude [f1, f2, f3] = 2^{-2n} ∑_y W(f1, y) (-1)^{f2(y)} W(f3, y)`.
   - `robpk_doubled_transfer_marginal_exact`, `robpk_permuted_doubled_marginal_exact`, `robpk_doubled_marginal_nonneg`: proves that suffix sums `∑_{y_suff} W(P, y_pref ++ y_suff)^2` factor as the `w^2 x w^2` Kronecker transfer product of `M_t(y_t) ⊗ M_t(y_t)` (prefix) and `2 * (A^{(t)}_0 ⊗ A^{(t)}_0 + A^{(t)}_1 ⊗ A^{(t)}_1)` (marginalized suffix), with cross terms cancelling via `1 + (-1) = 0`.
   - `robpk_doubled_marginal_eq_quad_form`: tightens the doubled-transfer contraction to the `O(n w^2)` rank-1 quadratic form `u^T V_k u` where `u` is the width-`w` prefix Walsh vector and `V_k` satisfies the backward deterministic-transition recurrence `V_k[a, b] = 2 * (V_{k+1}[step 0 a, step 0 b] + V_{k+1}[step 1 a, step 1 b])`.
   - `robpk_3forr_importance_prob_sum_eq_one`, `robpk_3forr_importance_expectation`, `robpk_3forr_importance_second_moment_le_one`, `robpk_3forr_chebyshev_sample_bound`: over the constructive exact rational field `PvPCore.ExactRat` (`lean/PvPCore/ExactRat.lean`), defines `P_1(y) = W(f1, y)^2 / 2^{2n}` and `Z(y) = (-1)^{f2(y)} W(f3, y) / W(f1, y)` on `W(f1, y) ≠ 0` (and `0` outside the support), proves exact unbiasedness `∑ P_1 Z = Phi_3`, exact `W(f1, y)^2` denominator cancellation `∑ P_1 Z^2 = 2^{-2n} ∑_{W_1 ≠ 0} W(f3, y)^2 <= 1`, and the `B`-sample `P_1^{otimes B}` Chebyshev bound `B * ε^2 * Pr_{P_1^{otimes B}}[bad] <= 1`.

4. **Poly-Fold (`k = poly(n)`) Width-2 / Width-3 / Width-4 Constant-Gap `PromiseBQP`-Completeness:**
   - `robpk_junta3ToROBP2_eval`, `robpk_width3_toffoli_phase_robp_eval`: constructs unpermuted width-2 (and embedded width-3 / width-4) ROBPs for every `Junta3Gate m` (`const0`, `Z`, `CZ`, `CCZ`).
   - `robpk_poly_kforr_width2_universal`, `robpk_poly_kforr_width3_universal`: compiles every `CircuitCode n` and Loschmidt echo `echoCircuit c q` into `<= 13 + 24 * c.length` width-2 (and width-3) ROBP layers reproducing `1 - 2 * bornAcceptProb c q` identically at constant gap `± 1/3` with zero folding penalty.

5. **`k = 4` Barriers, Width Lower Bounds, and Derandomization Obstructions:**
   - `robpk_4forr_bent_reduction`, `robpk_4forr_uniform_second_moment_eq_pow2`, `robpk_4forr_ct_product_second_moment_exact`, `robpk_4forr_bent_ct_second_moment_eq_pow2`, `robpk_am_hm_cubeSum`, `robpk_4forr_bent_l1_sign_problem`.
   - `robpk_induced_matching_width_lb`, `robpk_aa15_block_fold_width_lb`, `robpk_clock_mux_width_lb`.
   - `robpk_no_prg_raw_walsh_estimator`, `robpk_bent_zero_set_small_bias_breaks`.

---

## 4. Question A1: The Fate of `k = 4` for Width-4 Permuted ROBPs

For `4`-Forrelation on `N` bits,
$$\Phi_4(f_1, f_2, f_3, f_4) = \langle \psi_{4,3} | H^{\otimes N} | \psi_{1,2} \rangle = 2^{-5N/2} \sum_{y, z \in \{0,1\}^N} \widehat{F}_1(y) (-1)^{f_2(y) \oplus \langle y, z \rangle \oplus f_3(z)} \widehat{F}_4(z),$$
where both $|\psi_{1,2}\rangle = U_{f_2} H^{\otimes N} U_{f_1} |+\rangle^{\otimes N}$ and $|\psi_{4,3}\rangle = U_{f_3} H^{\otimes N} U_{f_4} |+\rangle^{\otimes N}$ remain Van den Nest CT-states (amplitude computable in `O(N w)` and Born distribution `|\psi_{1,2}(y)|^2 = P_1(y)` samplable in `O(N w^2)` because `|(-1)^{f_2(y)}|^2 = 1` drops out of the marginal). What breaks at `k = 4` is the middle Hadamard layer `H^{\otimes N}` between the two CT-states.

### 4.1 Exact Bent Embedding of `ROBP_4 xor ROBP_4` `2`-Forrelation
Setting `f_1 = f_4 = b_m` (the width-4 self-dual bent matching ROBP on `N = 2m` bits, with `\widehat{B}_m(y) = 2^m (-1)^{b_m(y)}`), theorem `robpk_4forr_bent_reduction` yields the exact identity
$$\Phi_4(b_m, f_2, f_3, b_m) = \Phi_2\big(b_m \oplus f_2,\; b_m \oplus f_3\big).$$
Both sides of the embedded `2`-Forrelation now take the form `ROBP_4 xor ROBP_4` across distinct variable orders. Unlike a single permuted ROBP, the class `ROBP_4 xor ROBP_4` is not closed under polynomial ROBP width in any variable order:

- **Explicit Order-Independent `2^{Omega(sqrt(N))}` Width Lower Bound (2D Brickwall Lattice):**
  On the `k x k` grid (`N = k^2`, `k` even), let `Q_{M_1}` be the width-4 horizontal brickwall perfect-matching bent ROBP (`robp_brickwall_bent`, pairing `(r, 2j) -- (r, 2j+1)` on even rows and `(r, 2j+1) -- (r, (2j+2) mod k)` on odd rows) and let `Q_{P_2}` be the width-4 column-major vertical-path ROBP (`robp_brickwall_vertical_paths`). Their XOR `Q_{M_1} xor Q_{P_2}` is the quadratic phase of the 2D hexagonal/brickwall cylinder. Across **every** variable ordering `σ in S_{k^2}`, partitioning into `|L| = |R| = k^2 / 2` and grouping adjacent rows into `k/2` connected double-rows `B_t = {2t, 2t+1} x [k]` forces either (i) at least `k/4` mixed double-rows (giving `>= ceil(k/8)` pairwise non-adjacent crossing edges), or (ii) an all-`L` double-row and an all-`R` double-row (giving a vertical crossing edge in every column, hence `>= floor(k/3)` pairwise non-adjacent crossing edges on columns `0, 3, 6, ...`). Either case yields an induced matching of size `r >= floor(k/8)` across `L | R`, so by `robpk_induced_matching_width_lb` every ROBP computing `Q_{M_1} xor Q_{P_2}` in any variable order requires width `>= 2^{floor(k/8)} = 2^{Omega(sqrt(N))}`. Numerically at `k = 4` (`N = 16`), both `Q_{M_1}` and `Q_{P_2}` have width `4`, while `Q_{M_1} xor Q_{P_2}` has minimal width `32` in row-major order and `64` in column-major order.

### 4.2 Four Exact Exponential Variance Barriers at `k = 4`
Evaluating `(H^{\otimes N} \psi_{1,2})(z) = \Phi_2(f_1, f_2 \oplus \ell_z)` at a single point `z` to exponential precision `2^{-N/2}` is `GapP`-complete (by the width-4 Ring-Copy theorem in `PermutedROBPForrelation.lean`). Consequently, every classical sampling strategy over the `(y, z)` bilinear form suffers a `2^N` second-moment explosion on width-4 bent instances:

1. **Uniform `(y, z)` sampling (`robpk_4forr_uniform_second_moment_eq_pow2`):** For *every* four Boolean functions `(f_1, f_2, f_3, f_4)`, the unbiased uniform estimator `U(y, z) = 2^{-N/2} W(f_1, y) W(f_4, z) (-1)^{f_2(y) xor y.z xor f_3(z)}` satisfies `E[U^2] = 2^N` identically.
2. **Independent CT-product sampling `(y, z) ~ P_1 x P_4` (`robpk_4forr_ct_product_second_moment_exact`, `robpk_4forr_bent_ct_second_moment_eq_pow2`):** The unbiased estimator `W(y, z) = 2^{3N/2} (-1)^{f_2(y) xor y.z xor f_3(z)} / (W(f_1, y) W(f_4, z))` has exact second moment `|supp(W(f_1))| * |supp(W(f_4))| / 2^N`, which equals `2^N` for `f_1 = f_4 = b_m`.
3. **Arbitrary joint importance distribution `Q(y, z)` (`robpk_4forr_bent_l1_sign_problem`):** By the square-root-free AM-HM Cauchy-Schwarz bound (`robpk_am_hm_cubeSum`), *every* strictly positive distribution `Q` over `{0, 1}^{2m} x {0, 1}^{2m}` has unbiased `(y, z)` second moment `2^{-6m} ∑_{y, z} Q(y, z)^{-1} >= 2^{2m} = 2^N` on `(b_m, f_2, f_3, b_m)`.
4. **Nested `2`-Forrelation Monte Carlo:** Sampling `z ~ P_4` and multiplying the `B`-sample `PromiseBPP` estimate `\widetilde{\Phi}_2(f_1, f_2 xor l_z)` (variance `(1 - \Phi_2(z)^2)/B`) by `C(z) = 2^N (-1)^{f_3(z)} / W(f_4, z)` amplifies the inner estimation noise by `C(z)^2 = 2^N` on bent `f_4 = b_m`, giving exact second moment `1 + (2^N - 1)/B` (verified numerically across `N = 6, 8, 10, 12` in Section 6).

### 4.3 Local vs. Non-Local `k = 4`, Why AA15 Folding Requires Exponential ROBP Width, and Open Status
- **Local vs. non-local distinction:** If `f_1, f_2, f_3, f_4` are all depth-1 disjoint `CZ`/`CCZ` layers, the full `4`-Forrelation circuit lies in `QNC^0` and constant-gap estimation collapses to `P` via FGHZ backward-lightcone quantization. However, non-local width-2/3/4 ROBPs escape both FGHZ quantization and Clifford simulation: e.g. `Phi_4(b_m, AND_{2m}, 0, b_m) = Phi_2(b_m xor AND_{2m}, b_m) = 1 - 2^{-(2m - 1)}` uses only width-4 and width-2 ROBPs yet breaks every constant quantization gap `2^{-L}` on every wire, while `f_2 = disjoint_ccz` or `MOD_3` escapes Gottesman-Knill.
- **Why AA15's `2`-Forrelation folding and clock-MUX require exponential ROBP width:**
  1. *Direct Myhill-Nerode bounds:* `robpk_aa15_block_fold_width_lb` proves that even a 2-block suffix-XOR fold `F(w_0, w_1) = b_m(w_0 xor w_1) xor f_2(w_1)` requires ROBP width `>= 2^{2m}` across the block cut; `robpk_clock_mux_width_lb` proves that reading `T` data bits before an `r`-bit clock register in `MUX(x, t) = x_t` requires ROBP width `>= 2^T`.
  2. *Unconditional complexity barrier:* By Pillars 2 and 3, any constant-gap polynomial-time reduction from `PromiseBQP` to `WB-2-FORR(poly-ROBP, P/poly)` or `WB-3-FORR(poly-ROBP, P/poly, poly-ROBP)` would immediately imply `PromiseBQP = PromiseBPP`.
- **Candid open status at `k = 4`:** While `k = 4` defeats every known CT-state, single-ROBP, Clifford, and FGHZ simulation method and embeds non-trivial `ROBP_4 xor ROBP_4` `2`-Forrelation, proving `PromiseBQP`-completeness at fixed `k = 4` remains open (mirroring the open status of constant-gap `WB-2-FORR(P/poly)` itself).

---

## 5. Question A2: Can Width-4 Permuted ROBP `2`-Forrelation Be Derandomized from `PromiseBPP` to `PromiseP`?

We want deterministic polynomial-time additive `± 1 / poly(N)` approximation of
$$\Phi_2(f, g) = \mathbb{E}_{y \sim \{0,1\}^N}\big[\, 2^{-N/2} W(f, y) (-1)^{g(y)} \,\big]$$
when `f` and `g` are width-4 ROBPs under distinct wire permutations `σ_1, σ_2`.

### 5.1 Three Structural Obstructions to Standard PRG Derandomization
1. **No Black-Box PRG for the Raw Unbounded Estimator (`robpk_no_prg_raw_walsh_estimator`):**
   Although `E[X^2] = 1`, the pointwise range `|X(y)|` can reach `2^{N/2}`. For *any* deterministic generator `G : Fin M -> {0,1}^N`, choosing the width-2 linear ROBP `f_a(x) = <G(0), x>` and `g = 0` gives true amplitude `Phi_2 = 2^{-N/2}` while the generator average satisfies `>= 2^{N/2} / M`. Hence no generator with seed length `s < N/2 - 1` can fool the raw uniform-`y` Walsh estimator even at width 2. Moreover, subtracting deterministic heavy Fourier coefficients `|W(f, y)| >= theta * 2^N` via our doubled-transfer KM tree search (running in deterministic time `O(N w^2 / theta^2)`) only clips `|X(y)|` to `theta * 2^{N/2}`, which remains exponential unless `theta = poly(N) * 2^{-N/2}` (exponential tree size).
2. **Exponentially Small-Bias Generators Fail Even in the Zero-Spike Bent Regime (`robpk_bent_zero_set_small_bias_breaks`):**
   Restricting to width-4 bent `f = b_m` eliminates all spikes (`|X(y)| = 1` identically, `X(y) = (-1)^{b_m(y) xor g(y)}`). Yet the uniform distribution over `S_0 = {y in {0,1}^{2m} : b_m(y) = 0}` has exact cardinality `(2^{2m} + 2^m)/2` and exact Fourier bias `|E_{S_0}[(-1)^{<α, y>}]| = 1 / (2^m + 1) < 2^{-N/2}` on every nonzero `α`, while forcing `E_{S_0}[X(y)] = +1` against true `Phi_2(b_m, 0) = 2^{-N/2}`.
3. **Exact `(sqrt(2N) - 1)`-Wise Independent Distributions Fail on Width-4 Bent `2`-Forrelation:**
   Consider the self-dual Reed-Muller code `C = RM(r, 2r + 1)` on `N = 2^{2r + 1}` coordinates paired as `((u, 0), (u, 1))` for `u in F_2^{2r}`. Every codeword has the form `a(u) = p(u)`, `b(u) = p(u) + q(u)` with `deg(p) <= r`, `deg(q) <= r - 1`. Since `deg(a(u) b(u)) = deg(p + p q) <= 2r - 1 < 2r`, summing over `F_2^{2r}` vanishes identically mod 2, so `b_{N/2}(y) = 0` for *every* codeword `y in RM(r, 2r + 1)`. Because `RM(r, 2r + 1)` is self-dual (invariant under pair swap) with minimum distance `2^{r+1} = sqrt(2N)`, the uniform distribution on `RM(r, 2r + 1)` is **exact `(sqrt(2N) - 1)`-wise independent**, yet yields empirical average `+1.0` against true `Phi_2(b_{N/2}, 0) = 2^{-N/2}`. (Verified exhaustively in Rust for `RM(1, 3)` at `N = 8`, 3-wise independent, and all 65,536 codewords of `RM(2, 5)` at `N = 32`, 7-wise independent.)
4. **Inapplicability of Nisan (1992) and Forbes-Kelley (FOCS 2018):**
   Even in the zero-spike bent regime `X(y) = (-1)^{b_m(y) xor g(π(y))}`, Nisan's PRG requires a single fixed variable order and seed length `O(log^2 N)` (quasipolynomial time), while Forbes-Kelley fools a *single* unordered ROBP with seed length `O(log^3 N)`. Because `b_m xor (g ∘ π)` has minimal ROBP width `2^{Omega(sqrt(N))}` in every variable order (Section 4.1), single-ROBP PRGs do not apply directly to the product of two differently ordered width-4 ROBPs.

### 5.2 Sub-Regimes That Derandomize to Deterministic `PromiseP` vs. Remaining Open Frontier
- **Degree-2 width-4 ROBPs (`f, g` quadratic):** Exact deterministic `O(N^3)` (`P`) via Dickson/Gaussian elimination on quadratic exponential sums over `F_2`.
- **Bent `f = b_m` vs. constant-degree `d` width-4 ROBP `g` (e.g. `disjoint_ccz`, `d = 3`):** Here `X(y) = (-1)^{b_m(y) xor g(π(y))}` is a degree-`d` `F_2`-polynomial phase. By **Viola (2009)**, the XOR of `d` independent `delta`-biased generators (`delta = (eps / 16)^{2^{d-1}}`) fools every degree-`d` polynomial to error `eps = 1/poly(N)` with seed length `O(d * log(N / delta)) = O(log N)` for constant `d`, placing `WB-2-FORR(b_m, deg-d ROBP_4)` unconditionally in deterministic `PromiseP`.
- **General unbounded-degree width-4 permuted ROBPs (e.g. `b_m` vs. permuted `MOD_3` or `Tribes`, degree `Theta(N)`):** Unconditionally in `PromiseBPP`, and derandomizable under standard circuit lower bounds (`PromiseBPP = PromiseP`), but **unconditional derandomization to `PromiseP` remains open**.

---

## 6. Verified Rust Engine and Release Benchmark Results

Run via:
```bash
cd rust && RUSTC_WRAPPER=/opt/homebrew/bin/sccache cargo test --release --test test_robp_kforr_bpp -- --nocapture --test-threads=1
```
Result: **7/7 release tests passed in 1.10 s, 0 warnings, 0 external crates.**

### 6.1 Key Measured Verification Outputs

| Experiment | Dimensions / Regime | Exact / Theoretical Target | Observed Engine Output |
| :--- | :--- | :--- | :--- |
| Permuted Walsh vs. FWHT | `N = 12` exhaustive (`4096` freqs x 6 width-2/3/4 ROBPs) + `N = 15, 16` spot checks | `0` discrepancies | `0` discrepancies (`i128` and `I256`) |
| Doubled-transfer prefix marginals & sampling | `N = 10` spiked subspace-bent (depths `0..10`) + `N = 9` `disjoint_ccz` (`40,000` samples) | Exact marginals; max entry TV `< 0.01` | Exact match at all depths; max deviation `< 0.01` |
| `2`-Forrelation `PromiseBPP` vs. FWHT | `N in {12, 16, 18}` permuted bent vs. permuted `MOD_3` + `N = 16` `b_8 xor AND_16` | Within `± 0.035`; `E[X^2] = 1.0` | All passed; `E[X^2]` within `± 0.05` of `1.0` |
| `3`-Forrelation `PromiseBPP` vs. FWHT | `N = 12, 16` flat + `N = 16` spiked (`2^8` spikes) | Within `± 0.035`; `E[Z^2] <= 1.0` | All passed; spiked `E[Z^2] ~ 1.00` |
| Large-`N` `2`-Forrelation (`N = 48, 60`) | Permuted bent vs. `b_m xor (y_0 & y_1)` and `b_m xor AND_N` | `0.50000` and `1.00000` | Within `0.03` (`E[X^2] = 1.00`) |
| Large-`N` spiked `3`-Forrelation (`N = 60`) | `k_fix = 20, m = 20` (`2^{20}` Fourier spikes) | `Phi_3 = 0.50000`, `E[Z^2] = 1.00000` | `MoM = 0.51000`, `E[Z^2] = 1.00000` |
| Large-`N` spiked `3`-Forrelation (`N = 64`, `I256`) | `k_fix = 24, m = 20` (`2^{24}` spikes, `2^{128}` Parseval mass) | `Phi_3 = 0.75000`, `E[Z^2] = 1.00000` | `MoM = 0.75467`, `E[Z^2] = 1.00000` |
| `k = 4` variance sweep (`N = 6, 8, 10, 12`, `B = 16`) | `(b_m, AND_N, 0, b_m)`, `10,000` outer draws | Uniform/CT `2^N`: `64, 256, 1024, 4096`; Nested `1 + (2^N-1)/16`: `4.94, 16.94, 64.94, 256.94` | Uniform/CT: `64.0, 256.0, 1024.0, 4096.0`; Nested: `4.92, 17.18, 63.12, 259.25` |
| `4 x 4` Brickwall XOR ROBP width | `robp_brickwall_bent(4) xor robp_brickwall_vertical_paths(4)` (`N = 16`, each width 4) | Width `>= 16` in both orders | Row-major min width `32`; col-major min width `64` |
| Self-dual Reed-Muller derandomization barrier | `RM(1, 3)` (`N = 8`, 16 codewords) and `RM(2, 5)` (`N = 32`, 65,536 codewords) | Min dual weight `4` (3-wise) and `8` (7-wise); `b_m(y) = 0` on 100% | Verified exhaustively: `0` violations across all 65,536 codewords |
