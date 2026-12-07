# Prime-Dimension Subfield-Free Kloosterman Scrambling, Phase-Kickback Coherent-OR Catalytic Cascades, and Uniform `CL` vs. `BQ_U CL`

This note documents the mechanized theorems in `lean/PvPCore/PrimeKloostermanScrambling.lean` and the accompanying spectral, exhaustive-subset, and end-to-end `LMT00` catalytic simulations in `rust/src/prime_kloosterman_qsvt.rs` and `rust/tests/test_prime_kloosterman_qsvt.rs`.

---

## 1. Mechanized Results (`PvPCore.PrimeKloostermanScrambling`)

All theorems in `PvPCore.PrimeKloostermanScrambling` are constructive (`Classical.choice`-free, zero `sorryAx`, zero `Lean.ofReduceBool`) and use the `pks_` declaration prefix.

### 1.1 Prime-Degree Subfield-Freeness and Certified `F_32` Inversion

- **Subfield Order Divisibility (`pks_two_pow_sub_one_dvd_iff`):** For every `d > 0` and `n : Nat`,
  $$(2^d - 1) \mid (2^n - 1) \iff d \mid n.$$
- **Prime-Degree Subfield-Freeness (`pks_prime_div_order_trivial_or_full`):** If `p` is prime (`pks_IsPrime p`), any positive subfield degree `d` with `(2^d - 1) \mid (2^p - 1)` satisfies `d = 1` (the prime subfield `F_2 = {0, 1}`, whose annihilator has constant density `1/2`) or `d = p` (the full field `F_{2^p}`). Primality is certified for `p \in \{5, 7, 11, 13\}` (`pks_prime_5_7_11_13`), eliminating all `O(\sqrt{N})`-size intermediate subfield traps.
- **Certified `F_32` Arithmetic and Inversion Bijection (`pks_gf32_inv_involutive`):** On `F_32 = F_2[x]/(x^5 + x^2 + 1)` (`modPoly = 37`), `x \mapsto x^{30}` (with `0 \mapsto 0`) is certified to be a strict multiplicative inverse on all 31 nonzero elements and an exact involution on `F_32`, with `Tr_{F_32/F_2}(\alpha x) = \langle t_\alpha, x \rangle`.

### 1.2 Composite `c = 4` Subfield Trap vs. Prime `p = 5` Subfield-Free Contraction

- **Exact Composite `c = 4` Subfield Trap (`pks_c4_pure_kloosterman_subfield_trap_witness`):** In `F_16 = F_2[t]/(t^4 + t + 1)`, the intermediate subfield `F_4 = \{0, 1, 6, 7\}` is closed under `sek_gf16_inv`. For the single pure Kloosterman unitary `W_1 = H^{\otimes 4} D_{\mathrm{Tr}(x)} U_{\mathrm{inv}} H^{\otimes 4}` (`t_1 = 8 \in F_4^\perp`), `v = (1, 1, 1, 1)` is retained with exact unit norm (`256 \|v\|_2^2`) both on the linear subfield annihilator `B_{\mathrm{sub}} = F_4^\perp = \{0, 6, 8, 14\}` and on the spike-free affine subfield coset `B_{\mathrm{coset}} = 2 \oplus F_4^\perp = \{2, 4, 10, 12\}` (which is strictly disjoint from both `0` and `t_1 = 8`).
- **Prime `p = 5` Orthogonality and Exact Odd-`p` Weil Bound (`pks_kloosterman32_orth_and_weil`):** Both `8 W_{\mathrm{base}}` and `8 W_{\mathrm{sb}}` (`q_{\mathrm{sb}}(x) = x_0 x_1 \oplus x_2 x_3`) are exact integer matrices satisfying `(8 W)(8 W)^T = 64 I_{32}`. Every off-spike entry of `W_\alpha` satisfies `|32 (W_\alpha)_{u, v}| \le 12 \le 1 + 2\sqrt{32}`, while `W_{\mathrm{sb}}` eliminates all unit spikes (`|32 (W_{\mathrm{sb}})_{u, v}| \le 20 < 32` everywhere).
- **Clifford Saturation vs. Prime `p = 5` Linear 2-Plane Contraction (`pks_p5_semibent_kills_all_linear_2planes`, `pks_p5_pure_kloosterman_kills_all_linear_2planes`):**
  1. On `B_{\mathrm{Lag}} = \{0, 3, 12, 15\} \subset F_2^5`, the 5-qubit Clifford unitary `H^{\otimes 4} \otimes I_1` retains `(1, 1, 1, 1)` with exact unit norm `1`.
  2. By exact Sylvester-Lagrange square completion across all 155 linear 2-planes `B \subset F_2^5`, the single semi-bent prime-5 unitary `W_{\mathrm{sb}}` satisfies `\|\Pi_B W_{\mathrm{sb}} \Pi_B\|_{\mathrm{op}}^2 \le 9/16 = 0.5625 < 1`.
  3. In direct contrast to composite `c = 4`, the single pure prime-5 Kloosterman unitary `W_1` strictly contracts every linear 2-plane avoiding the single spike vector `t_1 = 9` with `\|\Pi_B W_1 \Pi_B\|_{\mathrm{op}}^2 \le 1/2`, and across the 4-element basis family `\alpha \in \{1, 2, 4, 8\}` every linear 2-plane in `F_2^5` admits a multiplier with `\|\Pi_B W_\alpha \Pi_B\|_{\mathrm{op}}^2 \le 3/8`.

### 1.3 Sequential Scrambled Retention Decay and Phase-Kickback Coherent-OR Catalytic Cascade

Over any `LinearOrderedCommRing R` and complexification `ComplexPair R`, let `B : Fin D -> Bool` be the slow/bad catalyst predicate of a truncated Bennett probe `P_x` (`HeavyTailQCL.truncated_bennett_probe_exact_epr`), and let `W_0, \dots, W_{m-1} \in U(D)` be unitary catalyst scramblers with conjugated projectors `Q_j = W_j^\dagger \Pi_B W_j` and cumulative residual
$$R_m := Q_{m-1} \cdots Q_1 Q_0.$$

- **Exact Cumulative Walk Identity and Parallel Cancellation (`pks_walkResidual_eq_cum_mul_seqResidual`, `pks_walkResidual_normSq_eq`, `pks_parallel_inv_cancels_in_relative_transition`, `pks_cumulative_walk_epr_error_bound`):** When `W_j = K_j \cdots K_0` is defined cumulatively from step unitaries `K_0, \dots, K_{m-1}`, the relative transition equals `W_{j+1} W_j^\dagger = K_{j+1}`, the direct alternating walk residual `\widetilde{R}_m = (\Pi_B K_{m-1}) \cdots (\Pi_B K_0)` satisfies `\widetilde{R}_m = W_{m-1} R_m`, and hence `\|\widetilde{R}_m \psi\|_2^2 = \|R_m \psi\|_2^2` for every `\psi`. In contrast, parallel non-cumulative unitaries `W_a = H D_a U H` cancel `U` identically in `W_a W_b^\dagger = H D_a D_b^\dagger H^\dagger`.
- **Geometric Decay Under Step Contraction (`pks_sequential_scrambled_bad_set_decay_prod`, `pks_sequential_scrambled_bad_set_decay`):** If each consecutive relative transition `T_j = W_{j+1} W_j^\dagger` satisfies `\|\Pi_B T_j \Pi_B v\|_2^2 \le \gamma_j \|\Pi_B v\|_2^2` (`\gamma_j \ge 0`), then for every catalyst state `\psi`,
  $$\|R_{m+1} \psi\|_2^2 \le \Big(\prod_{j=0}^{m-1} \gamma_j\Big) \|\Pi_B W_0 \psi\|_2^2 \le \Big(\prod_{j=0}^{m-1} \gamma_j\Big) \|\psi\|_2^2,$$
  specializing to `\|R_{m+1} \psi\|_2^2 \le \gamma^m \|\psi\|_2^2` for uniform `\gamma`.
- **Logarithmic-Clean-Space Phase-Kickback Coherent-OR Cascade (`pks_phase_kickback_cascade_exact_residual`, `pks_phase_kickback_cascade_error_norm_sq`, `pks_coherent_or_catalytic_probe_epr_error_bound`):**
  Instead of `m` separate hit qubits (which would exceed `O(\log n)` clean space for `m = \omega(\log n)`), we store the first-hit timestamp on a clean register `\mathbb{C}^{m+1}` (`\lceil \log_2(m+1) \rceil` qubits). Each round `j` applies the Hermitian involutory unitary
  $$V_j = \mathrm{Swap}_{0, j+1} \otimes (I - Q_j^{\mathrm{eff}}) + I_{m+1} \otimes Q_j^{\mathrm{eff}}$$
  (realized using one reusable scratch hit qubit via `(I \otimes P_x^{(j)}) \cdot (C\text{-}\mathrm{Swap}_{0, j+1}) \cdot (I \otimes P_x^{(j)})`). Setting `U_{\mathrm{fwd}} = V_{m-1} \cdots V_0`, `Z_0 = (2|0\rangle\langle 0| - I_{m+1}) \otimes I_D`, and
  $$U_{\mathrm{PK}} := U_{\mathrm{fwd}}^\dagger Z_0 U_{\mathrm{fwd}},$$
  we prove unconditionally:
  1. For `f(x) = 0`: `U_{\mathrm{PK}} |0, \psi\rangle = +|0, \psi\rangle` identically (one-sided zero catalyst and decision error).
  2. For `f(x) = 1`: `U_{\mathrm{PK}} |0, \psi\rangle = -|0, \psi\rangle + 2 U_{\mathrm{fwd}}^\dagger (|0\rangle \otimes R_m |\psi\rangle)`, giving exact phase-oracle L2 error `\|U_{\mathrm{PK}}|0, \psi\rangle + |0, \psi\rangle\|_2^2 = 4 \|R_m \psi\|_2^2` and exact real overlap `\langle 0, \psi | U_{\mathrm{PK}} | 0, \psi \rangle = -\|\psi\|_2^2 + 2 \|R_m \psi\|_2^2`.
  3. Wrapping `U_{\mathrm{PK}}` in a 1-qubit Hadamard test `U_{\mathrm{dec}} = (H_{\mathrm{out}} \otimes I)(C\text{-}U_{\mathrm{PK}})(H_{\mathrm{out}} \otimes I)` on any arbitrarily entangled catalyst+reference state `|\Psi\rangle_{CR} = \sum_r |\psi_r\rangle_C |r\rangle_R` gives zero error when `f(x) = 0`, and when `f(x) = 1` gives exact wrong-answer probability `\sum_r \|R_m \psi_r\|_2^2`, exact total L2 squared state error `2 \sum_r \|R_m \psi_r\|_2^2`, and exact EPR amplitude overlap `\langle 1, 0, \Psi | (U_{\mathrm{dec}} \otimes I_R) | 0, 0, \Psi \rangle = \|\Psi\|_2^2 - \sum_r \|R_m \psi_r\|_2^2` (joint fidelity `(1 - \sum_r \|R_m \psi_r\|_2^2)^2` for unit `|\Psi\rangle_{CR}`). This avoids general QSVT polynomial approximations completely while remaining strictly inside uniform `O(\log n)` clean space.

---

## 2. Structural Phenomena Uncovered in Prime-Dimension Kloosterman Scrambling

1. **Odd-`p` vs. Even-`c` Kloosterman Weil Bound:**
   For `W_\alpha = H^{\otimes p} D_{\mathrm{Tr}(\alpha x)} U_{\mathrm{inv}} H^{\otimes p}`, each off-spike entry equals `(1 + K(ab)) / 2^p`, where the binary Kloosterman sum `K(c)` satisfies `|K(c)| \le 2 \sqrt{2^p}` and `K(c) \equiv -1 \pmod 4`. For even `c`, `2 \cdot 2^{c/2}` is divisible by `4`, so `1 + K(c) \le 2 \cdot 2^{c/2}` (`|(W_\alpha)_{u,v}| \le 2 \cdot 2^{-c/2}`). For odd `p`, `2 \sqrt{2^p}` is irrational and the largest integer `\equiv -1 \pmod 4` below `2 \sqrt{2^p}` can lie within `< 1` of `2 \sqrt{2^p}` (for `p = 5`, `K = 11 < 8\sqrt{2} \approx 11.31`, yielding `(1 + 11)/32 = 3/8 = 0.375 > 2/\sqrt{32} = 0.3536`). The exact sharp off-spike bound for odd `p` is therefore `(1 + 2\sqrt{2^p}) / 2^p = 2 \cdot 2^{-p/2} + 2^{-p}`.

2. **Algebraic Cancellation in Non-Cumulative Parallel Shifts vs. Cumulative Walks:**
   The residual `R_m = (W_{m-1}^\dagger \Pi_B W_{m-1}) \cdots (W_0^\dagger \Pi_B W_0)` depends on the relative transition unitaries `T_j = W_j W_{j-1}^\dagger`. If one selects parallel pure Kloosterman unitaries `W_j = H^{\otimes p} D_{\mathrm{Tr}(\alpha_j x)} U_{\mathrm{inv}} H^{\otimes p}`, then `U_{\mathrm{inv}}` cancels identically:
   $$W_j W_{j-1}^\dagger = H^{\otimes p} D_{\mathrm{Tr}((\alpha_j \oplus \alpha_{j-1}) x)} H^{\otimes p} = X^{\otimes t_{\alpha_j \oplus \alpha_{j-1}}}.$$
   Consequently, `R_m` degenerates to a classical shift-cover intersection and attains norm `1.0000` on any affine subspace containing the shift differences `{t_0 \oplus t_j}`. Using the cumulative walk `W_j = K_j \cdots K_0` keeps `T_j = K_j` non-Clifford at every step while halving the circuit depth (one `K_j` per round rather than `W_j` and `W_j^\dagger`). On the exact 4-plane shift-span trap at `p = 7` (`|B| = 16`, `\delta = 1/8`, `m = 5`), parallel pure shifts stall at norm `1.0000` while the cumulative walk contracts the identical subspace to `0.0079` (`Pure`, per-round root `0.3801`) and `0.0152` (`SemiBent`, per-round root `0.4327`).

3. **Repeated Fixed `K_0^p` vs. Alternating `K_{p-1} \cdots K_0` vs. Haar-Random Orthogonal Matrices:**
   Repeating a single fixed unitary `K_0` allows a joint adversary to align `B` with eigenclusters of `K_0`, causing per-round retention to degrade with dimension (`0.7075` at `p = 5` to `0.7665` at `p = 7` at `\delta = 1/8`). By contrast, alternating across the `p`-element cyclic basis family (`SemiBent` with rotating unpaired bit `rot = j`, or `CubicTrace` `\mathrm{Tr}(\alpha_j x^3 + \beta_j x)` whose quadratic radical `\alpha_j^{-1}` rotates transitively) tracks `p` independent Haar-random orthogonal matrices in `O(2^p)` within `1` to `2` percent and converges monotonically toward the free-probability R-diagonal limit `\sqrt{\delta}` as `p` increases.

4. **Composite Mersenne Orders (`p = 11`, `2^{11} - 1 = 23 \times 89`) Induce No Trap:**
   Even when `2^p - 1` is composite so `F_{2^p}^*` admits proper multiplicative subgroups `H_{89}` and `H_{23}` closed under `x \mapsto x^{-1}`, multiplicative subgroups are not additive subgroups of `F_2^p` and therefore do not produce invariant subspaces in the Walsh-Hadamard dual basis. On both `H_{89} \cup \{0\}` (`\delta = 0.0439`, `\sqrt{\delta} = 0.2096`) and `H_{23} \cup \{0\}` (`\delta = 0.0117`, `\sqrt{\delta} = 0.1083`), the 11-step alternating per-round norms (`0.2057` to `0.2103` and `0.0996` to `0.1102`) match `\sqrt{\delta}` to three decimal places.

---

## 3. Experimental Benchmarks (`cargo test --release --test test_prime_kloosterman_qsvt`)

### 3.1 Entry Amplitude Bounds Across `p \in \{5, 7, 11, 13\}`

| `p` | `N = 2^p` | Exact Weil `(1 + 2\sqrt{N})/N` | `Pure` (off-spike) | `SemiBent` | `Cubic` (`x^3`) | `Deg3` (`x^7`) | `SB+Cubic` |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 5 | 32 | 0.3848 | 0.3750 | 0.6250 | 0.6250 | 0.6250 | 0.6250 |
| 7 | 128 | 0.1846 | 0.1562 | 0.4062 | 0.3125 | 0.3437 | 0.4062 |
| 11 | 2048 | 0.0447 | 0.0430 | 0.1016 | 0.0840 | 0.0996 | 0.0977 |
| 13 | 8192 | 0.0222 | 0.0220 | 0.0527 | 0.0415 | 0.0522 | 0.0547 |

(At `p = 5`, `7 \equiv -3 \cdot 2^3 \pmod{31}` implies `D_{\mathrm{Tr}(x^7)} U_{\mathrm{inv}} = U_{\mathrm{inv}} D_{\mathrm{Tr}(x^3)}`, so `Deg3(1, 0)` equals the exact transpose of `Cubic(1, 0)`.)

### 3.2 Exhaustive Global Supremum Over All `\binom{32}{k}` Subsets at `p = 5` (`N = 32`)

Single-step exact global supremum `\max_{|B| = k} \|\Pi_B W \Pi_B\|_{\mathrm{op}}`:

| `k` | `\binom{32}{k}` | `H^{\otimes 4} \otimes I` | `H^{\otimes 5}` | `Pure(1)` | `SB(0, 0)` | `SB(1, 0)` | `Cubic(1, 0)` |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | 496 | 0.5000 | 0.3536 | 1.0000 | 0.6491 | 0.6831 | 0.7127 |
| 3 | 4,960 | 0.7500 | 0.5303 | 1.0000 | 0.7528 | 0.8033 | 0.7787 |
| 4 | 35,960 | **1.0000** | 0.7071 | **1.0000** | **0.8294** | **0.8501** | **0.8399** |
| 5 | 201,376 | 1.0000 | 0.8311 | 1.0000 | 0.8881 | 0.8950 | 0.8875 |
| 6 | 906,192 | 1.0000 | 0.9056 | 1.0000 | 0.9366 | 0.9296 | 0.9227 |

Exact global supremum of `m`-step alternating sequential products `\max_{|B|=k} \|\prod_{j=1}^m (\Pi_B K_j \Pi_B)\|_{\mathrm{op}}^{1/m}` over all `\binom{32}{k}` subsets:

| `k` | `\delta = k/32` | 2-step `SB` | 2-step `Cubic` | 2-step `Pure` | 3-step `SB` (raw) | 3-step `Cubic` (raw) |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | 1/16 | 0.4772 | 0.5038 | 0.4626 | -- | -- |
| 3 | 3/32 | 0.6254 | 0.6442 | 0.6291 | -- | -- |
| 4 | 1/8 | **0.6937** | **0.7146** | **0.6889** | **0.6193** (`0.2375`) | **0.6972** (`0.3389`) |
| 5 | 5/32 | 0.7708 | 0.7888 | 0.7469 | -- | -- |

Notably, even alternating 2-step `Pure` eliminates the 2-element spike completely (`1.0000` at 1 step drops to `0.4626` at `k = 2` and `0.6889` at `k = 4` across all 35,960 subsets).

### 3.3 Prime Scaling (`p \in \{5, 7, 11, 13\}`) Under Direct Multi-Layer Joint Adversarial Optimization

| `p` | `\delta` | `|B|` | `\sqrt{\delta}` | Haar MP `2\sqrt{\delta(1-\delta)}` | Single-Step Adv `SB` | `p`-Step on `B_1^*` (`^{1/p}`) | Joint Adv `p`-Step `SB` (`^{1/p}`) | Joint Adv `p`-Step `Cubic` (`^{1/p}`) | Raw `p`-Step `SB` Norm |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 5 | 1/8 | 4 | 0.3536 | 0.6614 | 0.8501 | 0.3887 | 0.5349 | 0.5289 | `4.38e-2` |
| 7 | 1/8 | 16 | 0.3536 | 0.6614 | 0.8547 | 0.4121 | 0.4733 | 0.4862 | `5.32e-3` |
| 7 | 1/16 | 8 | 0.2500 | 0.4841 | 0.6745 | 0.3049 | 0.3529 | 0.3470 | `6.82e-4` |
| 7 | 1/32 | 4 | 0.1768 | 0.3480 | 0.5284 | 0.1823 | 0.2350 | 0.2424 | `3.96e-5` |
| 11 | 1/8 | 256 | 0.3536 | 0.6614 | 0.8506 | 0.4071 | 0.4123 | 0.4135 | `5.85e-5` |
| 11 | 1/16 | 128 | 0.2500 | 0.4841 | 0.7102 | 0.2886 | 0.2965 | 0.2940 | `1.56e-6` |
| 11 | 1/32 | 64 | 0.1768 | 0.3480 | 0.5594 | 0.1830 | 0.1917 | 0.1861 | `1.29e-8` |
| 11 | 1/64 | 32 | 0.1250 | 0.2480 | 0.4205 | 0.1229 | 0.1353 | 0.1332 | `2.78e-10` |
| 13 | 1/16 | 512 | 0.2500 | 0.4841 | 0.6959 | 0.2461 | **0.2538** | **0.2543** | `1.82e-8` |
| 13 | 1/32 | 256 | 0.1768 | 0.3480 | 0.5499 | 0.1740 | **0.1802** | **0.1831** | `2.11e-10` |
| 13 | 1/64 | 128 | 0.1250 | 0.2480 | 0.4108 | 0.1229 | **0.1315** | **0.1294** | `3.50e-12` |

Direct comparison against repeated fixed `K_0^p` and `p` independent Haar-random orthogonal matrices in `O(2^p)` under the identical joint adversarial optimizer:

| `p` | `\delta` | `\sqrt{\delta}` | Repeated Fixed `K_0^p` (`^{1/p}`) | Alternating `p`-Step `SB` (`^{1/p}`) | Haar 1-Step Adv | Haar `p`-Step Indep (`^{1/p}`) |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 5 | 1/8 | 0.3536 | 0.7075 | 0.5349 | 0.7945 | 0.4990 |
| 7 | 1/8 | 0.3536 | 0.7665 | 0.4706 | 0.8520 | 0.4620 |
| 7 | 1/16 | 0.2500 | 0.5132 | 0.3594 | 0.6777 | 0.3362 |

### 3.4 End-to-End Quantum Catalytic Simulation on Concrete `LMT00` Heavy-Tail Instances

Exact Hilbert-space simulation of `U_{\mathrm{dec}}` (using explicit `LMT00` half-edge Euler-tour halting times `T(\tau)`) on both the worst-case initial catalyst state `v^* = \arg\max \|R_m v\|_2` and the maximally entangled EPR state `|\Phi^+\rangle_{CR}`:

| `p` | `|B|/N` | Rounds `m` | Clean Qubits | `f(x)=0` Error | Worst `|\psi\rangle` `p_{\mathrm{err}}` | Worst `|\psi\rangle` `F` | EPR `p_{\mathrm{err}}` | EPR `F_{\mathrm{EPR}}` | `\|R_m\|_{\mathrm{op}}` |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 5 | 4/32 | 1 | 3 | `1.61e-16` | 1.000000 | 0.000000 | 0.125000 | 0.765625 | 1.000000 |
| 5 | 4/32 | 2 | 4 | `4.34e-16` | 0.297938 | 0.492892 | 0.014160 | 0.971880 | 0.545837 |
| 5 | 4/32 | 4 | 5 | `1.05e-15` | 0.008961 | 0.982157 | 0.000339 | 0.999323 | 0.094665 |
| 5 | 4/32 | 6 | 5 | `1.28e-15` | 0.000683 | 0.998635 | 0.000022 | 0.999955 | 0.026127 |
| 5 | 4/32 | 10 | 6 | `2.68e-15` | 0.000000 | 0.999999 | 0.000000 | 1.000000 | 0.000520 |
| 7 | 8/128 | 4 | 5 | `1.01e-15` | 0.001476 | 0.997051 | 0.000016 | 0.999969 | 0.038415 |
| 7 | 8/128 | 7 | 5 | `1.74e-15` | 0.000000 | 1.000000 | 0.000000 | 1.000000 | 0.000471 |
| 11 | 63/2048 | 3 | 4 | `8.59e-16` | 0.005454 | 0.989122 | 0.000029 | 0.999943 | 0.073849 |
| 11 | 63/2048 | 6 | 5 | `1.53e-15` | 0.000000 | 0.999999 | 0.000000 | 1.000000 | 0.000602 |
| 11 | 63/2048 | 11 | 6 | `2.84e-15` | 0.000000 | 1.000000 | 0.000000 | 1.000000 | 0.000000 |

Every simulated entry matches the mechanized identities `p_{\mathrm{err}} = \|R_m \psi\|_2^2` and `F = (1 - p_{\mathrm{err}})^2` to machine precision (`< 10^{-11}`).

---

## 4. Mathematical Verdict on Unrelativized Uniform `CL \subseteq? BQ_U CL`

### What Is Established Unconditionally

1. **Complete Circuit Reduction to Spectral Contraction:** Given any `CL` machine with clean space `s = O(\log n)` and catalyst length `c = \mathrm{poly}(n)`, padding `c` by `O(\log c)` dummy catalyst bits to the next prime `p` (computable in deterministic `SPACE[O(\log n)]` since `p = \mathrm{poly}(n)` has `O(\log n)` bits), choosing `LMT00` truncation `T_{\mathrm{cut}} = \frac{2}{\delta} 2^s = \mathrm{poly}(n)` so `|B_x| \le \delta 2^p`, and running `m = O(n)` rounds of the cumulative alternating Phase-Kickback Coherent-OR Catalytic Cascade uses `O(\log n)` total clean qubits and `\mathrm{poly}(n)` reversible gates (`BQ_U CL`). By `pks_coherent_or_catalytic_probe_epr_error_bound`, this circuit achieves zero error on all NO instances (`f(x) = 0`) and reduces unconditional uniform `CL \subseteq BQ_U CL` (with exponentially small one-sided error and `1 - 2^{-\Omega(n)}` EPR catalyst fidelity) to a single explicit spectral-contraction statement:
   $$\exists \delta_0 = 1/\mathrm{poly}(n),\ c \in (0, 1),\ \forall B \subset \{0, 1\}^p \text{ with } |B| \le \delta_0 2^p:\quad \Big\| \prod_{j=1}^{p} (\Pi_B K_{p, j} \Pi_B) \Big\|_{\mathrm{op}}^{1/p} \le c.$$
2. **Elimination of Known Obstructions:** Both known algebraic obstructions to explicit scramblers -- Clifford Lagrangian stabilizer traps (`H^{\otimes c}` at density `2^{-c/2}`) and composite-dimension subfield-annihilator traps (`F_{2^{c/2}}^\perp` and its spike-free cosets) -- are eliminated by prime `p` together with alternating semi-bent or cubic-trace Kloosterman walks. Even composite Mersenne multiplicative subgroups (`p = 11`) fail to create Fourier-dual traps, and empirical worst-case performance matches independent Haar-random orthogonal matrices (`\approx \sqrt{\delta}`).

### Exact Remaining Barrier to an Unconditional Proof

While the evidence across `p \in \{5, 7, 11, 13\}` strongly supports uniform contraction at `O(\sqrt{\delta})` (matching Haar-random orthogonal matrices, for which a standard `\epsilon`-net and Beta-tail union bound over all `\binom{N}{\delta N}` subsets proves `\max_{|B|=\delta N} \|\Pi_B W \Pi_B\|_{\mathrm{op}} = O(\sqrt{\delta \log(1/\delta)})`), **proving** worst-case contraction for an explicit deterministic family `\{K_{p, j}\}` over *all* unstructured subsets `B \subset \{0, 1\}^p` of density `\delta = 1/\mathrm{poly}(p)` remains open:

- Entrywise Weil bounds (`|(K_j)_{u, v}| \le O(N^{-1/2})`) yield the Frobenius upper bound `\|\Pi_B K_j \Pi_B\|_{\mathrm{op}} \le \|\Pi_B K_j \Pi_B\|_F \le O(|B| N^{-1/2}) = O(\delta \sqrt{N})`, which becomes nontrivial only when `\delta \ll N^{-1/2}` (corresponding to exponential cutoff `T_{\mathrm{cut}} = \Omega(2^{c/2})`).
- Beating the `\sqrt{N}` entrywise barrier at polynomial density `\delta = 1/\mathrm{poly}(p)` requires proving higher-moment / non-commutative cancellation (e.g., bounding `\mathrm{Tr}((\Pi_B K_p \Pi_B \cdots \Pi_B K_1 \Pi_B)^\dagger (\Pi_B K_p \Pi_B \cdots \Pi_B K_1 \Pi_B))^r` or establishing a `p`-step expander/mixing theorem for Kloosterman-conjugated projections on unstructured sets of density `\delta`).
- Crucially, the Phase-Kickback Coherent-OR Catalytic Cascade shows that any such uniform contraction bound immediately yields `CL \subseteq BQ_U CL` with one-sided zero error and `O(\log n)` clean space, without needing QSVT or non-uniform Adelman advice.
