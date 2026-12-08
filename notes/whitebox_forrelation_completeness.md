# White-Box Forrelation `PromiseBQP`-Completeness, `Gap-CubicPhase`, and the Adversarial Hinge Lab

## Executive Summary

We mechanize the complete universal reduction from arbitrary `PromiseBQP` circuits over `{H, X, Z, CNOT, Toffoli}` (`PvPCore.CircuitCode n`) to three concrete white-box Boolean interference problems:

1. **Explicit `k`-Fold White-Box Forrelation** (`PromiseWBKForr`, Aaronson–Ambainis STOC 2015, Section 6, Theorem 5 / Theorems 25–26): exact scale `1` on echoed circuits (`Φ_k = 1 - 2 * Pr[accept]`), `m = n + 1` wires, `≤ 1 + 12 * (2|c| + 1)` explicit `≤ 3`-junta phase gates (`Junta3Gate`), together with the exact converse compilation back to `CircuitCode`.
2. **`Gap-CubicPhase`** (`PromiseGapCubicPhase`): exact degree-`≤ 3` $\mathbb{F}_2$ phase-hypergraph compiler (`v ≤ 2|c| + n` variables, pure dyadic `halfQ^K` scale on echoes, `3 * phaseSum H.eval ≤ -2^K` vs `≥ +2^K`).
3. **Folded Cubic Semantic `2`-Forrelation** (`PromiseSemanticScaled2Forr`): via a newly formalized **self-dual quadratic bent `+1`-eigenstate parity-flip** (`k → k + 1` at exact scale `1`) composed with an **exact invertible suffix-XOR bijection** (`adjXor / suffixXor`), every `2K`-fold Forrelation (and every `CircuitCode n`) folds into a single cubic `2`-Forrelation pair `(wbForrF c, wbForrG c)` on `M = wbEvenWidth n * wbFoldBlocks c` bits with the exact depth-folding scaling law `halfQ^{(K-1) * r}` on echoes, and exact `GL(M, F_2)` contragredient affine-mask invariance.

All core proofs live in `lean/PvPCore/WhiteBoxForrelation.lean` (**25/25 theorems `Classical.choice`-free** — strictly `[propext, Quot.sound]`, `0` `sorryAx`, `0` warnings). The complexity-theoretic bridge lives in `lean-bridge/PvPBridge/WhiteBoxForrelationBridge.lean` (**16/16 audited theorems** verified against `Cslib.Complexity.{PromiseProblem, PromiseP}` and `PvPBridge.QuantumMCSPBridge`, strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`, `0` `sorryAx`, `0` `Lean.ofReduceBool`). The companion Rust verifier and Adversarial White-Box Hinge Lab live in `rust/src/wbforr_hinge_lab.rs` and `rust/tests/test_wbforr_hinge_lab.rs` (`0` external crates, `0` warnings, `4/4` tests passing across random universal circuits and `M ∈ {6, 8, 10, 12}`).

---

## 1. Mechanized Core Architecture (`lean/PvPCore/WhiteBoxForrelation.lean`)

### 1.1 Bit-Reversal & `Syntax ↔ CubicPhase` Matrix Alignment
`PvPCore.Syntax.basisBits` uses big-endian indexing (wire `0` = MSB), while `PvPCore.CubicPhase.decodeBits` uses little-endian indexing (wire `Fin.last` = MSB). We prove `decodeBits idx = revBits (basisBits idx)` and `bitVecDot (revBits x) (revBits y) = bitVecDot x y`, establishing exact matrix equality:
- `evalCircuitMat_hadamardAll_eq_hadamardCubeQ`: `evalCircuitMat (hadamardAllCircuit n) = hadamardCubeQ n`,
- `hadamardCubeQ_sq`: `matMul (hadamardCubeQ n) (hadamardCubeQ n) = matId (2 ^ n)`.

### 1.2 Universal Echo Reduction (`bornAcceptProb` → Single Matrix Entry)
For any `c : CircuitCode n` and output wire `q : Fin n`, define
$$\mathrm{echoCircuit}(c, q) := c \mathbin{++} [Z(q)] \mathbin{++} c^{\mathrm{rev}}.$$
Using orthogonality and reversal-transpose (`evalCircuitMat_reverse_eq_transpose`, `evalCircuitMat_orthogonal`), we prove:
- `two_mul_bornAcceptProb_eq_one_sub_echo`: `2 * bornAcceptProb c q = 1 - evalCircuitMat (echoCircuit c q) 0 0` (and wire-register form `two_mul_bornAcceptWire_eq_one_sub_echo`),
- `promiseBQP_iff_echo_amplitude_gap`:
  $$\Pr[\text{accept}] \ge \tfrac{2}{3} \iff \langle 0^n | E(c, q) | 0^n \rangle \le -\tfrac{1}{3}, \qquad \Pr[\text{accept}] \le \tfrac{1}{3} \iff \langle 0^n | E(c, q) | 0^n \rangle \ge +\tfrac{1}{3},$$
- `bornAcceptScaledMass_prepInput_eq_bornScaledMass`: prepending classical input-preparation gates `prepInputCircuit x` reduces `PvPCore.BornComputesBool n a c f` point-by-point to `bornAcceptProb` on `|0^{(n+1)+a}⟩` with `0` extra Hadamards.

### 1.3 Universal `{H, X, Z, CNOT, Toffoli} → {H, Z, CZ, CCZ} → Gap-CubicPhase`
Every gate in `GateCode n` rewrites into `{H, Z, CZ, CCZ}` via `X = H Z H`, `CNOT = H_t CZ H_t`, `Toffoli = H_t CCZ H_t` (`evalHDiagCircuitMat_rewrite`). Tracking one fresh path variable per `H` gate (`PathCubicState n v`) compiles any `c : CircuitCode n` into an explicit degree-`≤ 3` hypergraph `compileCircuitToCubic c : CubicHypergraph v` with `v = h'(c) + n ≤ 2|c| + n`:
- `circuit_reduces_to_cubic_phase_sum`:
  $$\langle 0^n | U(c) | 0^n \rangle = (1/\sqrt{2})^{h'(c) + 2n} \cdot \mathrm{phaseSum}\!\left((\mathrm{compileCircuitToCubic}\;c).\mathrm{eval}\right).$$
- `echo_reduces_to_cubic_phase_sum`: because `h'(echoCircuit c q) = 2 * h'(c)` is always even, the `√2` cancels identically into pure dyadic powers `halfQ^(h'(c) + n)`:
  $$1 - 2 \cdot \mathrm{bornAcceptProb}\;c\;q = (1/2)^{h'(c) + n} \cdot \mathrm{phaseSum}\!\left((\mathrm{compileCircuitToCubic}\;(\mathrm{echoCircuit}\;c\;q)).\mathrm{eval}\right).$$
- `promiseBQP_iff_cubic_phase_gap`: exact integer gap equivalence
  $$\Pr[\text{accept}] \ge \tfrac{2}{3} \iff 3 \cdot S \le -2^K, \qquad \Pr[\text{accept}] \le \tfrac{1}{3} \iff 2^K \le 3 \cdot S$$
  for `K = h'(c) + n` and `S = phaseSum (compileCircuitToCubic (echoCircuit c q)).eval`.

### 1.4 Aaronson–Ambainis `PromiseBQP`-Completeness of Explicit `k`-Fold Forrelation
A naive attempt to build single-qubit $H \otimes I$ on $n = 2$ qubits inside $\langle H^{\otimes 2}, \mathrm{diag}(\pm 1) \rangle$ fails algebraically: that group has order 384 inside $O(4, \mathbb{Z}[1/2])$ and cannot synthesize $1/\sqrt{2}$. Following Aaronson–Ambainis (STOC 2015, Section 6), we adjoin 1 dummy qubit (`m = n + 1`), track a logical wire permutation `σ : WirePerm (n + 1)`, and mechanize the exact CZ-triple isolation identity:
- `kForrMat_cz_triple`: for any distinct wires `a ≠ b`,
  $$(H^{\otimes m} \mathrm{CZ}_{a,b})^3 H^{\otimes m} = \mathrm{SWAP}_{a,b} \cdot H_a \cdot H_b,$$
- `kForrMat_diag_block`: `[const0, f, const0]` inserts any diagonal `≤ 3`-junta phase gate `diagBasisQ f` between `H^{\otimes m}` sandwiches (`H^{\otimes m} I H^{\otimes m} D_f H^{\otimes m} I H^{\otimes m} = D_f`).

Compiling `echoCircuit c q` guarantees even `h'`, so the dummy qubit returns cleanly to `|0⟩` with **exact scale `1`**:
- `circuit_reduces_to_whitebox_kforrelation`: `kForrJuntaAmplitude (compileCircuitToKForr c) = (1/√2)^{h' mod 2} * ⟨0^n|U(c)|0^n⟩` with `≤ 1 + 12|c|` `Junta3Gate` layers,
- `echo_reduces_to_whitebox_kforrelation`: `kForrJuntaAmplitude (compileEchoToKForr c q) = 1 - 2 * bornAcceptProb c q`,
- `promiseBQP_iff_kforrelation_gap`: exact `2/3` vs `1/3` equivalence at constant gap `±1/3`,
- `kforrelation_in_circuitCode`: exact converse compiler `kForrToCircuit` realizing ANY `List (Junta3Gate m)` as a `CircuitCode m` with identical matrix and `⟨0^m|·|0^m⟩` amplitude.

### 1.5 Why `k`-Fold vs `2`-Fold? Self-Dual Bent Parity-Flip & Suffix-XOR Depth Folding
A single `2`-Forrelation pair `(f, g)` on `M` bits has fixed normalization `(1/√2)^{3M}`, whereas a `2K`-fold Forrelation on `m` bits has normalization `(1/√2)^{(2K+1)m}`. To fold ANY odd-`k` Aaronson–Ambainis instance into a single cubic `2`-Forrelation pair **without** ancilla indicator splitting:

1. **Self-Dual Bent Parity-Flip (`k → k + 1` at Exact Scale `1`)**: on any even width `2r`, define `selfDualBent r x := ⨁_{i<r} x_{2i} x_{2i+1}`. We prove:
   - `selfDualBent_hadamard_eigenstate`: `(H^{⊗2r} D_{b_r} H^{⊗2r}) |0^{2r}⟩ = (D_{b_r} H^{⊗2r}) |0^{2r}⟩`,
   - `kForr_bent_parity_flip`: `kForrAmplitude (b_r :: (f_0 ⊕ b_r) :: fs) = kForrAmplitude (f_0 :: fs)` identically.
   Combined with `kForrAmplitude_padFn1_of_odd` (padding `n + 1` to even `wbEvenWidth n ∈ {n + 1, n + 2}` leaves odd-`k` amplitude invariant), `compileCircuitToEvenKForr c` produces an even-length `2K` list (`K = wbFoldBlocks c`) with **identical** amplitude.

2. **Exact Invertible Suffix-XOR Folding (`2K`-Fold → Single Cubic `2`-Forrelation)**:
   Define `adjXor` (`(adjXor w)_j = w_j ⊕ w_{j+1}`) and its exact two-sided inverse `suffixXor` (`adjXor_suffixXor`, `suffixXor_adjXor`). Grouping even layers into `foldEvenF K fs u` and reparameterizing odd layers via `foldOddG K fs w := foldOddRaw K fs (suffixXor w)` turns every cross-layer Hadamard inner product `u_j · (w_j ⊕ w_{j+1})` into the single global inner product `u · w̃`:
   - `kForrWalshMat_even_eq_twoForr_phaseSum`: **exact integer phase-sum equality**
     `kForrWalshMat fs 0 0 = phaseSum (forrelationPhase (foldEvenF K fs) (foldOddG K fs))`.
   - `kForr_even_folds_to_2forrelation`: **exact depth-folding scaling law**
     `twoForrAmplitude (foldEvenF K fs) (foldOddG K fs) = (1/√2)^{(K - 1) * m} * kForrAmplitude fs`.
   - `echo_reduces_to_whitebox_2forrelation` & `echo_2forrelation_gap_iff`: for `ec = echoCircuit c q` and `E = (wbFoldBlocks ec - 1) * wbHalfWidth n`,
     $$\mathrm{twoForrAmplitude}(\mathrm{wbForrF}\;ec,\;\mathrm{wbForrG}\;ec) = 2^{-E} \cdot (1 - 2 \cdot \mathrm{bornAcceptProb}\;c\;q).$$
   - `forrelation_contragredient_invariance`: exact invariance of both `phaseSum` and `twoForrAmplitude` under arbitrary `A ∈ GL(M, F_2)`, affine shifts `c, a`, and global phase bit `α`:
     $$f'(z) = f(Az \oplus c) \oplus a \cdot z \oplus \alpha, \qquad g'(w) = g(A^{-T}(w \oplus a)) \oplus (w \oplus a) \cdot A^{-1}c \oplus \alpha.$$

---

## 2. Complexity-Theoretic Bridge (`lean-bridge/PvPBridge/WhiteBoxForrelationBridge.lean`)

Connecting `PvPCore.WhiteBoxForrelation` to `Cslib.Complexity` and `PvPBridge.QuantumMCSPBridge`:
- Five disjoint `Cslib.Complexity.PromiseProblem`s: `PromiseCircuitAccept`, `PromiseEchoAmp`, `PromiseWBKForr`, `PromiseGapCubicPhase`, and semantic `PromiseSemanticScaled2Forr` (whose carrier `SemanticScaled2ForrInstance` holds semantic Boolean functions `(Fin M → Bool) → Bool` rather than poly-size circuits, so no `PolyTimeReducible` claim is made for it).
- Exact `Set.MapsTo` reductions in both directions (`reduceCircuitToWBKForr_mapsTo`, converse `reduceWBKForrToEcho_mapsTo`, `reduceCircuitToGapCubic_mapsTo`, `reduceCircuitToSemanticScaled2Forr_mapsTo`) plus `contragredientMask_preserves_PromiseSemanticScaled2Forr`.
- Conditional `PromiseP` closure transfers (`wbKForr_in_PromiseP_implies_circuitAccept_of_polyTime`, `circuitAccept_notMem_PromiseP_implies_wbKForr_of_polyTime`, `echoAmp_in_PromiseP_implies_wbKForr_of_polyTime`, `gapCubic_in_PromiseP_implies_circuitAccept_of_polyTime`), taking explicit `ComputableInPolyTime` encoding hypotheses for the syntactic reductions.
- **`InMQCSP` Evaluation Collapse**: `bornComputesBool_reduces_to_PromiseCircuitAccept`, `wbKForr_decider_evaluates_all_MQCSP`, `gapCubic_decider_evaluates_all_MQCSP`, `semanticScaled2Forr_decider_evaluates_all_MQCSP`, and `promiseP_wbKForr_yields_polyTime_MQCSP_evaluator`: any `PromiseP` decider for `PromiseWBKForr` yields an exact poly-time evaluator agreeing with `PvPCore.mqcspEval n a c` on every bounded-error quantum circuit in `PvPCore.InMQCSP n a s`.

---

## 3. Adversarial White-Box Hinge Lab (`rust/src/wbforr_hinge_lab.rs`)

### 3.1 Exact Compiler Cross-Verification
`test_wbforr_hinge_lab` verifies all four compilers (`echo_circuit`, `compile_circuit_to_cubic`, `compile_circuit_to_kforr` + converse `kforr_to_circuit`, `compile_circuit_to_even_kforr` + `fold_even_kforr_to_2forr`, and `contragredient_mask_pair`) against exact integer statevector and FWHT evaluation across random universal `{H, X, Z, CNOT, Toffoli}` circuits to `< 1e-11` (and exact `i128` equality for integer sums).

### 3.2 Exact Algebraic Law for Joint Phase `U^2` Norm
For any bent pair $(f, g)$ and its joint $2$-Forrelation phase $P(x, y) := f(x) \oplus x \cdot y \oplus g(y)$ on $\mathbb{F}_2^{2M}$, expanding $W_P(u, v) = 2^{M/2} \sum_y (-1)^{f^*(y \oplus u) \oplus g(y) \oplus v \cdot y}$ yields an **exact identity** on every bent YES instance ($g = f^*$, $\Phi = +1$) and every Anti-Dual NO instance ($g = 1 \oplus f^*$, $\Phi = -1$):
$$4^M \cdot \|P_{\mathrm{YES}}\|_{U^2}^4 \;=\; 4^M \cdot \|P_{\mathrm{NO,anti}}\|_{U^2}^4 \;=\; 2^M \cdot \|g\|_{U^3}^8.$$

### 3.3 Measured Hinge Survival Table (`M ∈ {6, 8, 10, 12}`, `cargo test --release --test test_wbforr_hinge_lab`)

| `M` | Family & Scrambler | `deg(f,g)` | `affD(f)` | `meanRk(f)` | `flat2P%(f)` | `\|\|f\|\|_{U^3}^8` | `Phi(YES)` | `ker(YES/NO)` | `4^M·U2(YES)` | `4^M·U2(NO_ind)` | `4^M·U2(NO_anti)` |
|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 6 | Quad-Bent + GL-Mask | (2, 2) | 63 | 0.000 | 48.3871% | 1.000000 | +1.0000 | 6.0 / 0.0 | 64.000 | 1.000 | 64.000 |
| 6 | Cubic-Bent + GL-Mask | (3, 3) | 0 | 3.778 | 1.0753% | 0.097656 | +1.0000 | 0.0 / 0.0 | 6.250 | 3.156 | 6.250 |
| 6 | MM-Feistel4 (raw) | (3, 3) | 1 | 2.984 | 5.3763% | 0.179688 | +1.0000 | 1.0 / 0.0 | 11.500 | 4.000 | 11.500 |
| 6 | MM-Feistel4 + GL-Mask | (3, 3) | 1 | 2.984 | 5.3763% | 0.179688 | +1.0000 | 1.0 / 0.0 | 11.500 | 2.969 | 11.500 |
| 6 | Dillon-PSap + GL-Mask | (3, 3) | 0 | 3.778 | 1.0753% | 0.097656 | +1.0000 | 0.0 / 0.0 | 6.250 | 3.719 | 6.250 |
| 8 | Quad-Bent + GL-Mask | (2, 2) | 255 | 0.000 | 49.6063% | 1.000000 | +1.0000 | 8.0 / 2.0 | 256.000 | 4.000 | 256.000 |
| 8 | Cubic-Bent + GL-Mask | (3, 3) | 31 | 1.757 | 16.4057% | 0.343750 | +1.0000 | 5.0 / 0.0 | 88.000 | 2.500 | 88.000 |
| 8 | MM-Feistel4 (raw) | (4, 4) | 0 | 4.886 | 0.5465% | 0.046387 | +1.0000 | 0.0 / 0.0 | 11.875 | 4.000 | 11.875 |
| 8 | MM-Feistel4 + GL-Mask | (4, 4) | 0 | 4.886 | 0.5465% | 0.046387 | +1.0000 | 0.0 / 0.0 | 11.875 | 2.898 | 11.875 |
| 8 | Dillon-PSap + GL-Mask | (4, 4) | 0 | 5.045 | 0.3242% | 0.038696 | +1.0000 | 0.0 / 0.0 | 9.906 | 2.989 | 9.906 |
| 10 | Quad-Bent + GL-Mask | (2, 2) | 1023 | 0.000 | 49.9022% | 1.000000 | +1.0000 | 10.0 / 0.0 | 1024.000 | 1.000 | 1024.000 |
| 10 | Cubic-Bent + GL-Mask | (3, 3) | 127 | 1.752 | 16.9933% | 0.343750 | +1.0000 | 7.0 / 0.0 | 352.000 | 2.500 | 352.000 |
| 10 | MM-Feistel4 (raw) | (5, 5) | 0 | 6.474 | 0.0890% | 0.014824 | +1.0000 | 0.0 / 0.0 | 15.180 | 4.281 | 15.180 |
| 10 | MM-Feistel4 + GL-Mask | (5, 5) | 0 | 6.474 | 0.0890% | 0.014824 | +1.0000 | 0.0 / 0.0 | 15.180 | 2.991 | 15.180 |
| 10 | Dillon-PSap + GL-Mask | (5, 5) | 0 | 7.879 | 0.0890% | 0.006653 | +1.0000 | 0.0 / 0.0 | 6.812 | 2.995 | 6.812 |
| 12 | Quad-Bent + GL-Mask | (2, 2) | 4095 | 0.000 | 49.9756% | 1.000000 | +1.0000 | 12.0 / 2.0 | 4096.000 | 4.000 | 4096.000 |
| 12 | Cubic-Bent + GL-Mask | (3, 3) | 63 | 3.501 | 5.8515% | 0.118164 | +1.0000 | 6.0 / 0.0 | 484.000 | 2.734 | 484.000 |
| 12 | MM-Feistel4 (raw) | (6, 6) | 0 | 8.637 | 0.0233% | 0.003378 | +1.0000 | 0.0 / 0.0 | 13.838 | 3.962 | 13.838 |
| 12 | MM-Feistel4 + GL-Mask | (6, 6) | 0 | 8.637 | 0.0233% | 0.003378 | +1.0000 | 0.0 / 0.0 | 13.838 | 2.995 | 13.838 |
| 12 | Dillon-PSap + GL-Mask | (6, 6) | 0 | 9.678 | 0.0233% | 0.001896 | +1.0000 | 0.0 / 0.0 | 7.768 | 3.002 | 7.768 |

### 3.4 What Dies vs. What Survives
1. **What dies immediately under contragredient `GL(M, F_2)` + affine masking**: coordinate-aligned splits, sparse monomial structure, and literal variable-degree histograms, while exact `Φ(f', g') = Φ(f, g)` and every affine-invariant hinge (`deg`, `affD`, `flat2P%`, `||f||_{U^3}^8`) are preserved identically (compare `MM-Feistel4 (raw)` vs `MM-Feistel4 + GL-Mask`).
2. **What dies under 4-round reversible Toffoli/Feistel inside Maiorana–McFarland (`MM-Feistel4`)**: even though `f(x_L, x_R) = x_L · π(x_R) ⊕ h(x_R)` retains a hidden `M/2`-dimensional flat half-space (`D_{u} D_{v} f = 0` on `x_L`), nonlinear `π` kills **all** affine first derivatives (`affD = 0` for `M ≥ 8`), drives `deg(f, g)` to the maximal bent bound `M/2`, collapses the joint linear kernel `ker(P)` from `M` to **`0.0`**, and shrinks `4^M · ||P||_{U^2}^4` from `4096` to `13.838` at `M = 12`.
3. **What dies on Dillon $\mathcal{PS}_{ap}$ + GL-Mask**: even the Maiorana–McFarland `flat2P%` excess vanishes (`0.0233%` at `M = 12`), `meanRk(f)` climbs to `9.678`, `ker(P)` stays strictly **`0.0`**, and `4^M · ||P||_{U^2}^4` collapses by **527×** relative to Quadratic Bent (`7.768` vs `4096.000` at `M = 12` — converging to `O(1)` vs `3.002` for independent NO, meaning random sampling of $P$ requires $\Omega(2^M)$ queries to see any $U^2$ blip).
4. **What dies unconditionally against Anti-Dual NO (`g_NO = 1 ⊕ f^*`, `Φ = -1`)**: EVERY single-function hinge (`deg`, `affD`, `meanRk`, `flat2P%`, `||f||_{U^2}^4`, `||f||_{U^3}^8`) AND EVERY joint-phase autocorrelation/kernel hinge (`ker(P)`, `||P||_{U^2}^4`) has **exact `0.000` distinguishing power** between YES (`Φ = +1`) and Anti-Dual NO (`Φ = -1`). Only genuine interference-sensitive evaluation of the Fourier-dual sign $\Phi(f, g)$ survives — which by our mechanized completeness theorems is `PromiseBQP`-complete.
