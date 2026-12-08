# Gate-Level `Syntax.CircuitCode` Compiler Audit for `HeavyTailQCL` (`RCLP ⊆ EQ_U CL` & `CL/poly ⊆ EQ_U CL/poly`)

## Executive Summary

[`lean/PvPCore/HeavyTailCircuitCompiler.lean`](../lean/PvPCore/HeavyTailCircuitCompiler.lean) compiles the entire catalytic heavy-tail construction of [`lean/PvPCore/HeavyTailQCL.lean`](../lean/PvPCore/HeavyTailQCL.lean)—including the `LMT00` oblivious catalytic-tape step (`Φ = ρ ∘ α`), the 4-case collision-free stall bijection (`S_x`), the Truncated Bennett Probe (`P_x`), Pauli-`X` shift conjugation (`X(r)`), clean modular counter increment (`C-INC`), and the full Symmetric Shift-Counter Circuit (`W_sym`)—all the way down to explicit elementary `{pauliX, cnot, toffoli}` `PvPCore.CircuitCode` gate lists with:

- **Zero Hadamard gates** (`hadamardCount circ = 0`, 100% `{pauliX, cnot, toffoli}` verified by `isToffoliOnlyCircuit`).
- **Explicit closed-form polynomial gate-count bounds** in `(M, T_cut, S = 2^s, c, hBits, kStall, kShift)`.
- **Exact `Syntax.evalCircuitMat` and `Syntax.RealizesCatalytic` semantics** on the packed `(1 + a + c)` wire layout (`k = 1` output qubit, `a = htCleanWidth s hBits kStall kShift` clean qubits, `c` catalytic qubits).
- **Exact entangled reference-tensor preservation** `(evalCircuitMat circ ⊗ I_{dR}) |b_0⟩ |0^a⟩ |Ψ⟩_{CR} = |b_0 ⊕ f(x)⟩ |0^a⟩ |Ψ⟩_{CR}` with exact `0` error over `DyadicQ` for every entangled `|Ψ⟩_{CR}`.
- **Constructive, `Classical.choice`-free verification**: `0` `sorryAx`, `0` `Lean.ofReduceBool`/`Lean.trustCompiler`, `0` `Classical.choice` across every declaration in the module (strictly `[propext, Quot.sound]` at most).

---

## Packed Wire Layout (`htTotalWires = 1 + a + c`)

To align directly with `Syntax.RealizesCatalytic (k := 1) (a := htCleanWidth s hBits kStall kShift) (c := c)` without register-permutation overhead, all compiled circuits operate on `htTotalWires s hBits c kStall kShift = 1 + a + c` wires where:

$$a = \mathrm{htCleanWidth}(s, \mathrm{hBits}, k_{\mathrm{stall}}, k_{\mathrm{shift}}) = 3s + 2\,\mathrm{hBits} + 2\,k_{\mathrm{stall}} + 2\,k_{\mathrm{shift}} + 11.$$

| Wire Slice | Width | Register | Role | Restored to `\|0⟩`? |
| :--- | :--- | :--- | :--- | :--- |
| `[0, 1)` | `1` | `htOutReg` (`htOutWire = 0`) | Target output qubit (`b ↦ b ⊕ f(x)`) | Target XOR output |
| `[1, 1+s)` | `s` | `htCfgReg` | Clean state + head + port register (`S = 2^s`) | Yes (`0^s`) |
| `[1+s, 1+s+kStall)` | `kStall` | `htStallReg` | Stall counter `∈ {0, …, T_cut}` (`T_cut + 1 < 2^kStall`) | Yes (`0^kStall`) |
| `[1+s+kStall, …)` | `kShift` | `htShiftReg` | Shift-hit counter `∈ {0, …, M}` (`M + 1 < 2^kShift`) | Yes (`0^kShift`) |
| next `3` wires | `3` | `htWinReg` | Oblivious 3-bit tape window `(τ[h-1], τ[h], τ[h+1])` | Yes (`0^3`) |
| next `s` wires | `s` | `htCfgNextReg` | Next clean configuration scratch for involutive swap | Yes (`0^s`) |
| next `hBits` wires | `hBits` | `htFlipAddrReg` | Oblivious catalytic write-address `i* ∈ Fin c` | Yes (`0^hBits`) |
| next `4` wires | `4` | `htFlipBitWire`, `htLutFlagWire`, `htEnFlagWire`, `htWrapFlagWire` | Write-bit, LUT-match, control-enable, and mod-wrap scratch flags | Yes (`0^4`) |
| next `s+hBits+kStall+kShift+4` | `s+hBits+kStall+kShift+4` | `htMcxScratch` | Barenco clean-ancilla scratch pool for all `mcxCleanWires` calls | Yes (`0^…`) |
| `[1+a, 1+a+c)` | `c` | `htCatReg` | `c`-qubit catalytic tape `τ ∈ {0,1}^c` | Restored identically (`τ`) |

The clean-state encoding lemma `encodeHTState_zero_eq_packCatIdx` proves definitionally that `encodeHTState b 0 0 0 (basisBits τ) = basisBits (packCatIdx (basisIndex (fun _ => b)) (zeroBasis a) τ)`, so `realizesCatalytic_of_encodeHTState` and `applyCircuitTensor_of_realizesCatalytic` lift any clean basis-action theorem directly to `Syntax.RealizesCatalytic` and `(evalCircuitMat circ ⊗ I_{dR})`.

---

## Gate-Count Inventory (Proved Closed-Form Bounds)

Every circuit layer is proved both `isToffoliOnlyCircuit` (`0` Hadamards) and bounded by a closed-form polynomial in `(M, T_cut, S = 2^s, c, hBits, kStall, kShift)`:

| Layer / Circuit | Definition | Proved Gate-Count Upper Bound | Semantics Theorem |
| :--- | :--- | :--- | :--- |
| Clean-ancilla `k`-controlled NOT | `mcxCleanWires` / `mcxClean` | `≤ 4 * k + 1` (`≤ 6 * k + 2`) | `mcxClean_action_on_zero_scratch` |
| Reversible LUT XOR (`kIn → kOut`) | `compileLutXor` | `≤ 2^kIn * (8 * kIn + kOut + 2)` | `compileLutXor_action` |
| Local bijection on `s` clean bits | `compileLocalBijection` | `≤ 2 * 2^s * (9 * s + 2) + 3 * s` | `compileLocalBijection_action` |
| Oblivious tape-bit read (`c ≤ 2^hBits`) | `obliviousReadBit` | `≤ c * (4 * hBits + 5)` | `obliviousReadBit_action` |
| Oblivious 3-bit window read | `obliviousReadWindow` | `≤ 3 * c * (4 * hBits + 5)` | `obliviousReadWindow_action` |
| Oblivious catalytic-tape XOR | `obliviousXorCatBit` | `≤ c * (4 * hBits + 5)` | `obliviousXorCatBit_action` |
| Zero-garbage involutive catalytic step `α` | `compileObliviousInvolution` | `≤ 13 * c * (4 * hBits + 5) + 16 * 2^s * (9 * s + hBits + 27) + 3 * s` | `compileObliviousInvolution_exact_action` |
| Clean local port rotation `ρ` | `compileLocalPortRotation` | `≤ 2 * 2^s * (9 * s + 2) + 3 * s` | `compileLocalPortRotation_exact_action` |
| Full oblivious `LMT00` step `Φ = ρ ∘ α` | `compileLMTPhi` / `compileObliviousCatStep` | `≤ 13 * c * (4 * hBits + 5) + 16 * 2^s * (9 * s + hBits + 27) + 2 * 2^s * (9 * s + 2) + 6 * s` | `compileLMTPhi_exact_action` |
| Controlled `LMT00` step `C-Φ` | `compileControlledLMTPhi` | `≤ 13 * c * (4 * hBits + 5) + 32 * 2^s * (9 * s + hBits + 35) + 4 * 2^s * (9 * s + 10) + 6 * s` | `compileControlledLMTPhi_exact_action` |
| Controlled modular increment `mod (M+1)` | `compileControlledInc` | `≤ 4 * k^2 + 14 * k + 10` | `compileControlledInc_action` |
| 4-case collision-free stall step `S_x` | `compileStallStep` | `≤ stallStepGateBound s hBits c kStall` (`O(2^s · (s + hBits) + c · hBits + kStall^2)`) | `compileStallStep_exact_action` |
| `T_cut`-step stall walk `S_x^{T_cut}` | `compileStallWalk` | `≤ T_cut * stallStepGateBound s hBits c kStall` | `compileStallWalk_exact_action` |
| Truncated Bennett Probe `P_x` | `compileBennettProbe` | `≤ 2 * T_cut * stallStepGateBound + 2^s * (8 * s + 3) + 2 * s` | `compileBennettProbe_exact_action` |
| Pauli-`X` shift conjugation `X(r)` | `compileXorShift` | `≤ c` | `compileXorShift_length_le` |
| Shifted-probe increment | `compileShiftedProbeInc` | `≤ shiftedProbeGateBound s hBits c kStall kShift T_cut` | `compileShiftedProbeInc_exact_action` |
| Full Symmetric Shift-Counter `W_sym` | `compileShiftCounterCircuit` | `≤ 2 * M * shiftedProbeGateBound + 4 * kShift + 2` | `compileShiftCounterCircuit_length_le` |

For catalytic logspace parameters (`s = O(log n)`, `S = 2^s = poly(n)`, `c = poly(n)`, `hBits = O(log c)`, `T_cut = 4 S = poly(n)`, `M = n + c + 1 = poly(n)`, `kStall, kShift = O(log n)`), the full compiled shift-counter circuit size is strictly polynomial in `n`:

$$\left|\mathrm{compileShiftCounterCircuit}\right| = O\!\left(M \cdot T_{\mathrm{cut}} \cdot \left(S \cdot (s + \log c) + c \cdot \log c + \log^2 T_{\mathrm{cut}}\right) + M \cdot \log^2 M\right) = \mathrm{poly}(n).$$

---

## Architecture Highlights

1. **Exact 2-Phase Factorization of the 4-Case Stall Bijection `S_x`**:
   `compileStallStep` factors `HeavyTailQCL.stallStep` cleanly as
   $$S_x = \mathrm{C\text{-}\Phi}_{[\mathrm{stallCnt} = 0]} \circ \mathrm{C\text{-}INC}_{[\mathrm{atRoot} \Rightarrow \mathrm{stallCnt} \leftarrow (\mathrm{stallCnt} + 1) \bmod (T_{\mathrm{cut}} + 1)]}.$$
   Using `compileControlledInc` and `compileControlledLMTPhi` (which reuses the exact 8-stage Lemma 1.1(5) zero-garbage involution with one read-only enable bit inside the local LUT), every one of the 4 cases in `HeavyTailQCL.stallStep` is matched identically on clean basis states with zero garbage on every scratch wire.

2. **Clean-Bijection Reversal (`toffoliCircuitAction_reverse_of_clean_bijection`)**:
   Because every `{pauliX, cnot, toffoli}` gate is self-inverse (`evalCircuitMat_reverse_inv`), any compiled circuit `circ` that computes a bijection `(f, fInv)` on clean-encoded states automatically has `circ.reverse` computing `fInv` with zero scratch garbage—without ever needing to specify behavior on unreachable dirty-scratch or out-of-range counter states.

3. **Unconditional `LMT00` Configuration-Graph Closure (`compiled_lmt00_cl_poly_realizesCatalytic`)**:
   Composes `HeavyTailQCL.lmt00_euler_kac_sum_le` directly with `compiled_cl_poly_realizesCatalytic`, deriving the Kac sum bound `∑_τ tHit x τ ≤ 2 * (S_v * 2^c) ≤ 2 * (2^s * 2^c)` directly from the `LMTGraph` structure and compiling all the way down to elementary `{pauliX, cnot, toffoli}` `Syntax.CircuitCode`, `Syntax.RealizesCatalytic`, and entangled reference-tensor preservation `(evalCircuitMat c_x ⊗ I_{dR})`.

---

## Theorems Verified (0 `sorryAx`, 0 `Classical.choice`, 0 `Lean.ofReduceBool`)

- **Part 1 (Permutation Semantics & Clean-Ancilla `mcxClean`)**:
  - `evalCircuitMat_perm_of_basisAction`, `evalCircuitMat_reverse_inv`, `applyCircuitTensor_eq_applyBijectionTensor`
  - `mcxClean_toffoliOnly`, `mcxClean_length_le`, `mcxClean_action_on_zero_scratch`
  - `compileLutXor_toffoliOnly`, `compileLutXor_length_le`, `compileLutXor_action`
  - `compileLocalBijection_toffoliOnly`, `compileLocalBijection_length_le`, `compileLocalBijection_action`
- **Part 2 (Zero-Garbage Involutive `LMT00` Oblivious Catalytic-Tape Step)**:
  - `obliviousReadBit_action`, `obliviousReadWindow_action`, `obliviousXorCatBit_action`
  - `compileObliviousInvolution_toffoliOnly`, `compileObliviousInvolution_gate_count_poly`, `compileObliviousInvolution_exact_action`
  - `compileLocalPortRotation_toffoliOnly`, `compileLocalPortRotation_length_le`, `compileLocalPortRotation_exact_action`
  - `compileLMTPhi_toffoliOnly`, `compileLMTPhi_gate_count_poly`, `compileLMTPhi_exact_action`
  - `compileControlledLMTPhi_toffoliOnly`, `compileControlledLMTPhi_length_le`, `compileControlledLMTPhi_exact_action`
- **Part 3 (Compiled `RCLP ⊆ EQ_U CL`, `CL/poly ⊆ EQ_U CL/poly`, & HSG Derandomization)**:
  - `compileControlledInc_toffoliOnly`, `compileControlledInc_length_le`, `compileControlledInc_action`
  - `compileStallStep_toffoliOnly`, `compileStallStep_length_le`, `compileStallStep_exact_action`
  - `compileStallWalk_exact_action`, `compileStallWalk_reverse_exact_action`
  - `compileBennettProbe_toffoliOnly`, `compileBennettProbe_length_le`, `compileBennettProbe_exact_action`
  - `compiled_rclp_evalCircuitMat_exact` (certifies `{X, CNOT, Toffoli}`, gate bound, `Syntax.RealizesCatalytic`, and exact EPR restoration)
  - `compileXorShift_toffoliOnly`, `compileXorShift_length_le`, `compileShiftedProbeInc_exact_action`
  - `compileShiftCounterCircuit_toffoliOnly`, `compileShiftCounterCircuit_length_le`
  - `compiled_shiftCounter_realizesCatalytic`, `compiled_cl_poly_realizesCatalytic`
  - `compiled_hsg_derandomizes_cl_to_equ_cl`, `compiled_lmt00_cl_poly_realizesCatalytic`

All declarations in `PvPCore/HeavyTailCircuitCompiler.lean` are audited in `PvPCore/AxiomAudit.lean` and depend exclusively on `[propext, Quot.sound]` (or zero axioms).
