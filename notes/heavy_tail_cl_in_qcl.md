# Heavy-Tail `CL` vs. `QCL` / `EQ_U CL` Dichotomy, Falling-Factorial Oracle Separation, & Symplectic Clifford Obstruction

## Overview

This mechanization formalizes four new complexity theorems resolving the heavy-tail catalytic barrier around `CL` vs. `QCL` / `EQ_U CL` / `QCL_ε` (`BFM+25`, arXiv:2506.16324 §1.4, Footnote 1, & §5.1) across two formal layers:

- **Zero-dependency constructive core (`lean/PvPCore/HeavyTailQCL.lean`, Pillar 26):** 38 flagship theorems audited in `lean/PvPCore/AxiomAudit.lean` — **100% `Classical.choice`-free**, **`0` `sorryAx`**, **`0` `Lean.ofReduceBool`**, strictly on `[propext]` / `[propext, Quot.sound]`.
- **Mathlib / `PaperLib` dual-layer bridge (`lean-bridge/PvPBridge/HeavyTailQCLBridge.lean`, Module 9):** 19 flagship theorems audited in `lean-bridge/PvPBridge/BridgeAudit.lean` — **`0` `sorryAx`**, **`0` `.megatheoremAx`**, **`0` `Lean.ofReduceBool`**, connecting `PvPCore.HeavyTailQCL` to Mathlib `Polynomial.card_roots'` over `ℚ[X]` / `ℝ[X]`, complex Hilbert-space `LinearIsometryEquiv ℂ` unitaries on `EuclideanSpace ℂ`, `PaperLib.Computability.Complexity.Catalytic.Defs`, `PaperLib.Computability.Quantum.CatalystGate`, and `ZMod 2` real density bounds.

---

## Theorem Map

### 1. Half-Edge Rotation-System `LMT00` Reversibilization & Disjoint-Tree Kac Bound (`Lemma 1.1`)
- **`PvPCore.alpha_involutive`, `PvPCore.rho_bijective`, `PvPCore.phi_bijective`, `PvPCore.lmt00_phi_bijective`**:
  On any bounded-in-degree configuration graph `LMTGraph V D_max` (out-degree `≤ 1`, in-degree `≤ D_max`, including arbitrary Garden-of-Eden trees and unreachable cycles), dart reversal `lmtAlpha` is an involution on `V × Fin (D_max + 1)`, local cyclic port rotation `lmtRho` is an explicit bijection, and `lmtPhi := lmtRho ∘ lmtAlpha` is a total bijection preserving dart validity and connected-component tree labels.
- **`PvPCore.disjoint_trajectory_kac_sum_le`, `PvPCore.disjoint_trajectory_markov_2S_le`**:
  Disjoint-trajectory Kac bound `∑_τ T(τ) ≤ S * C` and strict-minority Markov bound `2 * countSlow(2 * S) ≤ C`.
- **`PvPCore.lmt00_euler_kac_sum_le`, `PvPCore.lmt00_markov_slow_le`**:
  Using the `D_max`-independent valid-dart injection `encodeValidDart : LMTDart (Fin S × Fin C) D_max → Fin (2 * (S * C))`, proves `∑_τ t(τ) ≤ 2 * (S * C)` for Euler-tour first-hit times and `K * countSlow(2 * K * S) ≤ C` for every `K`.
- **`PvPCore.lmt00_reversible_exact_hit_time`**:
  When `D_max = 1` (in-degree `≤ 1`, reversible catalytic machines), `lmtPhi` follows each directed path with zero branching and hits the root dart at exact step `T(τ)`.

### 2. Collision-Free Stall Bijection, Truncated Bennett Probe, & `RCLP ⊆ EQ_U CL` (`Lemma 1.2`, `Theorem 1.1`)
- **`PvPCore.stallStep_left_inv`, `PvPCore.stallStep_right_inv`, `PvPCore.stallStep_bijective`**:
  Formalizes the exact 4-case collision-free stall bijection `S_x` on `α × Fin (T_cut + 1)` (eliminating naive modular-counter preimage collisions at `(r_*, 0)`).
- **`PvPCore.bennettProbe_involutive`, `PvPCore.truncated_bennett_probe_exact_epr`**:
  Proves that the Truncated Bennett Probe `P_x = (I_hit ⊗ U_{x, T_cut}†) · CCNOT_{atRoot, ans → hit} · (I_hit ⊗ U_{x, T_cut})` acts diagonally on every entangled catalyst+reference state `|Ψ⟩_{CR}` over any ring `R`:
  `|b⟩ |0_clean⟩ |τ⟩ |r⟩ ↦ |b ⊕ (f_x ∧ ¬inBad(τ))⟩ |0_clean⟩ |τ⟩ |r⟩`, restoring all clean ancillas and every catalyst branch (including unhalted slow branches `τ ∈ B_x`) with zero phase error.
- **`PvPCore.variable_halting_rclp_in_equ_cl` & `PvPBridge.complex_hilbert_rclp_in_equ_cl`**:
  Unconditional uniform `RCLP ⊆ EQ_U CL` for reversible catalytic machines with arbitrary `τ`-dependent halting times `1 ≤ T(τ) ≤ T_max`, certified in `PvPBridge` as a `LinearIsometryEquiv ℂ` unitary on `EuclideanSpace ℂ` with exact `0` `L₂` error (`‖U |0⟩|0_clean⟩|Ψ⟩_{CR} - |f_x⟩|0_clean⟩|Ψ⟩_{CR}‖ = 0`), and unified with `PaperLib`'s transparent register programs (`paperlib_transparent_program_bennett_epr`) and Kitaev's `catalystQubit` (`paperlib_catalyst_vs_heavy_tail_equ_cl`).

### 3. Constructive Adelman Shift Cover, Symmetric Shift-Counter Unitary, & HSG Lift (`Theorem 1.2`)
- **`PvPCore.exists_shift_cover_constructive`**:
  Constructive greedy-halving proof (100% `Classical.choice`-free) exhibiting `M = n + c + 1` input-independent XOR shift masks `shifts : Fin (n + c + 1) → Fin (2^c)` covering every `(x, τ) ∈ Fin (2^n) × Fin (2^c)` whenever `2 * |B_x| ≤ 2^c`.
- **`PvPCore.shiftCounterUnitary_involutive`, `PvPCore.shift_counter_exact_epr_of_hitting`, `PvPBridge.complex_hilbert_shift_counter_epr`**:
  Formalizes `W_sym = (I_out ⊗ W_fwd†) · CNOT_{[cnt ≠ 0] → out} · (I_out ⊗ W_fwd)` and proves exact `0` error restoration of `|out0 ⊕ f_x⟩ |0_cnt⟩ |0_clean⟩ |Ψ⟩_{CR}` on every entangled catalyst+reference state whenever the shift family hits the complement of `B_x`.
- **`PvPCore.cl_poly_in_equ_cl_poly` & `PvPCore.hsg_derandomizes_cl_to_equ_cl`**:
  End-to-end unconditional `CL/poly ⊆ EQ_U CL/poly` (at cutoff `T_cut = 4 * S` with `M = n + c + 1` advice shifts) and `QuarterHSG` derandomization at cutoff `T_cut = 8 * S` (`DSPACE(O(n)) ⊈ SIZE(2^{εn}) ⟹ CL ⊆ EQ_U CL` in the `SPACE[O(log n)]`-uniform model).

### 4. Bipartite-Matching Falling-Factorial Polynomial Method (`CL^O ⊈ EQP^O ⟹ CL^O ⊈ QCL^O`) & Symplectic Clifford Obstruction (`Lemma 1.3`, `Theorem 1.3`, `Theorem 1.4(1)`)
- **`PvPCore.allMatchings_length`, `PvPCore.allMatchings_valid`, `PvPCore.mem_allMatchings_of_valid`**:
  Complete constructive enumeration of all `C(N0, k) · M^{\underline{k}}` size-`k` partial matchings between `Fin N0` and `Fin M`.
- **`PvPCore.matching_monomial_falling_factorial_identity`, `PvPCore.matching_monomial_falling_factorial_ring`, `PvPBridge.matching_monomial_rat_expectation`**:
  Exact combinatorial identity `monomialMatchingCount N0 M a b c k · (N0^{\underline{a+b}} M^{\underline{a+c}}) = numMatchings N0 M k · (k^{\underline{a}} (N0 - k)^{\underline{b}} (M - k)^{\underline{c}})` and its rational expectation form in `ℚ`, automatically vanishing at `k = N0` whenever `b ≥ 1` (`PvPCore.monomialPoly_vanishes_at_N0`).
- **`PvPCore.uniPoly_factor_of_root`, `PvPCore.poly_roots_bound_degree`, `PvPCore.eqp_oracle_degree_lower_bound`, `PvPCore.eqp_oracle_terms_lower_bound`**:
  Constructive Ruffini factor theorem and root-counting degree bound over any `LinearOrderedCommRing R`, proving `M + 1 ≤ 2 * T` for any degree-`≤ 2T` difference polynomial matching a nonzero constant on `0..M` and vanishing at `N0`.
- **`PvPBridge.mathlib_poly_roots_oracle_degree_lb_rat`, `PvPBridge.mathlib_poly_roots_oracle_degree_lb_real`, `PvPBridge.pvpcore_diffPoly_mathlib_roots_lb`**:
  Independent Mathlib certification of `M + 1 ≤ 2 * T` over `ℚ[X]` and `ℝ[X]` directly via `Polynomial.card_roots'`.
- **`PvPCore.OracleSlice.oPi_involutive`, `PvPCore.cl_oracle_alg_correct_and_restores`, `PvPCore.hadamard_frobenius_half_bound`**:
  Explicit involution oracle slice `O = (O_ans, Π)`, exact restoring `CL^O` algorithm on all `U ⊔ S` tapes via pigeonhole prefix search, and the `H^{⊗4n}` Frobenius beat `4 * |B_n|² ≤ 2^{4n}` for `|B_n| ≤ 2^{n+1}` (`n ≥ 2`).
- **`PvPCore.htF2_kernel_indep_basis`, `PvPCore.htF2_exists_dual_basis`, `PvPCore.htF2_kernel_count_eq`, `PvPCore.symplectic_lagrangian_double_intersection`, `PvPCore.symplectic_clifford_isotropic_half_support`, `PvPBridge.symplectic_clifford_zmod2_real_density`**:
  Constructive `𝔽₂` hyperplane restriction, Gram-Schmidt dual basis, exact kernel cardinality `2^{c-k}`, and full `c`-dimensional Lagrangian extension proving that every symplectic matrix `M ∈ Sp(2c, 𝔽₂)` admits a Lagrangian `L` intersecting both `Z_0` and `M⁻¹(Z_0)` in dimensions `⌊c/2⌋` and `⌈c/2⌉`, with support sizes `|S₁| = 2^{⌈c/2⌉}`, `|S₂| = 2^{⌊c/2⌋}`, and real density `|S₁ ∪ S₂| / 2^c ≤ 2 / 2^{⌊c/2⌋}`.

---

## Build & Axiom Audit Ledger

| Layer | Build Target | Audited Declarations | Axioms Used | `sorryAx` / Custom Axioms |
| :--- | :--- | :---: | :--- | :---: |
| `PvPCore` (`lean/`) | `lake build` (64 jobs) | 38 (Pillar 26) | `[propext]` / `[propext, Quot.sound]` (**0 `Classical.choice`**) | `0` / `0` |
| `PvPBridge` (`lean-bridge/`) | `lake build` (9943 jobs) | 19 (Module 9) | `[propext]` / `[propext, Classical.choice, Quot.sound]` | `0` / `0` |
