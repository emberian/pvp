/-
  PvPBridge/QuantumWilliamsBridge.lean
  Dual-layer formal bridge connecting `PvPCore.QuantumWilliamsWinWin` (exact algebraic Grover /
  Chebyshev quadratic amplification, sub-quadratic `PromiseBQP` simulation vs. `NEXP ⊈ P/poly`
  win-win, Tseitin variable-blowup ceiling, and constructive `AGG+21` quantum PAC learning $\implies$
  `BQE ⊈ C[n^k]`) with `CslibFrontier` and `Mathlib` on Lean v4.36.0:

  1. Real-Number & Mathlib `Matrix` Grover Bridge (`realLinearOrderedCommRing`):
     - `grover_real_chebyshev_and_quarter_exact`: instantiates `PvPCore.grover_iterate_chebyshev`,
       `PvPCore.grover_one_step_quarter_exact`, and `PvPCore.grover_quadratic_amplification_exists`
       directly over `ℝ`, proving unit-norm conservation `p * a_t^2 + (1 - p) * b_t^2 = 1`,
       exact 1-query certainty at `p = 1/4 : ℝ`, and `O(1 / √p)` constant-weight (`≥ 1/2`)
       amplification over `ℝ`.
     - `grover_2qubit_mathlib_matrix_exact`: bridges `PvPCore.grover_2qubit_concrete_circuit_exact`
       to Mathlib `Matrix (Fin 4) (Fin 4) PvPCore.DyadicQ` via `PvPBridge.pvp_matMul_eq_matrix_mul`.
  2. Williams (`JACM 2014`) Algorithms-to-Lower-Bounds Bridge into `CslibFrontier`:
     - `subquadratic_grover_sat_implies_hard_witness_expLazyDiagonal`: plugs
       `PvPCore.subquadratic_sim_beats_exhaustive_capp` directly into
       `Cslib.Complexity.AlgorithmsToLowerBounds.smallWitnessLanguage_mem_NTIME_of_polyTime` and
       the native multitape nondeterministic exponential hierarchy
       `Cslib.Complexity.expLazyDiagonal_notMem_NTIME`, yielding a zero-extra-axiom witness-circuit
       lower bound whenever a `CircuitSAT` solver simulates Grover in sub-quadratic time
       `TS c ^ q ≤ C * (cQ * 2^(c.1/2) * c.2.size)^p` (`p < 2 * q`) even at clause-index widths
       `q x = 2 * m x` strictly exceeding the `k * |x|` exhaustive-search threshold.
     - `grover_sat_super_exhaustive_budget_inhabited`: certifies in `CslibFrontier`'s
       `ComputableInPolyTime` model that the super-exhaustive width budget and polynomial-time
       decoder parameters `(hq_poly, hr_poly, hs_poly, hD_poly, hq_even, hslack, hsize)` are
       simultaneously inhabited with `k * |x| < q x` for every `1 ≤ k`, `0 < q_e`, `p_e < 2 * q_e`.
     - `williamsEasyWitnessLaw_cslib_nexp_winwin` (conditional on `WilliamsEasyWitnessLaw`):
       instantiates `PvPCore.subquadratic_bqp_disallow_or_circuit_lower_bound` on
       `Cslib.Complexity.NEXP encBits` and `Cslib.Circuits.Boolean.PPoly`.
     - `subquadratic_bqp_and_mcsp_npHard_implies_exp_not_subset_PPoly` (conditional on
       `WilliamsEasyWitnessLaw` and `MCSP` `NP`-hardness): combines Williams's win-win
       with Murray–Williams `Cslib.Complexity.EXP_eq_NEXP_of_MCSP_npHard_of_EXP_subset_PPoly` to
       derive `EXP ⊈ P/poly` from `NP`-hardness of `MCSP` + sub-quadratic `PromiseBQP` simulation.
  3. Tseitin Variable-Blowup Ceiling on `Cslib.Circuits.Boolean.tseitinSatCNF`:
     - `tseitinFloorSqrt_eq_natSqrt`: exact agreement `PvPCore.tseitinFloorSqrt k = Nat.sqrt k`.
     - `tseitinSatCNF_linear_savings_iff`: exact equisatisfiability, 3-CNF width, clause count
       `1 + 3 * c.size`, and wire-count savings threshold `(n + c.size) / B < n ↔ c.size < n * (B - 1)`
       for any `c : Circuit signature n 1`.
     - `tseitinSatCNF_quadratic_and_poly_circuit_stalls`: proves that for every `n ≥ 5` and every
       circuit `c : Circuit signature n 1` in the superquadratic sub-exponential regime
       `n^2 ≤ c.size` with `n + c.size < 2^n` (including `c.size = n^2` unconditionally), the
       Tseitin wire count `V = n + c.size` satisfies `n < V / B` for ALL `1 ≤ B ≤ Nat.log2 V`
       (including `B = Nat.log2 V` and `B = Nat.sqrt (Nat.log2 V)`), contrasting directly with
       Grover's multiplicative `2^{n/2} * s` scaling (`PvPCore.grover_vs_tseitin_poly_circuit_contrast`).
  4. `AGG+21` Constructive Density & Quantum Learning $\implies$ `Cslib.Circuits.Boolean.NaturalProof`,
     `SIZE`, and `PPoly`:
     - `allBoolVecs_filter_length_eq_ncard`: exact cardinality equality between
       `PvPCore.allBoolVecs (2^n)` filtering and `Set.ncard` via `Cslib.MCSP.truthTable n`.
     - `agg_theorem_3_1_implies_naturalProof_isLarge` and `agg_theorem_3_1_quantum_circuits_isLarge`:
       lifts `PvPCore.agg_theorem_3_1_union_bound_density` and
       `PvPCore.agg_theorem_3_1_quantum_circuit_density` to `Cslib.Circuits.Boolean.NaturalProof.IsLarge`.
     - `padded_hardTable_notMem_cslib_SIZE`: connects `PvPCore.padded_hardTable_escapes_poly_circuits`
       directly to `Cslib.Circuits.Boolean.computableFunctions` and `Cslib.Circuits.Boolean.SIZE`.
     - `agg21_cslib_learning_implies_bqe_not_subset_SIZE` and
       `agg21_cslib_universal_bqe_not_subset_PPoly` (conditional on the `AGG21Framework`
       hypothesis premises): instantiates
       `PvPCore.agg_theorem_1_learning_implies_bqe_not_subset_poly` on `Cslib.Circuits.Boolean.SIZE`
       and `Cslib.Circuits.Boolean.PPoly`.
-/

import PvPCore.QuantumWilliamsWinWin
import PvPBridge.DyadicCrtBQL
import PvPBridge.KolmogorovEFIBridge
import PvPBridge.NaturalProofsBridge
import PvPBridge.QuantumMCSPBridge
import CslibFrontier.Computability.Circuit.Boolean.Tseitin
import CslibFrontier.Computability.Circuit.Boolean.PPoly
import CslibFrontier.Computability.Circuit.Boolean.NaturalProof
import CslibFrontier.Computability.Complexity.Classes.EXP
import CslibFrontier.Computability.Complexity.Classes.AlgorithmsToLowerBounds
import CslibFrontier.Computability.MCSP.HardnessConsequences
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

open scoped Matrix BigOperators Finset

namespace PvPBridge

open Filter
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.SuccinctVerifier
open Cslib.MCSP Cslib.Complexity Cslib.Complexity.AlgorithmsToLowerBounds
open Cslib.Turing
open Turing.MultiTapeTM

/-! ### Section 1: Real-Number Grover Quadratic Amplification & 2-Qubit Mathlib `Matrix` Bridge -/

section RealGroverBridge

/-- `PvPCore.LinearOrderedCommRing ℝ` bridge instance (kept as a local instance inside this section
    to avoid global typeclass interference with Mathlib). -/
@[instance_reducible]
def realLinearOrderedCommRing : PvPCore.LinearOrderedCommRing ℝ where
  add_comm := add_comm
  add_assoc := add_assoc
  zero_add := zero_add
  add_neg := add_neg_cancel
  sub_eq_add_neg := sub_eq_add_neg
  mul_comm := mul_comm
  mul_assoc := mul_assoc
  one_mul := one_mul
  left_distrib := left_distrib
  zero_lt_one := zero_lt_one
  lt_irrefl := lt_irrefl
  lt_trans := lt_trans
  lt_trichotomy := lt_trichotomy
  add_lt_add_left := fun h c => by linarith
  mul_pos := mul_pos

local instance : PvPCore.LinearOrderedCommRing ℝ := realLinearOrderedCommRing

private theorem real_pvp_natCast (n : ℕ) :
    PvPCore.CommRingOps.natCast n = (n : ℝ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [PvPCore.CommRingOps.natCast_succ, ih]
      push_cast
      rfl

private theorem real_pvp_le_iff (a b : ℝ) :
    PvPCore.LinearOrderedCommRing.le a b ↔ a ≤ b :=
  le_iff_lt_or_eq.symm

/-- **`grover_real_chebyshev_and_quarter_exact`**:
    Instantiating `PvPCore.grover_norm_invariant`, `PvPCore.grover_one_step_quarter_exact`, and
    `PvPCore.grover_quadratic_amplification_exists` directly over Mathlib's `ℝ`:
    1. Exact unit-norm conservation `p * a_t^2 + (1 - p) * b_t^2 = 1` for every step `t : ℕ`,
    2. Exact 1-query certainty at `p = 1/4 : ℝ` (`a_1 = 2`, `b_1 = 0`, `p * a_1^2 = 1`),
    3. Exact `O(1 / √p)` quadratic amplification over `ℝ`: for any `0 < p ≤ 1 : ℝ`, there exists
       `t : ℕ` with `2 * (t - 1) * t * p ≤ 1` and `(1 : ℝ) / 2 ≤ p * a_t^2`. -/
theorem grover_real_chebyshev_and_quarter_exact (p : ℝ) :
    (∀ t : ℕ, p * (PvPCore.groverCoeffA p t) ^ 2 +
        (1 - p) * (PvPCore.groverCoeffB p t) ^ 2 = 1) ∧
    (4 * p = 1 →
      PvPCore.groverCoeffA p 1 = 2 ∧
      PvPCore.groverCoeffB p 1 = 0 ∧
      p * (PvPCore.groverCoeffA p 1) ^ 2 = 1) ∧
    (0 < p → p ≤ 1 →
      ∃ t : ℕ, (2 * (t - 1) * t : ℕ) * p ≤ 1 ∧
        (1 : ℝ) / 2 ≤ p * (PvPCore.groverCoeffA p t) ^ 2) := by
  refine ⟨fun t => ?_, fun h4 => ?_, fun hp_pos hp_le => ?_⟩
  · have hinv := PvPCore.grover_norm_invariant p t
    simpa only [sq] using hinv
  · have hA1 : PvPCore.groverCoeffA p 1 = 2 := by
      rw [PvPCore.groverCoeffA_one, real_pvp_natCast 3, real_pvp_natCast 4]
      norm_num
      linarith
    have hB1 : PvPCore.groverCoeffB p 1 = 0 := by
      rw [PvPCore.groverCoeffB_one, real_pvp_natCast 4]
      norm_num
      linarith
    refine ⟨hA1, hB1, ?_⟩
    rw [hA1]
    linarith
  · obtain ⟨T, hT⟩ := exists_nat_gt (1 / p)
    have hT_bound : (1 : ℝ) < PvPCore.CommRingOps.natCast (2 * T * (T + 1)) * p := by
      rw [real_pvp_natCast]
      have h1 : 1 < (T : ℝ) * p := (div_lt_iff₀ hp_pos).mp hT
      have hle : (T : ℝ) ≤ ((2 * T * (T + 1) : ℕ) : ℝ) := by
        exact_mod_cast (show T ≤ 2 * T * (T + 1) by nlinarith)
      exact lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_right hle hp_pos.le)
    obtain ⟨t, _, ht_time, ht_amp⟩ :=
      PvPCore.grover_quadratic_amplification_exists hp_pos
        ((real_pvp_le_iff p 1).mpr hp_le) T hT_bound
    rw [real_pvp_le_iff, real_pvp_natCast] at ht_time
    rw [real_pvp_le_iff, real_pvp_natCast] at ht_amp
    refine ⟨t, ht_time, ?_⟩
    have hsq : PvPCore.groverCoeffA p t * PvPCore.groverCoeffA p t =
        (PvPCore.groverCoeffA p t) ^ 2 := (sq _).symm
    rw [hsq] at ht_amp
    norm_num at ht_amp
    linarith

/-- **`grover_2qubit_mathlib_matrix_exact`**:
    Bridges `PvPCore.grover_2qubit_concrete_circuit_exact` into Mathlib `Matrix (Fin 4) (Fin 4) DyadicQ`:
    the 1-query 2-qubit Grover circuit `grover2QubitCircuit` (composed as a Mathlib matrix product
    `U_diff * (U_oracle * U_init)` over `PvPCore.DyadicQ`) maps `|00⟩` deterministically to `-|11⟩`
    with exact amplitude `-1`, vanishing amplitudes on all unmarked basis states, and exact Born
    acceptance probability `(-1)^2 = 1` (`100%` certainty from initial weight `1/4`). -/
theorem grover_2qubit_mathlib_matrix_exact :
    let Uinit : Matrix (Fin 4) (Fin 4) PvPCore.DyadicQ :=
      Matrix.of (PvPCore.evalCircuitMat PvPCore.grover2QubitInit)
    let Uorac : Matrix (Fin 4) (Fin 4) PvPCore.DyadicQ :=
      Matrix.of (PvPCore.evalCircuitMat PvPCore.grover2QubitOracle)
    let Udiff : Matrix (Fin 4) (Fin 4) PvPCore.DyadicQ :=
      Matrix.of (PvPCore.evalCircuitMat PvPCore.grover2QubitDiffusion)
    let Utot : Matrix (Fin 4) (Fin 4) PvPCore.DyadicQ :=
      Matrix.of (PvPCore.evalCircuitMat PvPCore.grover2QubitCircuit)
    let psi := Utot.mulVec (fun j : Fin 4 => if j.val = 0 then (1 : PvPCore.DyadicQ) else 0)
    Utot = Udiff * (Uorac * Uinit) ∧
    psi ⟨3, by decide⟩ = -1 ∧
    (∀ i : Fin 4, i.val ≠ 3 → psi i = 0) ∧
    (∑ i : Fin 4, if PvPCore.groverMark11 i then psi i * psi i else 0) = 1 := by
  dsimp only
  have hfact : Matrix.of (PvPCore.evalCircuitMat PvPCore.grover2QubitCircuit) =
      Matrix.of (PvPCore.evalCircuitMat PvPCore.grover2QubitDiffusion) *
        (Matrix.of (PvPCore.evalCircuitMat PvPCore.grover2QubitOracle) *
          Matrix.of (PvPCore.evalCircuitMat PvPCore.grover2QubitInit)) := by
    unfold PvPCore.grover2QubitCircuit
    rw [PvPCore.evalCircuitMat_append, PvPCore.evalCircuitMat_append,
        pvp_matMul_eq_matrix_mul, pvp_matMul_eq_matrix_mul]
  have hcol : ∀ i : Fin 4,
      (Matrix.of (PvPCore.evalCircuitMat PvPCore.grover2QubitCircuit)).mulVec
        (fun j : Fin 4 => if j.val = 0 then (1 : PvPCore.DyadicQ) else 0) i =
      PvPCore.evalCircuitMat PvPCore.grover2QubitCircuit i ⟨0, by decide⟩ := by
    intro i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [Finset.sum_eq_single (⟨0, by decide⟩ : Fin 4)]
    · simp
    · intro j _ hj
      have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
      simp [hj0]
    · intro h0
      exact absurd (Finset.mem_univ _) h0
  obtain ⟨_, _, _, _, hamp, hweight⟩ := PvPCore.grover_2qubit_concrete_circuit_exact
  refine ⟨hfact, ?_, ?_, ?_⟩
  · rw [hcol, hamp]; rfl
  · intro i hi; rw [hcol, hamp]; simp [hi]
  · simp_rw [hcol]
    rw [← pvp_finSum_eq_univ_sum]
    exact hweight

end RealGroverBridge

/-! ### Section 2: Williams (`JACM 2014`) Sub-Quadratic `PromiseBQP` Simulation $\implies$
    Native `CslibFrontier` Witness-Circuit Lower Bounds & `NEXP`/`EXP ⊈ P/poly` -/

section WilliamsCslibBridge

/-- **`subquadratic_grover_sat_implies_hard_witness_expLazyDiagonal`** (Zero-Extra-Axiom End-to-End
    Bridge into `CslibFrontier`'s Native Multitape Turing Machine Hierarchy):
    Plugs `PvPCore.subquadratic_sim_beats_exhaustive_capp` directly into
    `Cslib.Complexity.AlgorithmsToLowerBounds.smallWitnessLanguage_mem_NTIME_of_polyTime` and
    `Cslib.Complexity.expLazyDiagonal_notMem_NTIME`:
    Suppose a deterministic `CircuitSAT` solver `sat` (running in time `TS`) simulates padded Grover
    `CircuitSAT` (`T_Q = cQ * 2^(n/2) * s`) in **sub-quadratic** time
    `(TS c) ^ q_e ≤ C_sim * (cQ * 2 ^ (c.1 / 2) * c.2.size) ^ p_e` (`0 < q_e`, `p_e < 2 * q_e`,
    `gap := 2 * q_e - p_e ≥ 1`).
    Then for any polynomial-time uniform succinct 3-CNF decoder family `D` reducing
    `expLazyDiagonal k` (`1 ≤ k`) with even clause-index width `q x = 2 * m x` satisfying the
    **strictly super-exhaustive width budget**
    `2 * m x ≤ k * x.length + (gap * m x) / (2 * q_e)` (exceeding exhaustive search `2 * m x ≤ k * |x|`
    by the constant factor `1 / (1 - gap / (4 * q_e)) > 1`) and polynomial query size
    `(D x).size + 3 * s x + 17 ≤ A * (2 * m x + 1) ^ deg`, there **unconditionally** exists a
    satisfiable instance `x` whose **every** satisfying assignment has De Morgan circuit complexity
    strictly greater than `s x`. -/
theorem subquadratic_grover_sat_implies_hard_witness_expLazyDiagonal
    {q r s m : List Bool → ℕ}
    {D : ∀ x, Circuit signature (q x) (3 * (r x + 1))}
    {k p_e q_e C_sim cQ A deg : ℕ}
    {sat : (Σ n, Circuit signature n 1) → Bool}
    {TS SS : (Σ n, Circuit signature n 1) → ℕ}
    (hk : 1 ≤ k) (hq_pos : 0 < q_e) (hsub : p_e < 2 * q_e)
    (hred : ∀ x, (toCNF (D x)).Satisfiable ↔ x ∈ expLazyDiagonal k)
    (hq_poly : ComputableInPolyTime q encBits encUnary)
    (hr_poly : ComputableInPolyTime r encBits encUnary)
    (hs_poly : ComputableInPolyTime s encBits encUnary)
    (hD_poly : ComputableInPolyTime (fun x => (D x).code) encBits encCode)
    (hsat : ComputableInO sat (encCircuit 1) encBool TS SS)
    (hspec : ∀ c, sat c = true ↔ c ∈ CircuitSAT)
    (hsim : ∀ c : Σ n, Circuit signature n 1,
      (TS c) ^ q_e ≤ C_sim * (cQ * 2 ^ (c.1 / 2) * c.2.size) ^ p_e)
    (hq_even : ∀ x, q x = 2 * m x)
    (hslack : ∀ x, 2 * m x ≤ k * x.length + ((2 * q_e - p_e) * m x) / (2 * q_e))
    (hsize : ∀ x, (D x).size + 3 * s x + 17 ≤ A * (2 * m x + 1) ^ deg) :
    ∃ x, (toCNF (D x)).Satisfiable ∧
      ∀ a : BitString (r x) → Bool, (toCNF (D x)).eval a = true →
        s x < complexity interpretation (single a) := by
  let gap := 2 * q_e - p_e
  obtain ⟨m0, hm0⟩ :=
    PvPCore.subquadratic_sim_beats_exhaustive_capp p_e q_e C_sim cQ A deg hq_pos hsub
  let C_small : ℕ := C_sim * (cQ * 2 ^ m0 * (A * (2 * m0 + 1) ^ deg)) ^ p_e
  -- Step 1: Bound `TS c ≤ 2 ^ (k * x.length) + C_small` for every query circuit `c`.
  have hTS_bound : ∀ x (c : Σ n, Circuit signature n 1), c.1 = q x →
      c.2.size ≤ (D x).size + 3 * s x + 17 →
      TS c ≤ 2 ^ (k * x.length) + C_small := by
    intro x c hc1 hcsize
    have hwidth : c.1 = 2 * m x := hc1.trans (hq_even x)
    have hhalf : c.1 / 2 = m x := by rw [hwidth]; omega
    have hcs_poly : c.2.size ≤ A * (2 * m x + 1) ^ deg := hcsize.trans (hsize x)
    have hsim_c : (TS c) ^ q_e ≤ C_sim * (cQ * 2 ^ (m x) * c.2.size) ^ p_e := by
      simpa only [hhalf] using hsim c
    by_cases hm : m0 ≤ m x
    · have hsav := (hm0 (m x) c.2.size (TS c) hm hcs_poly hsim_c).2.1
      have hpow_le : 2 ^ (2 * m x) ≤ 2 ^ (k * x.length) * 2 ^ ((gap * m x) / (2 * q_e)) := by
        rw [← Nat.pow_add]
        exact Nat.pow_le_pow_right (by omega) (hslack x)
      have hmul_lt : TS c * 2 ^ ((gap * m x) / (2 * q_e)) <
          2 ^ (k * x.length) * 2 ^ ((gap * m x) / (2 * q_e)) :=
        lt_of_lt_of_le hsav hpow_le
      have hlt : TS c < 2 ^ (k * x.length) :=
        Nat.lt_of_mul_lt_mul_right hmul_lt
      omega
    · have hmlt : m x ≤ m0 := by omega
      have hbase_le : cQ * 2 ^ (m x) * c.2.size ≤ cQ * 2 ^ m0 * (A * (2 * m0 + 1) ^ deg) := by
        have h1 : 2 ^ (m x) ≤ 2 ^ m0 := Nat.pow_le_pow_right (by omega) hmlt
        have h2 : c.2.size ≤ A * (2 * m0 + 1) ^ deg :=
          hcs_poly.trans (Nat.mul_le_mul_left A (Nat.pow_le_pow_left (by omega) deg))
        exact Nat.mul_le_mul (Nat.mul_le_mul_left cQ h1) h2
      have hts_le_pow : TS c ≤ (TS c) ^ q_e := Nat.le_self_pow (by omega) (TS c)
      have hts_le_C : TS c ≤ C_small :=
        hts_le_pow.trans (hsim_c.trans (Nat.mul_le_mul_left C_sim (Nat.pow_le_pow_left hbase_le p_e)))
      exact hts_le_C.trans (Nat.le_add_left _ _)
  -- Step 2: Invoke `smallWitnessLanguage_mem_NTIME_of_polyTime`.
  obtain ⟨p, hp_poly, hmem_pt⟩ :=
    smallWitnessLanguage_mem_NTIME_of_polyTime (t := fun n => 2 ^ (k * n) + C_small)
      hq_poly hr_poly hs_poly hD_poly hsat hspec hTS_bound
  -- Step 3: Absorb `p n + C_small` into `O(2 ^ (k * n))` via `PolynomiallyBounded.eventually_lt_two_pow`.
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp hp_poly.eventually_lt_two_pow
  let C_p : ℕ := (Finset.range N0).sup p
  have hp_all : ∀ n : ℕ, p n ≤ 2 ^ (k * n) + C_p := by
    intro n
    by_cases hn : N0 ≤ n
    · have hlt := hN0 n hn
      have hkn : n ≤ k * n := Nat.le_mul_of_pos_left n hk
      have hpow : 2 ^ n ≤ 2 ^ (k * n) := Nat.pow_le_pow_right (by omega) hkn
      omega
    · have hmem_range : n ∈ Finset.range N0 := Finset.mem_range.mpr (by omega)
      have hle_sup : p n ≤ C_p := Finset.le_sup (f := p) hmem_range
      exact hle_sup.trans (Nat.le_add_left _ _)
  let C_tot : ℕ := 2 + C_p + C_small
  have hmem_exp : smallWitnessLanguage D s ∈ NTIME encBits (fun n => 2 ^ (k * n)) := by
    refine NTIME_mono_of_le_mul_add (C := C_tot) (fun n => ?_) hmem_pt
    have hpn := hp_all n
    have h2 : 2 * 2 ^ (k * n) ≤ C_tot * 2 ^ (k * n) :=
      Nat.mul_le_mul_right _ (by dsimp [C_tot]; omega)
    dsimp [C_tot] at h2 ⊢
    omega
  -- Step 4: Contradict `expLazyDiagonal_notMem_NTIME k`.
  classical
  by_contra hall
  push Not at hall
  refine expLazyDiagonal_notMem_NTIME k ?_
  have heq : expLazyDiagonal k = smallWitnessLanguage D s := by
    ext x
    rw [← hred x]
    refine ⟨fun hx => ?_, fun ⟨W, _, hW⟩ => ⟨_, hW⟩⟩
    obtain ⟨a, ha, hsize_a⟩ := hall x hx
    obtain ⟨W, hW, hWsize⟩ := complexity_le_iff.mp hsize_a
    exact ⟨W, hWsize, by rwa [funext (Circuit.computes_single_iff.mp hW)]⟩
  rwa [heq]

/-- **`grover_sat_super_exhaustive_budget_inhabited`** (Kernel-Certified Simultaneous
    Satisfiability of the Super-Exhaustive Budget & `ComputableInPolyTime` Decoder Constraints):
    For every diagonal exponent `1 ≤ k` and every sub-quadratic Grover simulation exponent pair
    `(p_e, q_e)` with `0 < q_e` and `p_e < 2 * q_e`, choosing
    `m x := (2 * q_e * (k * x.length)) / (2 * q_e + p_e)`, `q x := 2 * m x`, `r x := m x`,
    `s x := m x`, and an explicit 1-gate De Morgan circuit family `D_triv` simultaneously
    inhabits all parameter and `CslibFrontier` `ComputableInPolyTime` constraints
    `(hq_poly, hr_poly, hs_poly, hD_poly, hq_even, hslack, hsize)` of
    `subquadratic_grover_sat_implies_hard_witness_expLazyDiagonal`, with non-degenerate growing
    witness dimension `r x = s x = m x` and strictly super-exhaustive clause-index width
    `k * x.length < q x` on all inputs of length at least `2 * (2 * q_e + p_e)`. -/
theorem grover_sat_super_exhaustive_budget_inhabited
    {k p_e q_e : ℕ} (hk : 1 ≤ k) (hq_pos : 0 < q_e) (hsub : p_e < 2 * q_e) :
    ∃ (q r s m : List Bool → ℕ)
      (D_triv : ∀ x, Circuit signature (q x) (3 * (r x + 1)))
      (A deg : ℕ),
      ComputableInPolyTime q encBits encUnary ∧
      ComputableInPolyTime r encBits encUnary ∧
      ComputableInPolyTime s encBits encUnary ∧
      ComputableInPolyTime (fun x => (D_triv x).code) encBits encCode ∧
      (∀ x, q x = 2 * m x) ∧
      (∀ x, 2 * m x ≤ k * x.length + ((2 * q_e - p_e) * m x) / (2 * q_e)) ∧
      (∀ x, (D_triv x).size + 3 * s x + 17 ≤ A * (2 * m x + 1) ^ deg) ∧
      (∀ x : List Bool, 2 * (2 * q_e + p_e) ≤ x.length →
        k * x.length < q x ∧ 0 < r x ∧ 0 < s x) := by
  let num : List Bool → ℕ := fun x => (2 * q_e) * (k * x.length)
  let den : ℕ := 2 * q_e + p_e
  let m : List Bool → ℕ := fun x => num x / den
  let q : List Bool → ℕ := fun x => 2 * m x
  let r : List Bool → ℕ := m
  let s : List Bool → ℕ := m
  let D_triv : ∀ x, Circuit signature (q x) (3 * (r x + 1)) := fun _ =>
    ⟨.gate .empty ⟨(.const true : Op), Fin.elim0⟩, fun _ => .gate 0⟩
  have hlen_u : ComputableInPolyTime (fun x : List Bool => x.length) encBits encUnary :=
    (ComputableInPolyTime.length_list encBool).comp ComputableInPolyTime.bitsToList
  have hnum_u : ComputableInPolyTime num encBits encUnary := by
    dsimp [num]
    have hklen : ComputableInPolyTime (fun x : List Bool => k * x.length) encBits encUnary :=
      ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const k) hlen_u
    exact ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (2 * q_e)) hklen
  have hm_bin : ComputableInPolyTime m encBits encNat :=
    ComputableInPolyTime.binary_div.comp
      ((ComputableInPolyTime.unary_to_binary.comp hnum_u).prod (ComputableInPolyTime.const den))
  have hm_poly : ComputableInPolyTime m encBits encUnary :=
    ComputableInPolyTime.binary_to_unary_bounded hm_bin hnum_u (fun _ => Nat.div_le_self _ _)
  have hq_poly : ComputableInPolyTime q encBits encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hm_poly
  have h3r_u : ComputableInPolyTime (fun x => 3 * (r x + 1)) encBits encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3)
      (ComputableInPolyTime.unary_add' hm_poly (ComputableInPolyTime.const 1))
  have hqb : ComputableInPolyTime q encBits encNat :=
    ComputableInPolyTime.unary_to_binary.comp hq_poly
  have hD_raw :
      ComputableInPolyTime
        (fun x => ([((.const true : Op), ([] : List ℕ))],
          (List.range (3 * (r x + 1))).map (fun _ => q x)))
        encBits encCode :=
    (ComputableInPolyTime.const [((.const true : Op), ([] : List ℕ))]).prod
      (ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp h3r_u)
        (hqb.comp (ComputableInPolyTime.fst encBits encUnary)))
  have hD_poly : ComputableInPolyTime (fun x => (D_triv x).code) encBits encCode := by
    convert hD_raw using 1
    funext x
    simp [D_triv, Circuit.code, Program.code, Line.code]
    rw [show 3 * (r x + 1) = 3 + 3 * r x by omega, List.replicate_add]
    rfl
  refine ⟨q, r, s, m, D_triv, 18, 1, hq_poly, hm_poly, hm_poly, hD_poly, fun _ => rfl,
    fun x => ?_, fun x => ?_, fun x hx => ?_⟩
  · have hm_mul : (2 * q_e + p_e) * m x ≤ (k * x.length) * (2 * q_e) := by
      rw [Nat.mul_comm (2 * q_e + p_e), Nat.mul_comm (k * x.length)]
      exact Nat.div_mul_le_self (2 * q_e * (k * x.length)) (2 * q_e + p_e)
    by_cases hle : 2 * m x ≤ k * x.length
    · exact hle.trans (Nat.le_add_right _ _)
    · have h1 : (2 * m x - k * x.length) * (2 * q_e) + (k * x.length) * (2 * q_e) =
          (4 * q_e) * m x := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        ring
      have h2 : (2 * q_e - p_e) * m x + (2 * q_e + p_e) * m x = (4 * q_e) * m x := by
        rw [← Nat.add_mul]
        congr 1
        omega
      have hdiff : 2 * m x - k * x.length ≤ ((2 * q_e - p_e) * m x) / (2 * q_e) := by
        rw [Nat.le_div_iff_mul_le (by omega : 0 < 2 * q_e)]
        omega
      have hle_add := Nat.add_le_add_left hdiff (k * x.length)
      rwa [Nat.add_sub_of_le (by omega : k * x.length ≤ 2 * m x)] at hle_add
  · have hDsize : (D_triv x).size = 1 := rfl
    rw [hDsize, pow_one]
    dsimp [s]
    omega
  · let N := k * x.length
    have hN_ge : 2 * (2 * q_e + p_e) ≤ N := by
      have h1 : x.length ≤ k * x.length := Nat.le_mul_of_pos_left x.length hk
      dsimp [N]; omega
    have hhalf_le : N / 2 + 1 ≤ m x := by
      dsimp [m, num, den]
      change N / 2 + 1 ≤ (2 * q_e * N) / (2 * q_e + p_e)
      rw [Nat.le_div_iff_mul_le (by omega : 0 < 2 * q_e + p_e)]
      have hdiv2 : 2 * (N / 2) ≤ N := Nat.mul_div_le N 2
      have hgap : 1 ≤ 2 * q_e - p_e := by omega
      have hgap_mul : 2 * (2 * q_e + p_e) ≤ (2 * q_e - p_e) * N := by
        calc 2 * (2 * q_e + p_e) = 1 * (2 * (2 * q_e + p_e)) := (Nat.one_mul _).symm
          _ ≤ (2 * q_e - p_e) * N := Nat.mul_le_mul hgap hN_ge
      have hsum4 : (2 * q_e - p_e) * N + (2 * q_e + p_e) * N = 2 * (2 * q_e * N) := by
        rw [← Nat.add_mul]
        have h4 : (2 * q_e - p_e) + (2 * q_e + p_e) = 4 * q_e := by omega
        rw [h4]
        ring
      have htwice : 2 * ((N / 2 + 1) * (2 * q_e + p_e)) ≤ 2 * (2 * q_e * N) := by
        calc 2 * ((N / 2 + 1) * (2 * q_e + p_e))
            = (2 * (N / 2) + 2) * (2 * q_e + p_e) := by ring
          _ ≤ (N + 2) * (2 * q_e + p_e) := Nat.mul_le_mul_right _ (by omega)
          _ = (2 * q_e + p_e) * N + 2 * (2 * q_e + p_e) := by ring
          _ ≤ (2 * q_e + p_e) * N + (2 * q_e - p_e) * N := Nat.add_le_add_left hgap_mul _
          _ = 2 * (2 * q_e * N) := by rw [Nat.add_comm, hsum4]
      omega
    refine ⟨?_, ?_, ?_⟩
    · change N < 2 * m x; omega
    · dsimp [r]; omega
    · dsimp [s]; omega

/-- **`williamsEasyWitnessLaw_cslib_nexp_winwin`** (Conditional on `PvPCore.WilliamsEasyWitnessLaw`,
    contrasting with the mechanized `CslibFrontier` witness-circuit reduction
    `subquadratic_grover_sat_implies_hard_witness_expLazyDiagonal`):
    Direct instantiation of `PvPCore.subquadratic_bqp_disallow_or_circuit_lower_bound` on
    `Cslib.Complexity.NEXP encBits` and `Cslib.Circuits.Boolean.PPoly`:
    under the `WilliamsEasyWitnessLaw` hypothesis premise, EITHER every deterministic simulator of
    `PromiseBQTIME(O(L))` requires `Ω(L^{2 - o(1)})` time (`¬ HasSubquadraticBQPSim`), OR
    `NEXP ⊈ P/poly`. -/
theorem williamsEasyWitnessLaw_cslib_nexp_winwin {DetTime : ℕ → ℕ → ℕ} {cQ : ℕ}
    (hW : PvPCore.WilliamsEasyWitnessLaw (Language Bool)
      (fun L => (L : Set (List Bool)) ∈ NEXP encBits) (fun L => L ∈ PPoly) DetTime) :
    (PvPCore.HasSubquadraticBQPSim DetTime cQ →
      ∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ PPoly) ∧
    ((∀ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits → L ∈ PPoly) →
      ¬ PvPCore.HasSubquadraticBQPSim DetTime cQ) ∧
    (¬ PvPCore.HasSubquadraticBQPSim DetTime cQ ∨
      ∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ PPoly) := by
  classical
  obtain ⟨h1, h2, h3⟩ := PvPCore.subquadratic_bqp_disallow_or_circuit_lower_bound (cQ := cQ) hW
  exact ⟨h1, h2, h3⟩

/-- **`subquadratic_bqp_and_mcsp_npHard_implies_exp_not_subset_PPoly`** (Conditional on
    `PvPCore.WilliamsEasyWitnessLaw` and `NPHard MCSP.encInstance MCSP`, contrasting with the
    mechanized `CslibFrontier` witness-circuit reduction
    `subquadratic_grover_sat_implies_hard_witness_expLazyDiagonal`):
    Combining `PvPCore.subquadratic_bqp_disallow_or_circuit_lower_bound` with Murray–Williams
    Theorem 4.1 (`Cslib.Complexity.EXP_eq_NEXP_of_MCSP_npHard_of_EXP_subset_PPoly`):
    under `NPHard MCSP.encInstance MCSP` and the `WilliamsEasyWitnessLaw` hypothesis premise, any
    sub-quadratic deterministic simulation of `PromiseBQP` (`HasSubquadraticBQPSim`) forces
    **`EXP ⊈ P/poly`**. -/
theorem subquadratic_bqp_and_mcsp_npHard_implies_exp_not_subset_PPoly
    {DetTime : ℕ → ℕ → ℕ} {cQ : ℕ}
    (hHard : NPHard MCSP.encInstance MCSP)
    (hW : PvPCore.WilliamsEasyWitnessLaw (Language Bool)
      (fun L => (L : Set (List Bool)) ∈ NEXP encBits) (fun L => L ∈ PPoly) DetTime)
    (hsim : PvPCore.HasSubquadraticBQPSim DetTime cQ) :
    ¬ (EXP encBits ⊆ PPolyOn encBits) := by
  intro hEXP_sub
  obtain ⟨L, hL_nexp, hL_notPPoly⟩ := (williamsEasyWitnessLaw_cslib_nexp_winwin hW).1 hsim
  have heq := EXP_eq_NEXP_of_MCSP_npHard_of_EXP_subset_PPoly hHard hEXP_sub encBits
  have hL_exp : (L : Set (List Bool)) ∈ EXP encBits := heq.symm ▸ hL_nexp
  have hL_ppolyOn : (L : Set (List Bool)) ∈ PPolyOn encBits := hEXP_sub hL_exp
  exact hL_notPPoly (mem_PPolyOn_encBits_iff.mp hL_ppolyOn)

end WilliamsCslibBridge

/-! ### Section 3: Tseitin Variable-Blowup Ceiling on `Cslib.Circuits.Boolean.tseitinSatCNF` -/

section TseitinCslibBridge

/-- Exact equality between our `Classical.choice`-free `PvPCore.tseitinFloorSqrt` and Lean's
    `Nat.sqrt`. -/
theorem tseitinFloorSqrt_eq_natSqrt (k : ℕ) :
    PvPCore.tseitinFloorSqrt k = Nat.sqrt k := by
  obtain ⟨hle, hlt⟩ := PvPCore.tseitinFloorSqrt_spec k
  have h1 : PvPCore.tseitinFloorSqrt k ≤ Nat.sqrt k := Nat.le_sqrt.mpr hle
  have h2 : Nat.sqrt k < PvPCore.tseitinFloorSqrt k + 1 := by
    by_contra hge
    have hsq := Nat.mul_le_mul (show PvPCore.tseitinFloorSqrt k + 1 ≤ Nat.sqrt k by omega)
      (show PvPCore.tseitinFloorSqrt k + 1 ≤ Nat.sqrt k by omega)
    have hns := Nat.sqrt_le k
    omega
  omega

/-- **`tseitinSatCNF_linear_savings_iff`**:
    For any single-output De Morgan circuit `c : Circuit signature n 1`, its Tseitin 3-CNF
    `φ := tseitinSatCNF [] n c.code.1 (c.outputs 0).toNat` satisfies:
    1. Every clause of `φ` has width exactly `3`,
    2. `φ` has exactly `1 + 3 * c.size` clauses and is equisatisfiable with `c`, and
    3. For any `#3-SAT` speedup divisor `B ≥ 1`, the Tseitin variable count `V := n + c.size`
       beats exhaustive `2^n` search (`V / B < n`) **if and only if** `c.size < n * (B - 1)`. -/
theorem tseitinSatCNF_linear_savings_iff {n : ℕ} (c : Circuit signature n 1) (B : ℕ) (hB : 1 ≤ B) :
    let φ := tseitinSatCNF [] n c.code.1 (c.outputs 0).toNat
    (∀ C ∈ φ, C.length = 3) ∧
    φ.length = 1 + 3 * c.size ∧
    (φ.Satisfiable ↔ ∃ y : BitString n, c.eval interpretation y 0 = true) ∧
    ((n + c.size) / B < n ↔ c.size < n * (B - 1)) := by
  dsimp only
  refine ⟨fun C hC => length_of_mem_tseitinSatCNF hC, ?_, ?_, ?_⟩
  · rw [length_tseitinSatCNF, List.length_nil, add_zero, Circuit.length_code_fst]
  · simpa using satisfiable_tseitinSatCNF_circuit_iff c (x := []) (Nat.zero_le n)
  · exact PvPCore.tseitin_savings_iff_linear_budget n c.size B hB

/-- **`tseitinSatCNF_quadratic_and_poly_circuit_stalls`**:
    On `Cslib.Circuits.Boolean.tseitinSatCNF`, the variable count `V := n + c.size` stalls at
    superlinear bounds for every `n ≥ 5`:
    1. For exact quadratic circuits (`c.size = n ^ 2`), `n < V / Nat.log2 V`,
       `n < V / Nat.sqrt (Nat.log2 V)`, and `n < V / B` for every `1 ≤ B ≤ Nat.log2 V`.
    2. More generally, for every circuit `c : Circuit signature n 1` in the superquadratic
       sub-exponential regime `n ^ 2 ≤ c.size` with `n + c.size < 2 ^ n`, `n < V / B` for ALL
       `1 ≤ B ≤ Nat.log2 V` (including `B = Nat.log2 V` and `B = Nat.sqrt (Nat.log2 V)`),
       contrasting directly with Grover's multiplicative `2^{n/2} * s` scaling. -/
theorem tseitinSatCNF_quadratic_and_poly_circuit_stalls {n : ℕ} (hn : 5 ≤ n)
    (c : Circuit signature n 1) :
    (c.size = n ^ 2 →
      let V := n + c.size
      (∀ B : ℕ, 1 ≤ B → B ≤ Nat.log2 V → n < V / B) ∧
      n < V / Nat.log2 V ∧
      n < V / Nat.sqrt (Nat.log2 V)) ∧
    (n ^ 2 ≤ c.size → n + c.size < 2 ^ n →
      let V := n + c.size
      (∀ B : ℕ, 1 ≤ B → B ≤ Nat.log2 V → n < V / B) ∧
      n < V / Nat.log2 V ∧
      n < V / Nat.sqrt (Nat.log2 V)) := by
  refine ⟨fun hsq => ?_, fun hge hlt2 => ?_⟩
  · dsimp only
    rw [hsq]
    obtain ⟨_, _, hall, hlog, hsqrt⟩ := PvPCore.tseitin_variable_blowup_stalls_at_superlinear n hn
    rw [tseitinFloorSqrt_eq_natSqrt] at hsqrt
    exact ⟨hall, hlog, hsqrt⟩
  · dsimp only
    set V := n + c.size
    have hV_ge : 30 ≤ V := by
      have : 25 ≤ n * n := Nat.mul_le_mul hn hn
      have : n ^ 2 = n * n := sq n
      omega
    have hlog_pos : 0 < Nat.log2 V :=
      (Nat.le_log2 (by omega)).mpr (by omega)
    have hlog_lt : Nat.log2 V < n := (Nat.log2_lt (by omega)).mpr hlt2
    have hsqrt_pos : 0 < Nat.sqrt (Nat.log2 V) := by
      cases h : Nat.sqrt (Nat.log2 V) with
      | zero => have := Nat.lt_succ_sqrt (Nat.log2 V); rw [h] at this; omega
      | succ _ => exact Nat.succ_pos _
    have hsqrt_le : Nat.sqrt (Nat.log2 V) ≤ Nat.log2 V :=
      (Nat.le_mul_of_pos_left _ hsqrt_pos).trans (Nat.sqrt_le _)
    have hall : ∀ B : ℕ, 1 ≤ B → B ≤ Nat.log2 V → n < V / B := by
      intro B hB1 hBlog
      change n + 1 ≤ V / B
      rw [Nat.le_div_iff_mul_le (by omega)]
      have hBn : B + 1 ≤ n := by omega
      have hmul : (n + 1) * B ≤ n * n := by
        have h1 : n * B + B ≤ n * (B + 1) := by rw [Nat.mul_succ]; omega
        have h2 : n * (B + 1) ≤ n * n := Nat.mul_le_mul_left n hBn
        rw [Nat.succ_mul]; exact h1.trans h2
      have : n * n = n ^ 2 := (sq n).symm
      omega
    exact ⟨hall, hall (Nat.log2 V) hlog_pos le_rfl,
      hall (Nat.sqrt (Nat.log2 V)) hsqrt_pos hsqrt_le⟩

end TseitinCslibBridge

/-! ### Section 4: `AGG+21` Density & Learning $\implies$ `Cslib.Circuits.Boolean.NaturalProof`,
    `SIZE`, and `PPoly` Bridges -/

section AGG21CslibBridge

/-- Exact cardinality bridge between `PvPCore.allBoolVecs (2 ^ n)` filtering and `Set.ncard`
    over `BooleanFunction n` via `Cslib.MCSP.truthTable n`. -/
theorem allBoolVecs_filter_length_eq_ncard {n : ℕ} (P : BitString (2 ^ n) → Bool) :
    ((PvPCore.allBoolVecs (2 ^ n)).filter P).length =
      {f : BooleanFunction n | P (MCSP.truthTable n f) = true}.ncard := by
  have hnd : ((PvPCore.allBoolVecs (2 ^ n)).filter P).Nodup :=
    (PvPCore.nodup_allBoolVecs (2 ^ n)).filter P
  have htoFinset_eq : ((PvPCore.allBoolVecs (2 ^ n)).filter P).toFinset =
      Finset.univ.filter (fun v : BitString (2 ^ n) => P v = true) := by
    ext v
    simp only [List.mem_toFinset, List.mem_filter, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨PvPCore.mem_allBoolVecs v, h⟩⟩
  have hlen : ((PvPCore.allBoolVecs (2 ^ n)).filter P).length =
      #(Finset.univ.filter (fun v : BitString (2 ^ n) => P v = true)) := by
    rw [← List.toFinset_card_of_nodup hnd, htoFinset_eq]
  rw [hlen]
  have hset : (MCSP.truthTable n) '' {f : BooleanFunction n | P (MCSP.truthTable n f) = true} =
      ((Finset.univ.filter (fun v : BitString (2 ^ n) => P v = true) :
        Finset (BitString (2 ^ n))) : Set (BitString (2 ^ n))) := by
    ext v
    simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨f, hf, rfl⟩; exact hf
    · intro hv
      refine ⟨(MCSP.truthTable n).symm v, ?_, Equiv.apply_symm_apply _ v⟩
      simpa only [Equiv.apply_symm_apply] using hv
  rw [← Set.ncard_coe_finset, ← hset,
      Set.ncard_image_of_injective _ (MCSP.truthTable n).injective]

/-- **`agg_theorem_3_1_implies_naturalProof_isLarge`**:
    Lifts `PvPCore.agg_theorem_3_1_union_bound_density` directly into
    `Cslib.Circuits.Boolean.NaturalProof.IsLarge`:
    For any sequence of Boolean hypothesis families `H n : List (BitString (2 ^ n))` and error
    margins `t n ≥ 1` eventually obeying the `AGG+21` Theorem 3.1 union-bound budget
    `2 * (H n).length ≤ 2 ^ (t n / (2 * (2 ^ n / (2 * t n) + 1)))`, the property of functions
    inapproximable by every hypothesis in `H n` holds for at least `1/2` of all `2^(2^n)` functions
    and is **`NaturalProof.IsLarge`** (with constant `c = 1`). -/
theorem agg_theorem_3_1_implies_naturalProof_isLarge
    (H : ∀ n, List (BitString (2 ^ n))) (t : ℕ → ℕ)
    (ht : ∀ᶠ n in atTop, 1 ≤ t n)
    (hbudget : ∀ᶠ n in atTop,
      2 * (H n).length ≤ 2 ^ (t n / (2 * (2 ^ n / (2 * t n) + 1)))) :
    let C : ∀ n, Set (BooleanFunction n) := fun n =>
      {f : BooleanFunction n |
        ∀ h ∈ H n, ¬ (2 ^ n + 2 * t n ≤ 2 * PvPCore.agreeCountVec h (MCSP.truthTable n f))}
    (∀ᶠ n in atTop, 2 ^ 2 ^ n ≤ 2 * (C n).ncard) ∧
    NaturalProof.IsLarge C := by
  dsimp only
  let C : ∀ n, Set (BooleanFunction n) := fun n =>
    {f : BooleanFunction n |
      ∀ h ∈ H n, ¬ (2 ^ n + 2 * t n ≤ 2 * PvPCore.agreeCountVec h (MCSP.truthTable n f))}
  have hhalf : ∀ᶠ n in atTop, 2 ^ 2 ^ n ≤ 2 * (C n).ncard := by
    filter_upwards [ht, hbudget] with n htn hbn
    have hdens := (PvPCore.agg_theorem_3_1_union_bound_density (2 ^ n) (t n) htn (H n) hbn).2
    let P : BitString (2 ^ n) → Bool :=
      fun v => !((H n).any (fun h => decide (2 ^ n + 2 * t n ≤ 2 * PvPCore.agreeCountVec h v)))
    have hncard := allBoolVecs_filter_length_eq_ncard P
    have hset : {f : BooleanFunction n | P (MCSP.truthTable n f) = true} = C n := by
      ext f
      simp only [Set.mem_ofPred_eq, P, C, Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq]
    rw [hset] at hncard
    exact hncard ▸ hdens
  refine ⟨hhalf, 1, ?_⟩
  filter_upwards [hhalf, eventually_ge_atTop 1] with n hn hn1
  refine hn.trans (Nat.mul_le_mul_right _ ?_)
  simpa only [one_mul] using Nat.le_self_pow (by omega : n ≠ 0) 2

/-- **`agg_theorem_3_1_quantum_circuits_isLarge`**:
    Concrete instantiation of `agg_theorem_3_1_implies_naturalProof_isLarge` for ALL size-`≤ s n`
    `{H, X, Z, CNOT, Toffoli}` quantum circuits (`PvPCore.allCircuitsLe (w n) (s n)`):
    whenever `2 * (1 + 3*(w n) + (w n)^2 + (w n)^3)^(s n) ≤ 2 ^ (t n / (2 * (2^n / (2 * t n) + 1)))`
    eventually, the set of functions `(t n / 2^n)`-inapproximable by every size-`≤ s n` quantum
    circuit is **`NaturalProof.IsLarge`** with density `≥ 1/2`. -/
theorem agg_theorem_3_1_quantum_circuits_isLarge
    (w s t : ℕ → ℕ)
    (qEval : ∀ n, PvPCore.CircuitCode (w n) → BooleanFunction n)
    (ht : ∀ᶠ n in atTop, 1 ≤ t n)
    (hbudget : ∀ᶠ n in atTop,
      2 * (1 + 3 * w n + w n ^ 2 + w n ^ 3) ^ s n ≤
        2 ^ (t n / (2 * (2 ^ n / (2 * t n) + 1)))) :
    let H : ∀ n, List (BitString (2 ^ n)) := fun n =>
      (PvPCore.allCircuitsLe (w n) (s n)).map (fun c idx => qEval n c (PvPCore.basisBits idx))
    let C : ∀ n, Set (BooleanFunction n) := fun n =>
      {f : BooleanFunction n |
        ∀ h ∈ H n, ¬ (2 ^ n + 2 * t n ≤ 2 * PvPCore.agreeCountVec h (MCSP.truthTable n f))}
    (∀ᶠ n in atTop, 2 ^ 2 ^ n ≤ 2 * (C n).ncard) ∧
    NaturalProof.IsLarge C := by
  dsimp only
  refine agg_theorem_3_1_implies_naturalProof_isLarge _ t ht ?_
  filter_upwards [hbudget] with n hbn
  rw [List.length_map]
  exact (Nat.mul_le_mul_left 2 (PvPCore.length_allCircuitsLe_bound (w n) (s n)).2).trans hbn

/-- **`padded_hardTable_notMem_cslib_SIZE`**:
    Connects `PvPCore.padded_hardTable_escapes_poly_circuits` directly to `Cslib.Circuits.Boolean.SIZE`
    and `computableFunctions`:
    if every `n`-bit Boolean function of De Morgan circuit complexity `≤ s_cl n` is simulated by some
    size-`≤ s_q n` `w n`-wire quantum circuit under `qEval n` (with `w n ≤ A * (n + 1)^k` and
    `s_q n ≤ B * (n + 1)^d`), then for all sufficiently large `n ≥ n0`, the padded diagonal truth
    table `f_pad` on `m = O(log n)` active bits has De Morgan circuit complexity **strictly greater
    than `s_cl n`** (so any language realizing `f_pad` on slice `n` lies outside `SIZE s_cl`). -/
theorem padded_hardTable_notMem_cslib_SIZE
    (A k B d : ℕ) (w s_q s_cl : ℕ → ℕ)
    (hw : ∀ n, w n ≤ A * (n + 1) ^ k)
    (hsq : ∀ n, s_q n ≤ B * (n + 1) ^ d)
    (qEval : ∀ n, PvPCore.CircuitCode (w n) → BooleanFunction n)
    (hsim : ∀ n (f : BooleanFunction n),
      complexity interpretation (single f) ≤ s_cl n →
      ∃ c : PvPCore.CircuitCode (w n), c.length ≤ s_q n ∧ qEval n c = f) :
    ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n →
      ∃ (m : ℕ) (hm : m ≤ n),
        let f_pad : BooleanFunction n :=
          PvPCore.padPrefix n m hm
            (PvPCore.hardTable (PvPCore.allCircuitsLe (w n) (s_q n))
              (fun c => PvPCore.restrictPrefix n m hm (qEval n c)))
        s_cl n < complexity interpretation (single f_pad) ∧
        (∀ L : Language Bool, L.slice n = f_pad → L ∉ SIZE s_cl) := by
  obtain ⟨n0, hn0⟩ := PvPCore.padded_hardTable_escapes_poly_circuits B d A k w s_q hw hsq
  refine ⟨n0, fun n hn => ?_⟩
  obtain ⟨hm_le, _, hnot⟩ := hn0 n hn
  let E := s_q n * (3 * (Nat.log2 (w n) + 1) + 3)
  let m := Nat.log2 (E + 1) + 1
  refine ⟨m, hm_le, ?_⟩
  dsimp only
  have hgt : s_cl n < complexity interpretation
      (single (PvPCore.padPrefix n m hm_le
        (PvPCore.hardTable (PvPCore.allCircuitsLe (w n) (s_q n))
          (fun c => PvPCore.restrictPrefix n m hm_le (qEval n c))))) := by
    by_contra hle
    push Not at hle
    obtain ⟨c, hclen, hceq⟩ := hsim n _ hle
    exact hnot (qEval n) c hclen hceq
  exact ⟨hgt, fun L hL hSIZE => not_lt_of_ge (hL ▸ hSIZE n) hgt⟩

/-- **`agg21_cslib_learning_implies_bqe_not_subset_SIZE`** (Conditional on the
    `PvPCore.AGG21Framework`, `UniformQuantumPRGLaw`, and `QuantumLearnerFamily` hypothesis
    premises, contrasting with the mechanized `CslibFrontier` witness-circuit reduction
    `subquadratic_grover_sat_implies_hard_witness_expLazyDiagonal`):
    Instantiates `PvPCore.agg_theorem_1_learning_implies_bqe_not_subset_poly` directly on
    `Cslib.Circuits.Boolean.SIZE`:
    under any `AGG21Framework (Language Bool)` hypothesis bundle whose degree-`k` circuit class is
    `SIZE (fun n => k * (n + 1) ^ k)` (with monotone `SliceEasy`), `UniformQuantumPRGLaw`, and
    `QuantumLearnerFamily`, **for every `k : ℕ`, `BQE ⊈ SIZE[k * (n + 1)^k]`**. -/
theorem agg21_cslib_learning_implies_bqe_not_subset_SIZE
    {F : PvPCore.AGG21Framework (Language Bool)} {R : Type} [PvPCore.LinearOrderedCommRing R]
    (hcirc : ∀ k L, F.InCircuitClass k L ↔ L ∈ SIZE (fun n => k * (n + 1) ^ k))
    (hPRG : PvPCore.UniformQuantumPRGLaw F (R := R))
    (hLearn : PvPCore.QuantumLearnerFamily F (R := R))
    (hmono : ∀ (n a b : ℕ) (f : BooleanFunction n), a ≤ b → F.SliceEasy n a f → F.SliceEasy n b f) :
    ∀ k : ℕ, ¬ (∀ L : Language Bool, F.InBQE L → L ∈ SIZE (fun n => k * (n + 1) ^ k)) := by
  intro k hsub
  exact PvPCore.agg_theorem_1_learning_implies_bqe_not_subset_poly hPRG hLearn hmono k
    (fun L hL => (hcirc k L).mpr (hsub L hL))

/-- **`agg21_cslib_universal_bqe_not_subset_PPoly`** (Conditional on the `PvPCore.AGG21Framework`,
    `UniformQuantumPRGLaw`, `QuantumLearnerFamily`, and universal `BQE`-completeness hypothesis
    premises, contrasting with the mechanized `CslibFrontier` witness-circuit reduction
    `subquadratic_grover_sat_implies_hard_witness_expLazyDiagonal`):
    Strengthens `agg21_cslib_learning_implies_bqe_not_subset_SIZE` to full **`BQE ⊈ P/poly`**
    (`Cslib.Circuits.Boolean.PPoly`) via `Cslib.Circuits.Boolean.mem_PPoly_iff_exists_mem_SIZE`:
    under the `AGG21Framework` hypothesis premises, whenever `F.InBQE` contains a language `L_univ`
    whose membership in `SIZE (fun n => c * (n+1)^c)` puts all of `F.InBQE` into some fixed
    polynomial circuit class `F.InCircuitClass k` (e.g., a `BQE`-complete language under
    polynomial-time reductions), `L_univ ∉ PPoly` and hence
    `∃ L : Language Bool, F.InBQE L ∧ L ∉ PPoly`. -/
theorem agg21_cslib_universal_bqe_not_subset_PPoly
    {F : PvPCore.AGG21Framework (Language Bool)} {R : Type} [PvPCore.LinearOrderedCommRing R]
    (hPRG : PvPCore.UniformQuantumPRGLaw F (R := R))
    (hLearn : PvPCore.QuantumLearnerFamily F (R := R))
    (hmono : ∀ (n a b : ℕ) (f : BooleanFunction n), a ≤ b → F.SliceEasy n a f → F.SliceEasy n b f)
    {L_univ : Language Bool} (hU_bqe : F.InBQE L_univ)
    (hU_complete : ∀ c : ℕ, L_univ ∈ SIZE (fun n => c * (n + 1) ^ c) →
      ∃ k : ℕ, ∀ L : Language Bool, F.InBQE L → F.InCircuitClass k L) :
    L_univ ∉ PPoly ∧ ∃ L : Language Bool, F.InBQE L ∧ L ∉ PPoly := by
  have hnot : L_univ ∉ PPoly := by
    intro hPPoly
    obtain ⟨c, hc⟩ := mem_PPoly_iff_exists_mem_SIZE.mp hPPoly
    obtain ⟨k, hk⟩ := hU_complete c hc
    exact PvPCore.agg_theorem_1_learning_implies_bqe_not_subset_poly hPRG hLearn hmono k hk
  exact ⟨hnot, L_univ, hU_bqe, hnot⟩

end AGG21CslibBridge

end PvPBridge
