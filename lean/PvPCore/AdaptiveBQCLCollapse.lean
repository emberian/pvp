/-
  PvPCore/AdaptiveBQCLCollapse.lean
  Exact constructive mechanization (100% Classical.choice-free, zero `sorryAx`) of:

  1. Zero-Clean-Qubit (`s = 0, c = 1`) Clifford+T Coherent `NC^1` Phase Oracle:
     Over `Z[1/sqrt(2), i]` (`ComplexPair DyadicQ`), scalar-phase invariance of unitary
     commutators (`cmatComm_scale_both`), the 1-qubit Clifford+T AND commutator
     `H [X^{x1}, T X^{x2} T†] H = i^{x1 ∧ x2} X^{x1 ∧ x2}` (`cliffordT_1qubit_and_commutator`),
     arbitrary-depth De Morgan formula compilation (`evalCliffordTTree_correct`), and
     the zero-clean-qubit coherent phase oracle `[evalCliffordTTree F x, Z] = (-1)^{F.eval x} I_2`
     (`zero_clean_qubit_nc1_phase_oracle`).

  2. Exact 2-Register Quantum Catalytic Ben-Or–Cleve over `F_4`:
     The finite field `F_4 ≅ F_2[t]/(t^2 + t + 1)` with exact dyadic-rational (`1/2 ∈ Z[1/2]`)
     Fourier transform `dft4`, additive shifts `shiftF4`, phases `phaseF4`, multiplicative
     scalings `scaleF4`, and the `16 × 16` orthogonal 2-qudit gate `wGateF4 ∈ O(16, DyadicQ)`,
     proving `[I_4 ⊗ X_4^a, W_4 (I_4 ⊗ X_4^b) W_4^T] = X_4^{f4Mul a b} ⊗ I_4` with exact `+1`
     global phase (`quantum_ben_or_cleve_f4_mul`) and arbitrary-depth `F_4`-arithmetic formula
     evaluation in 2 registers (16 states vs. classical Ben-Or–Cleve's 3 registers / 64 states).

  3. Algebraic Core of `BQCL ⊆ DQC_1` & Lie-Algebraic Center-Collapse:
     - Exact-catalyst reflection decoupling `U (|s0⟩⟨s0| ⊗ I_c) U^T = |φ⟩⟨φ| ⊗ I_c` (real and
       complex) with zero-error Grover/QSVT iterate decoupling (`exact_catalyst_reflection_decoupling`,
       `exact_catalyst_grover_iterate_decoupling`) and exact Kraus trajectory / scalar-Gram
       factorization (`exact_trajectory_channel_factorization`, `exact_prefix_scalar_gram`).
     - Universal CPTP Choi–Frobenius bound `‖M_F‖_F^2 = Tr(J^2) ≤ (Tr J)^2 = D^2`
       (`psd_gram_trace_sq_le_sq_trace`, `cptp_liouville_frobenius_le_dim_sq`), triangular
       clock-block Frobenius bound, Markov singular-value count bound (`markov_small_sv_count_bound`),
       zero-overshoot truncated Neumann shrinkage, and exact Cauchy–Schwarz `4^c`-cancellation
       (`neumann_small_sv_4c_cancellation`).
     - Dimension-independent algebraic Szegedy/Jordan reflection walk Chebyshev identity
       `Π_0 (-R_0 R_1)^j Π_0 = Π_0 T_j(I - 2 Π_0 Π_1 Π_0) Π_0` (`szegedy_walk_chebyshev_step`,
       `szegedy_walk_projector_chebyshev`, `szegedy_walk_block_encoding_chebyshev`) and exact
       binomial–Chebyshev expansion (`binomial_chebyshev_expansion`).
     - General multiplicativity `matDet (matMul A B) = matDet A * matDet B` over any
       `CommRingOps R`, determinant-center commutator identity `det(A B A^{-1} B^{-1}) = 1`
       (`det_commutator_eq_one`, `center_commutator_root_of_unity`), and the exact `SU(2)`
       rotation commutator trace formula (`su2_rx_rz_commutator_trace`).

  4. Shor–Jordan `DQC_k → DQC_1` Pauli Expansion & Dual-Subspace Oracle Identities:
     - `|0^k⟩⟨0^k| ⊗ I = 2^{-k} ∑_{mask} Z_mask ⊗ I` and the trace decomposition of a `DQC_k`
       expectation into `2^k` single-trace terms (`abqcl_shor_jordan_pauli_projector_decomp`,
       `abqcl_dqck_trace_eq_average_dqc1_pauli_traces`), with the one-clean-qubit Hadamard test
       `Tr((X ⊗ I) C_V (|+⟩⟨+| ⊗ I) C_V^T) = Tr(V)` (`abqcl_dqc1_hadamard_test_trace`).
     - For graph subspaces `S_M = {(x, M x)}`: the Fourier transform of a coset state is flat on
       `S_M^⊥` (`abqcl_dual_subspace_fourier`), the `QNC^0` acceptance probability is exactly
       `1 - 2^{-m}` versus `0` (`abqcl_dual_subspace_qnc0_exact`), and a single `DQC_1` trace query
       moves the normalized trace by at most `2 (2^m - 1) / 2^{2m}`
       (`abqcl_dual_subspace_dqc1_bias_sq_le`).
     - Gate-level `QNC^0` coset sampling `(H^{⊗2m} ⊗ I) U_g (H^{⊗2m} ⊗ I) |0⟩` with exact
       output amplitudes and acceptance `1 - 2^{-m}` versus `0`
       (`abqcl_dual_subspace_qnc0_circuit_exact`).
     - Arbitrary `T`-query `DQC_k` circuits (`k` clean qubits, any `d`-dimensional mixed
       workspace, arbitrary orthogonal steps, unlimited coset-oracle access, and an arbitrary
       orthogonal observable) satisfy `2^m (E_YES - E_NO)^2 ≤ 16 · 2^k T^2 (2^{2m} d)^2` via a
       telescoping hybrid and Frobenius Cauchy–Schwarz
       (`abqcl_dual_subspace_dqck_T_query_lower_bound`).
-/

import PvPCore.MetaCAPP
import PvPCore.WAYCatalytic
import PvPCore.Syntax
import PvPCore.CatalyticMonogamy
import PvPCore.BaryonicPhysicsBounds
import PvPCore.CubicPhase

namespace PvPCore

/-! ### Part 1: Zero-Clean-Qubit (`s = 0, c = 1`) Clifford+T Coherent `NC^1` Phase Oracle -/

/-- Exact `m × n` matrix over the cyclotomic-dyadic ring `Z[1/sqrt(2), i]`. -/
abbrev CMat (m n : Nat) := Mat m n (ComplexPair DyadicQ)

section ComplexMatrixCommutator

open CommRingOps ComplexPair

variable {R : Type} [CommRingOps R]

/-- Group commutator `[A, B] = A · B · A† · B†` for complex matrices over `ComplexPair R`. -/
def cmatComm {n : Nat} (A B : Mat n n (ComplexPair R)) : Mat n n (ComplexPair R) :=
  matMul (matMul (matMul A B) (cAdjoint A)) (cAdjoint B)

theorem cAdjoint_cAdjoint_cp {m n : Nat} (A : Mat m n (ComplexPair R)) :
    cAdjoint (cAdjoint A) = A :=
  funext (fun i => funext (fun j => conj_conj (A i j)))

theorem cAdjoint_matId_cp (n : Nat) :
    cAdjoint (matId n : Mat n n (ComplexPair R)) = matId n := by
  funext i j
  simp only [cAdjoint, matId]
  by_cases h : j = i
  · subst h
    simp only [↓reduceIte]
    ext <;> simp <;> poly_ring_r
  · have h' : i ≠ j := fun e => h e.symm
    simp only [h, h', ↓reduceIte]
    ext <;> simp <;> poly_ring_r

theorem cAdjoint_matMul_cp {m k n : Nat}
    (A : Mat m k (ComplexPair R)) (B : Mat k n (ComplexPair R)) :
    cAdjoint (matMul A B) = matMul (cAdjoint B) (cAdjoint A) := by
  funext i j
  simp only [cAdjoint, matMul]
  rw [conj_finSum]
  exact finSum_congr (fun l => by rw [conj_mul, mul_comm])

theorem cAdjoint_matScale_cp {m n : Nat} (α : ComplexPair R) (A : Mat m n (ComplexPair R)) :
    cAdjoint (matScale α A) = matScale (conj α) (cAdjoint A) :=
  funext (fun i => funext (fun j => conj_mul α (A j i)))

theorem cAdjoint_matAdd_cp {m n : Nat} (A B : Mat m n (ComplexPair R)) :
    cAdjoint (matAdd A B) = matAdd (cAdjoint A) (cAdjoint B) :=
  funext (fun i => funext (fun j => conj_add (A j i) (B j i)))

theorem isUnitaryMat_mul {n : Nat} {A B : Mat n n (ComplexPair R)}
    (hA : IsUnitaryMat A) (hB : IsUnitaryMat B) : IsUnitaryMat (matMul A B) := by
  refine ⟨?_, ?_⟩
  · rw [cAdjoint_matMul_cp, matMul_assoc, ← matMul_assoc (cAdjoint A) A B,
        hA.1, matMul_id_left, hB.1]
  · rw [cAdjoint_matMul_cp, matMul_assoc, ← matMul_assoc B (cAdjoint B) (cAdjoint A),
        hB.2, matMul_id_left, hA.2]

theorem isUnitaryMat_cAdjoint {n : Nat} {A : Mat n n (ComplexPair R)}
    (hA : IsUnitaryMat A) : IsUnitaryMat (cAdjoint A) := by
  refine ⟨?_, ?_⟩
  · rw [cAdjoint_cAdjoint_cp]; exact hA.2
  · rw [cAdjoint_cAdjoint_cp]; exact hA.1

theorem isUnitaryMat_scale {n : Nat} {α : ComplexPair R} {A : Mat n n (ComplexPair R)}
    (hα : α * conj α = 1) (hA : IsUnitaryMat A) : IsUnitaryMat (matScale α A) := by
  have hα' : conj α * α = 1 := by rw [mul_comm]; exact hα
  refine ⟨?_, ?_⟩
  · rw [cAdjoint_matScale_cp, matMul_scale_left, matMul_scale_right, matScale_mul_bp,
        hα', matScale_one_bp, hA.1]
  · rw [cAdjoint_matScale_cp, matMul_scale_left, matMul_scale_right, matScale_mul_bp,
        hα, matScale_one_bp, hA.2]

theorem isUnitaryMat_cmatComm {n : Nat} {A B : Mat n n (ComplexPair R)}
    (hA : IsUnitaryMat A) (hB : IsUnitaryMat B) : IsUnitaryMat (cmatComm A B) :=
  isUnitaryMat_mul
    (isUnitaryMat_mul (isUnitaryMat_mul hA hB) (isUnitaryMat_cAdjoint hA))
    (isUnitaryMat_cAdjoint hB)

/-- **Scalar-Phase Invariance (`cmatComm_scale_both`)**:
    For any unit scalars `α, β` (`α * conj α = 1`, `β * conj β = 1`), multiplying either or both
    arguments of a complex matrix commutator by global phases leaves `[A, B]` identically unchanged. -/
theorem cmatComm_scale_both {n : Nat} (α β : ComplexPair R) (A B : Mat n n (ComplexPair R))
    (hα : α * conj α = 1) (hβ : β * conj β = 1) :
    cmatComm (matScale α A) (matScale β B) = cmatComm A B := by
  unfold cmatComm
  rw [cAdjoint_matScale_cp, cAdjoint_matScale_cp]
  simp only [matMul_scale_left, matMul_scale_right, matScale_mul_bp]
  have h1 : conj β * (conj α * (β * α)) = 1 := by
    calc conj β * (conj α * (β * α))
        = (α * conj α) * (β * conj β) := by poly_ring_r
      _ = 1 * 1 := by rw [hα, hβ]
      _ = 1 := one_mul 1
  rw [h1, matScale_one_bp]

/-- Norm-squared form of scalar-phase invariance: `normSq α = 1 ∧ normSq β = 1 → [αA, βB] = [A, B]`. -/
theorem cmatComm_scale_both_normSq {n : Nat} (α β : ComplexPair R) (A B : Mat n n (ComplexPair R))
    (hα : normSq α = 1) (hβ : normSq β = 1) :
    cmatComm (matScale α A) (matScale β B) = cmatComm A B :=
  cmatComm_scale_both α β A B
    (by rw [mul_conj, hα, ofReal_one])
    (by rw [mul_conj, hβ, ofReal_one])

end ComplexMatrixCommutator

section CliffordTOracle

open CommRingOps ComplexPair

/-- Imaginary unit `i = ⟨0, 1⟩ ∈ Z[1/sqrt(2), i]`. -/
def imagUnit : ComplexPair DyadicQ := ⟨0, 1⟩

/-- Eighth root of unity `ω = (1 + i) / sqrt(2) ∈ Z[1/sqrt(2), i]`. -/
def phaseT : ComplexPair DyadicQ := ⟨DyadicQ.invSqrt2, DyadicQ.invSqrt2⟩

theorem imagUnit_normSq : normSq imagUnit = 1 := by
  decide

theorem phaseT_normSq : normSq phaseT = 1 := by
  decide

/-- Single-qubit identity `I_2 ∈ U(2, Z[1/sqrt(2), i])`. -/
def cI2 : CMat 2 2 := matId 2

/-- Single-qubit Pauli `X_2 ∈ U(2, Z[1/sqrt(2), i])`. -/
def cX2 : CMat 2 2 := fun i j =>
  if i.val + j.val = 1 then 1 else 0

/-- Single-qubit Pauli `Z_2 ∈ U(2, Z[1/sqrt(2), i])`. -/
def cZ2 : CMat 2 2 := fun i j =>
  match i.val, j.val with
  | 0, 0 => 1
  | 1, 1 => -1
  | _, _ => 0

/-- Single-qubit Hadamard `H_2 = (1/sqrt(2)) [[1, 1], [1, -1]] ∈ U(2, Z[1/sqrt(2), i])`. -/
def cH2 : CMat 2 2 := fun i j =>
  match i.val, j.val with
  | 0, 0 => ofReal DyadicQ.invSqrt2
  | 0, 1 => ofReal DyadicQ.invSqrt2
  | 1, 0 => ofReal DyadicQ.invSqrt2
  | _, _ => ofReal (-DyadicQ.invSqrt2)

/-- Single-qubit `T` gate `T_2 = diag(1, (1 + i)/sqrt(2)) ∈ U(2, Z[1/sqrt(2), i])`. -/
def cT2 : CMat 2 2 := fun i j =>
  match i.val, j.val with
  | 0, 0 => 1
  | 1, 1 => phaseT
  | _, _ => 0

/-- Controlled Pauli `X^b` (`I_2` for `false`, `X_2` for `true`). -/
def cX2Pow (b : Bool) : CMat 2 2 := if b then cX2 else cI2

/-- Phase `i^b` (`1` for `false`, `i` for `true`). -/
def cPhaseI (b : Bool) : ComplexPair DyadicQ := if b then imagUnit else 1

/-- Phase `(-1)^b` (`1` for `false`, `-1` for `true`). -/
def cSignPhase (b : Bool) : ComplexPair DyadicQ := if b then -1 else 1

theorem cPhaseI_normSq (b : Bool) : normSq (cPhaseI b) = 1 := by
  cases b <;> decide

theorem cSignPhase_normSq (b : Bool) : normSq (cSignPhase b) = 1 := by
  cases b <;> decide

theorem cI2_unitary : IsUnitaryMat cI2 := isUnitaryMat_id 2

theorem cX2_unitary : IsUnitaryMat cX2 := by
  constructor <;> (funext i j; revert i j; decide)

theorem cZ2_unitary : IsUnitaryMat cZ2 := by
  constructor <;> (funext i j; revert i j; decide)

theorem cH2_unitary : IsUnitaryMat cH2 := by
  constructor <;> (funext i j; revert i j; decide)

theorem cT2_unitary : IsUnitaryMat cT2 := by
  constructor <;> (funext i j; revert i j; decide)

theorem cX2Pow_unitary (b : Bool) : IsUnitaryMat (cX2Pow b) := by
  cases b
  · exact cI2_unitary
  · exact cX2_unitary

theorem cX2_mul_cX2Pow (b : Bool) : matMul cX2 (cX2Pow b) = cX2Pow (!b) := by
  cases b <;> (funext i j; revert i j; decide)

/-- **1-Qubit Clifford+T `AND` Commutator (`cliffordT_1qubit_and_commutator`)**:
    For all `x1, x2 : Bool`,
    `H_2 [X_2^{x1}, T_2 X_2^{x2} T_2†] H_2 = i^{x1 && x2} • X_2^{x1 && x2}`. -/
theorem cliffordT_1qubit_and_commutator (x1 x2 : Bool) :
    matMul (matMul cH2 (cmatComm (cX2Pow x1) (matMul (matMul cT2 (cX2Pow x2)) (cAdjoint cT2)))) cH2 =
      matScale (cPhaseI (x1 && x2)) (cX2Pow (x1 && x2)) := by
  cases x1 <;> cases x2 <;> (funext i j; revert i j; decide)

/-- Root phase-kickback commutator: `[X_2^b, Z_2] = (-1)^b • I_2`. -/
theorem cmatComm_cX2Pow_cZ2 (b : Bool) :
    cmatComm (cX2Pow b) cZ2 = matScale (cSignPhase b) cI2 := by
  cases b <;> (funext i j; revert i j; decide)

/-- Arbitrary-depth De Morgan Boolean formula over `n` input variables (capturing `NC^1`). -/
inductive DeMorganFormula (n : Nat) where
  | const (b : Bool)
  | var (idx : Fin n)
  | not (F : DeMorganFormula n)
  | and (F1 F2 : DeMorganFormula n)
  | or (F1 F2 : DeMorganFormula n)

/-- Boolean evaluation semantics of a De Morgan formula. -/
def DeMorganFormula.eval {n : Nat} (x : Fin n → Bool) : DeMorganFormula n → Bool
  | .const b => b
  | .var i => x i
  | .not F => !(F.eval x)
  | .and F1 F2 => F1.eval x && F2.eval x
  | .or F1 F2 => F1.eval x || F2.eval x

/-- Formula depth (nesting of binary gates `and`/`or`). -/
def DeMorganFormula.depth {n : Nat} : DeMorganFormula n → Nat
  | .const _ => 0
  | .var _ => 0
  | .not F => F.depth
  | .and F1 F2 => max F1.depth F2.depth + 1
  | .or F1 F2 => max F1.depth F2.depth + 1

/-- Number of input-query calls `X^{x_i}` executed by `evalCliffordTTree`. -/
def DeMorganFormula.queryCount {n : Nat} : DeMorganFormula n → Nat
  | .const _ => 0
  | .var _ => 1
  | .not F => F.queryCount
  | .and F1 F2 => 2 * F1.queryCount + 2 * F2.queryCount
  | .or F1 F2 => 2 * F1.queryCount + 2 * F2.queryCount

theorem DeMorganFormula.queryCount_le_four_pow_depth {n : Nat} (F : DeMorganFormula n) :
    F.queryCount ≤ 4 ^ F.depth := by
  induction F with
  | const _ => simp [queryCount, depth]
  | var _ => simp [queryCount, depth]
  | not _ ih => simpa [queryCount, depth] using ih
  | and F1 F2 ih1 ih2 =>
      simp only [queryCount, depth]
      have h1 : 4 ^ F1.depth ≤ 4 ^ max F1.depth F2.depth :=
        Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _)
      have h2 : 4 ^ F2.depth ≤ 4 ^ max F1.depth F2.depth :=
        Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _)
      rw [Nat.pow_succ]
      omega
  | or F1 F2 ih1 ih2 =>
      simp only [queryCount, depth]
      have h1 : 4 ^ F1.depth ≤ 4 ^ max F1.depth F2.depth :=
        Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _)
      have h2 : 4 ^ F2.depth ≤ 4 ^ max F1.depth F2.depth :=
        Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _)
      rw [Nat.pow_succ]
      omega

/-- Exact 1-qubit (`s = 0, c = 1`) Clifford+T recursive compiler for any De Morgan formula `F`. -/
def evalCliffordTTree {n : Nat} : DeMorganFormula n → (Fin n → Bool) → CMat 2 2
  | .const b, _ => cX2Pow b
  | .var i, x => cX2Pow (x i)
  | .not F, x => matMul cX2 (evalCliffordTTree F x)
  | .and F1 F2, x =>
      let A := evalCliffordTTree F1 x
      let B := matMul (matMul cT2 (evalCliffordTTree F2 x)) (cAdjoint cT2)
      matMul (matMul cH2 (cmatComm A B)) cH2
  | .or F1 F2, x =>
      let A := matMul cX2 (evalCliffordTTree F1 x)
      let B := matMul (matMul cT2 (matMul cX2 (evalCliffordTTree F2 x))) (cAdjoint cT2)
      matMul cX2 (matMul (matMul cH2 (cmatComm A B)) cH2)

/-- Exact computable global scalar phase `γ(F, x) ∈ {1, i}` produced by `evalCliffordTTree F x`. -/
def evalCliffordTPhase {n : Nat} : DeMorganFormula n → (Fin n → Bool) → ComplexPair DyadicQ
  | .const _, _ => 1
  | .var _, _ => 1
  | .not F, x => evalCliffordTPhase F x
  | .and F1 F2, x => cPhaseI (F1.eval x && F2.eval x)
  | .or F1 F2, x => cPhaseI ((!(F1.eval x)) && (!(F2.eval x)))

theorem evalCliffordTPhase_unit {n : Nat} (F : DeMorganFormula n) (x : Fin n → Bool) :
    normSq (evalCliffordTPhase F x) = 1 := by
  induction F with
  | const _ => simp only [evalCliffordTPhase]; decide
  | var _ => simp only [evalCliffordTPhase]; decide
  | not _ ih => exact ih
  | and F1 F2 _ _ => exact cPhaseI_normSq _
  | or F1 F2 _ _ => exact cPhaseI_normSq _

/-- **Recursive Clifford+T Tree Evaluation (`evalCliffordTTree_correct`)**:
    For every arbitrary-depth De Morgan formula `F` and input `x : Fin n → Bool`,
    `evalCliffordTTree F x = γ(F, x) • X_2^{F.eval x}` with `|γ(F, x)|^2 = 1`. -/
theorem evalCliffordTTree_correct {n : Nat} (F : DeMorganFormula n) (x : Fin n → Bool) :
    evalCliffordTTree F x = matScale (evalCliffordTPhase F x) (cX2Pow (F.eval x)) := by
  induction F with
  | const b =>
      simp only [evalCliffordTTree, evalCliffordTPhase, DeMorganFormula.eval]
      exact (matScale_one_bp (cX2Pow b)).symm
  | var i =>
      simp only [evalCliffordTTree, evalCliffordTPhase, DeMorganFormula.eval]
      exact (matScale_one_bp (cX2Pow (x i))).symm
  | not F ih =>
      simp only [evalCliffordTTree, evalCliffordTPhase, DeMorganFormula.eval]
      rw [ih, matMul_scale_right, cX2_mul_cX2Pow]
  | and F1 F2 ih1 ih2 =>
      simp only [evalCliffordTTree, evalCliffordTPhase, DeMorganFormula.eval]
      rw [ih1, ih2, matMul_scale_right, matMul_scale_left,
          cmatComm_scale_both_normSq _ _ _ _
            (evalCliffordTPhase_unit F1 x) (evalCliffordTPhase_unit F2 x),
          cliffordT_1qubit_and_commutator]
  | or F1 F2 ih1 ih2 =>
      simp only [evalCliffordTTree, evalCliffordTPhase, DeMorganFormula.eval]
      rw [ih1, ih2, matMul_scale_right, matMul_scale_right,
          cX2_mul_cX2Pow, cX2_mul_cX2Pow,
          matMul_scale_right, matMul_scale_left,
          cmatComm_scale_both_normSq _ _ _ _
            (evalCliffordTPhase_unit F1 x) (evalCliffordTPhase_unit F2 x),
          cliffordT_1qubit_and_commutator, matMul_scale_right, cX2_mul_cX2Pow]
      cases F1.eval x <;> cases F2.eval x <;> rfl

theorem evalCliffordTTree_unitary {n : Nat} (F : DeMorganFormula n) (x : Fin n → Bool) :
    IsUnitaryMat (evalCliffordTTree F x) := by
  rw [evalCliffordTTree_correct]
  exact isUnitaryMat_scale
    (by rw [mul_conj, evalCliffordTPhase_unit F x, ofReal_one])
    (cX2Pow_unitary (F.eval x))

/-- **Zero-Clean-Qubit (`s = 0, c = 1`) Coherent `NC^1` Phase Oracle (`zero_clean_qubit_nc1_phase_oracle`)**:
    For every arbitrary-depth De Morgan formula `F` and input `x`, the single-qubit Clifford+T
    commutator `[evalCliffordTTree F x, Z_2]` equals `(-1)^{F.eval x} • I_2`, acting identically
    as the coherent phase flip `|ψ⟩ ↦ (-1)^{F(x)} |ψ⟩` on every unknown 1-qubit catalyst state
    using `s = 0` clean qubits and `c = 1` catalytic qubit (in `≤ 2 · 4^{depth F}` queries). -/
theorem zero_clean_qubit_nc1_phase_oracle {n : Nat} (F : DeMorganFormula n) (x : Fin n → Bool) :
    cmatComm (evalCliffordTTree F x) cZ2 = matScale (cSignPhase (F.eval x)) cI2 := by
  rw [evalCliffordTTree_correct]
  have h1 : normSq (1 : ComplexPair DyadicQ) = 1 := by decide
  rw [show cZ2 = matScale (1 : ComplexPair DyadicQ) cZ2 from (matScale_one_bp cZ2).symm]
  rw [cmatComm_scale_both_normSq _ _ _ _ (evalCliffordTPhase_unit F x) h1, cmatComm_cX2Pow_cZ2]

theorem zero_clean_qubit_nc1_phase_oracle_unitary {n : Nat}
    (F : DeMorganFormula n) (x : Fin n → Bool) :
    IsUnitaryMat (cmatComm (evalCliffordTTree F x) cZ2) :=
  isUnitaryMat_cmatComm (evalCliffordTTree_unitary F x) cZ2_unitary

end CliffordTOracle

/-! ### Part 2: Exact 2-Register Quantum Catalytic Ben-Or–Cleve over `F_4` -/

/-! #### Finite Field `F_4 ≅ F_2[t] / (t^2 + t + 1)` -/

/-- Addition in `F_4` (bitwise XOR on `Fin 4`, characteristic `2`). -/
def f4Add (a b : Fin 4) : Fin 4 := a ^^^ b

/-- Multiplication in `F_4 ≅ F_2[t] / (t^2 + t + 1)` with `0 ↦ 0, 1 ↦ 1, 2 ↦ t, 3 ↦ t + 1`. -/
def f4Mul (a b : Fin 4) : Fin 4 :=
  match a.val, b.val with
  | 0, _ => 0
  | _, 0 => 0
  | 1, _ => b
  | _, 1 => a
  | 2, 2 => 3
  | 2, 3 => 1
  | 3, 2 => 1
  | _, _ => 2

/-- Multiplicative inverse in `F_4` (`0 ↦ 0, 1 ↦ 1, 2 ↦ 3, 3 ↦ 2`). -/
def f4Inv (a : Fin 4) : Fin 4 :=
  match a.val with
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | _ => 2

/-- Field trace `Tr_{F_4/F_2}(z) = z + z^2 ∈ F_2` (`false` on `{0, 1}`, `true` on `{t, t + 1}`). -/
def f4Trace (z : Fin 4) : Bool := decide (2 ≤ z.val)

theorem f4Add_comm (a b : Fin 4) : f4Add a b = f4Add b a := by revert a b; decide
theorem f4Add_assoc (a b c : Fin 4) : f4Add (f4Add a b) c = f4Add a (f4Add b c) := by
  revert a b c; decide
theorem f4Add_zero (a : Fin 4) : f4Add a 0 = a := by revert a; decide
theorem f4Zero_add (a : Fin 4) : f4Add 0 a = a := by revert a; decide
theorem f4Add_self (a : Fin 4) : f4Add a a = 0 := by revert a; decide
theorem f4Mul_comm (a b : Fin 4) : f4Mul a b = f4Mul b a := by revert a b; decide
theorem f4Mul_assoc (a b c : Fin 4) : f4Mul (f4Mul a b) c = f4Mul a (f4Mul b c) := by
  revert a b c; decide
theorem f4Mul_one (a : Fin 4) : f4Mul a 1 = a := by revert a; decide
theorem f4One_mul (a : Fin 4) : f4Mul 1 a = a := by revert a; decide
theorem f4Mul_zero (a : Fin 4) : f4Mul a 0 = 0 := by revert a; decide
theorem f4Zero_mul (a : Fin 4) : f4Mul 0 a = 0 := by revert a; decide
theorem f4Mul_left_distrib (a b c : Fin 4) :
    f4Mul a (f4Add b c) = f4Add (f4Mul a b) (f4Mul a c) := by revert a b c; decide
theorem f4Mul_right_distrib (a b c : Fin 4) :
    f4Mul (f4Add a b) c = f4Add (f4Mul a c) (f4Mul b c) := by revert a b c; decide
theorem f4Mul_inv (a : Fin 4) (ha : a ≠ 0) : f4Mul a (f4Inv a) = 1 := by
  revert a ha; decide
theorem f4Trace_add (a b : Fin 4) : f4Trace (f4Add a b) = xor (f4Trace a) (f4Trace b) := by
  revert a b; decide

/-! #### General Block-Diagonal, Controlled-Conjugation Commutator, & Qudit SWAP Algebra -/

section ControlledCommutatorAlgebra

open CommRingOps

variable {R : Type} [CommRingOps R]

/-- Diagonal `n × n` matrix with diagonal entries `d : Fin n → R`. -/
def matDiag {n : Nat} (d : Fin n → R) : Mat n n R :=
  fun i j => if i = j then d i else 0

/-- Block-diagonal bipartite operator `∑_{u : Fin dS} |u⟩⟨u| ⊗ V u`. -/
def blockDiagKron {dS dC : Nat} (V : Fin dS → Mat dC dC R) : Mat (dS * dC) (dS * dC) R :=
  fun r c =>
    if (splitIdx r).1 = (splitIdx c).1 then V (splitIdx r).1 (splitIdx r).2 (splitIdx c).2 else 0

/-- Real/orthogonal matrix commutator `[A, B] = A · B · A^T · B^T`. -/
def matCommR {n : Nat} (A B : Mat n n R) : Mat n n R :=
  matMul (matMul (matMul A B) (transpose A)) (transpose B)

/-- General two-qudit SWAP gate `|i, j⟩ ↦ |j, i⟩` on `d × d` states. -/
def swapKron (d : Nat) : Mat (d * d) (d * d) R :=
  fun r c => if (splitIdx r).1 = (splitIdx c).2 ∧ (splitIdx r).2 = (splitIdx c).1 then 1 else 0

@[simp] theorem blockDiagKron_encodePair {dS dC : Nat} (V : Fin dS → Mat dC dC R)
    (u1 u2 : Fin dS) (y1 y2 : Fin dC) :
    blockDiagKron V (encodePair (u1, y1)) (encodePair (u2, y2)) =
      if u1 = u2 then V u1 y1 y2 else 0 := by
  simp [blockDiagKron]

theorem blockDiagKron_mul {dS dC : Nat} (U V : Fin dS → Mat dC dC R) :
    matMul (blockDiagKron U) (blockDiagKron V) = blockDiagKron (fun u => matMul (U u) (V u)) := by
  apply mat_prod_ext
  intro u1 y1 u2 y2
  simp only [matMul, blockDiagKron_encodePair]
  rw [finSum_prod_encodePair]
  simp only [blockDiagKron_encodePair]
  rw [finSum_eq_single u1 (fun u hne => finSum_eq_zero (fun y => by simp [Ne.symm hne, zero_mul]))]
  simp only [↓reduceIte]
  by_cases hu : u1 = u2
  · subst hu; simp
  · simp only [hu, ↓reduceIte, mul_zero]; exact finSum_zero

theorem transpose_blockDiagKron {dS dC : Nat} (V : Fin dS → Mat dC dC R) :
    transpose (blockDiagKron V) = blockDiagKron (fun u => transpose (V u)) := by
  apply mat_prod_ext
  intro u1 y1 u2 y2
  simp only [transpose, blockDiagKron_encodePair]
  by_cases hu : u1 = u2
  · subst hu; simp
  · have hu' : u2 ≠ u1 := Ne.symm hu
    simp [hu, hu']

theorem blockDiagKron_const {dS dC : Nat} (A : Mat dC dC R) :
    blockDiagKron (fun _ : Fin dS => A) = matKron (matId dS) A := by
  apply mat_prod_ext
  intro u1 y1 u2 y2
  simp only [blockDiagKron_encodePair, matKron_encodePair, matId]
  by_cases hu : u1 = u2 <;> simp [hu, one_mul, zero_mul]

theorem blockDiagKron_id (dS dC : Nat) :
    blockDiagKron (fun _ : Fin dS => (matId dC : Mat dC dC R)) = matId (dS * dC) := by
  rw [blockDiagKron_const, matKron_id]

theorem blockDiagKron_scalar_id {dS dC : Nat} (c : Fin dS → R) :
    blockDiagKron (fun u => matScale (c u) (matId dC)) = matKron (matDiag c) (matId dC) := by
  apply mat_prod_ext
  intro u1 y1 u2 y2
  simp only [blockDiagKron_encodePair, matKron_encodePair, matScale, matDiag]
  by_cases hu : u1 = u2 <;> simp [hu, zero_mul]

theorem blockDiagKron_orthogonal {dS dC : Nat} {V : Fin dS → Mat dC dC R}
    (hV : ∀ u : Fin dS, IsOrthogonalMat (V u)) :
    IsOrthogonalMat (blockDiagKron V) := by
  refine ⟨?_, ?_⟩
  · rw [transpose_blockDiagKron, blockDiagKron_mul]
    rw [show (fun u => matMul (transpose (V u)) (V u)) = (fun _ => matId dC) from
      funext (fun u => (hV u).1)]
    exact blockDiagKron_id dS dC
  · rw [transpose_blockDiagKron, blockDiagKron_mul]
    rw [show (fun u => matMul (V u) (transpose (V u))) = (fun _ => matId dC) from
      funext (fun u => (hV u).2)]
    exact blockDiagKron_id dS dC

theorem matKron_orthogonal {dS dC : Nat} {A : Mat dS dS R} {B : Mat dC dC R}
    (hA : IsOrthogonalMat A) (hB : IsOrthogonalMat B) :
    IsOrthogonalMat (matKron A B) := by
  refine ⟨?_, ?_⟩
  · rw [transpose_matKron, matKron_mul, hA.1, hB.1, matKron_id]
  · rw [transpose_matKron, matKron_mul, hA.2, hB.2, matKron_id]

theorem isOrthogonalMat_id (n : Nat) : IsOrthogonalMat (matId n : Mat n n R) := by
  rw [IsOrthogonalMat, transpose_matId, matMul_id_left]; exact ⟨rfl, rfl⟩

theorem isOrthogonalMat_mul {n : Nat} {A B : Mat n n R}
    (hA : IsOrthogonalMat A) (hB : IsOrthogonalMat B) : IsOrthogonalMat (matMul A B) := by
  refine ⟨?_, ?_⟩
  · rw [transpose_matMul, matMul_assoc, ← matMul_assoc (transpose A) A B, hA.1, matMul_id_left, hB.1]
  · rw [transpose_matMul, matMul_assoc, ← matMul_assoc B (transpose B) (transpose A),
        hB.2, matMul_id_left, hA.2]

theorem isOrthogonalMat_transpose {n : Nat} {A : Mat n n R}
    (hA : IsOrthogonalMat A) : IsOrthogonalMat (transpose A) :=
  ⟨by rw [transpose_transpose]; exact hA.2, by rw [transpose_transpose]; exact hA.1⟩

theorem isOrthogonalMat_commR {n : Nat} {A B : Mat n n R}
    (hA : IsOrthogonalMat A) (hB : IsOrthogonalMat B) : IsOrthogonalMat (matCommR A B) :=
  isOrthogonalMat_mul
    (isOrthogonalMat_mul (isOrthogonalMat_mul hA hB) (isOrthogonalMat_transpose hA))
    (isOrthogonalMat_transpose hB)

/-- **Controlled-Conjugation Catalytic Commutator Block Decomposition**:
    For any orthogonal basis change `F` on `H_s` and controlled family `V : Fin dS → Mat dC dC R`,
    letting `W = (F ⊗ I) (∑_u |u⟩⟨u| ⊗ V_u) (F^T ⊗ I)`, the bipartite commutator
    `[I ⊗ A, W (I ⊗ B) W^T]` factors identically in the `F`-basis as
    `(F ⊗ I) (∑_u |u⟩⟨u| ⊗ [A, V_u B V_u^T]) (F^T ⊗ I)`. -/
theorem controlled_conj_commutator_block_decomp {dS dC : Nat}
    (F : Mat dS dS R) (hF : IsOrthogonalMat F)
    (V : Fin dS → Mat dC dC R) (A B : Mat dC dC R) :
    let P := matKron F (matId dC)
    let Pt := matKron (transpose F) (matId dC)
    let W := matMul (matMul P (blockDiagKron V)) Pt
    matCommR (matKron (matId dS) A) (matMul (matMul W (matKron (matId dS) B)) (transpose W)) =
      matMul (matMul P
        (blockDiagKron (fun u => matCommR A (matMul (matMul (V u) B) (transpose (V u)))))) Pt := by
  intro P Pt W
  have hPtP : matMul Pt P = matId (dS * dC) := by
    dsimp only [P, Pt]; rw [matKron_mul, hF.1, matMul_id_left, matKron_id]
  have hPPt : matMul P Pt = matId (dS * dC) := by
    dsimp only [P, Pt]; rw [matKron_mul, hF.2, matMul_id_left, matKron_id]
  have hP_tr : transpose P = Pt := by
    dsimp only [P, Pt]; rw [transpose_matKron, transpose_matId]
  have hPt_tr : transpose Pt = P := by
    dsimp only [P, Pt]; rw [transpose_matKron, transpose_transpose, transpose_matId]
  have hW_tr : transpose W = matMul (matMul P (transpose (blockDiagKron V))) Pt := by
    dsimp only [W]
    rw [transpose_matMul, transpose_matMul, hPt_tr, hP_tr, matMul_assoc]
  have hCommP : ∀ X : Mat dC dC R,
      matMul (matKron (matId dS) X) P = matMul P (matKron (matId dS) X) := by
    intro X; dsimp only [P]
    rw [matKron_mul, matKron_mul, matMul_id_left, matMul_id_right, matMul_id_left, matMul_id_right]
  have hCommPt : ∀ X : Mat dC dC R,
      matMul Pt (matKron (matId dS) X) = matMul (matKron (matId dS) X) Pt := by
    intro X; dsimp only [Pt]
    rw [matKron_mul, matKron_mul, matMul_id_left, matMul_id_right, matMul_id_left, matMul_id_right]
  let M : Mat (dS * dC) (dS * dC) R :=
    blockDiagKron (fun u => matMul (matMul (V u) B) (transpose (V u)))
  have hWBW : matMul (matMul W (matKron (matId dS) B)) (transpose W) =
      matMul (matMul P M) Pt := by
    have hMid : matMul (matMul (blockDiagKron V) (matKron (matId dS) B))
        (transpose (blockDiagKron V)) = M := by
      rw [← blockDiagKron_const B, transpose_blockDiagKron, blockDiagKron_mul, blockDiagKron_mul]
    calc matMul (matMul W (matKron (matId dS) B)) (transpose W)
        = matMul (matMul (matMul P (blockDiagKron V)) (matMul Pt (matKron (matId dS) B)))
            (matMul (matMul P (transpose (blockDiagKron V))) Pt) := by
          dsimp only [W]; rw [hW_tr]; simp only [matMul_assoc]
      _ = matMul (matMul P (blockDiagKron V))
            (matMul (matMul (matKron (matId dS) B) (matMul Pt P))
              (matMul (transpose (blockDiagKron V)) Pt)) := by
          rw [hCommPt B]; simp only [matMul_assoc]
      _ = matMul (matMul P (matMul (matMul (blockDiagKron V) (matKron (matId dS) B))
            (transpose (blockDiagKron V)))) Pt := by
          rw [hPtP, matMul_id_right]; simp only [matMul_assoc]
      _ = matMul (matMul P M) Pt := by rw [hMid]
  have hPMPt_tr : transpose (matMul (matMul P M) Pt) =
      matMul (matMul P (transpose M)) Pt := by
    rw [transpose_matMul, transpose_matMul, hPt_tr, hP_tr, matMul_assoc]
  have hIA_tr : transpose (matKron (matId dS) A) = matKron (matId dS) (transpose A) := by
    rw [transpose_matKron, transpose_matId]
  have hCommM : matCommR (matKron (matId dS) A) M =
      blockDiagKron (fun u => matCommR A (matMul (matMul (V u) B) (transpose (V u)))) := by
    unfold matCommR
    rw [hIA_tr, ← blockDiagKron_const A, ← blockDiagKron_const (transpose A)]
    dsimp only [M]
    rw [transpose_blockDiagKron, blockDiagKron_mul, blockDiagKron_mul, blockDiagKron_mul]
  unfold matCommR
  rw [hWBW, hPMPt_tr, hIA_tr]
  calc matMul (matMul (matMul (matKron (matId dS) A) (matMul (matMul P M) Pt))
          (matKron (matId dS) (transpose A))) (matMul (matMul P (transpose M)) Pt)
      = matMul (matMul P (matKron (matId dS) A))
          (matMul M (matMul (matMul Pt (matKron (matId dS) (transpose A)))
            (matMul P (matMul (transpose M) Pt)))) := by
        simp only [← matMul_assoc, hCommP A]
    _ = matMul (matMul P (matKron (matId dS) A))
          (matMul M (matMul (matKron (matId dS) (transpose A))
            (matMul (matMul Pt P) (matMul (transpose M) Pt)))) := by
        rw [hCommPt (transpose A)]; simp only [matMul_assoc]
    _ = matMul (matMul P (matCommR (matKron (matId dS) A) M)) Pt := by
        rw [hPtP, matMul_id_left]; unfold matCommR; rw [hIA_tr]; simp only [matMul_assoc]
    _ = matMul (matMul P
          (blockDiagKron (fun u => matCommR A (matMul (matMul (V u) B) (transpose (V u)))))) Pt := by
        rw [hCommM]

theorem swapKron_symm (d : Nat) : transpose (swapKron d (R := R)) = swapKron d := by
  apply mat_prod_ext
  intro i1 j1 i2 j2
  simp only [transpose, swapKron, splitIdx_encodePair]
  by_cases h : i2 = j1 ∧ j2 = i1
  · rcases h with ⟨rfl, rfl⟩; simp
  · have h' : ¬ (i1 = j2 ∧ j1 = i2) := fun ⟨h1, h2⟩ => h ⟨h2.symm, h1.symm⟩
    simp [h, h']

theorem swapKron_mul_self (d : Nat) :
    matMul (swapKron d (R := R)) (swapKron d) = matId (d * d) := by
  apply mat_prod_ext
  intro i1 j1 i2 j2
  simp only [matMul, matId]
  rw [finSum_prod_encodePair]
  rw [finSum_eq_single j1 (fun a ha => finSum_eq_zero (fun b => by
    simp only [swapKron, splitIdx_encodePair]
    have hne : ¬ (i1 = b ∧ j1 = a) := fun ⟨_, h2⟩ => ha h2.symm
    simp [hne, zero_mul]))]
  rw [finSum_eq_single i1 (fun b hb => by
    simp only [swapKron, splitIdx_encodePair, Ne.symm hb, false_and, ↓reduceIte, zero_mul])]
  simp only [swapKron, splitIdx_encodePair, and_self, ↓reduceIte, one_mul]
  by_cases h : i1 = i2 ∧ j1 = j2
  · rcases h with ⟨rfl, rfl⟩; simp
  · have hne : encodePair (i1, j1) ≠ encodePair (i2, j2) := fun e => by
      have hp := encodePair_inj e
      exact h ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩
    have h' : ¬ (j1 = j2 ∧ i1 = i2) := fun ⟨h1, h2⟩ => h ⟨h2, h1⟩
    simp [h', hne]

theorem swapKron_orthogonal (d : Nat) : IsOrthogonalMat (swapKron d (R := R)) := by
  refine ⟨?_, ?_⟩
  · rw [swapKron_symm]; exact swapKron_mul_self d
  · rw [swapKron_symm]; exact swapKron_mul_self d

/-- Exact two-qudit SWAP conjugation: `SWAP · (A ⊗ B) · SWAP = B ⊗ A` for any `d × d` matrices. -/
theorem swapKron_conj_kron {d : Nat} (A B : Mat d d R) :
    matMul (matMul (swapKron d) (matKron A B)) (swapKron d) = matKron B A := by
  apply mat_prod_ext
  intro i1 j1 i2 j2
  simp only [matMul, matKron_encodePair]
  rw [finSum_prod_encodePair]
  rw [finSum_eq_single j2 (fun a ha => finSum_eq_zero (fun b => by
    simp only [swapKron, splitIdx_encodePair]
    have hne : ¬ (a = j2 ∧ b = i2) := fun ⟨h1, _⟩ => ha h1
    simp [hne, mul_zero]))]
  rw [finSum_eq_single i2 (fun b hb => by
    simp only [swapKron, splitIdx_encodePair, hb, and_false, ↓reduceIte, mul_zero])]
  simp only [swapKron, splitIdx_encodePair, and_self, ↓reduceIte, mul_one]
  rw [finSum_prod_encodePair]
  rw [finSum_eq_single j1 (fun a ha => finSum_eq_zero (fun b => by
    simp only [splitIdx_encodePair]
    have hne : ¬ (i1 = b ∧ j1 = a) := fun ⟨_, h2⟩ => ha h2.symm
    simp [hne, zero_mul]))]
  rw [finSum_eq_single i1 (fun b hb => by
    simp only [splitIdx_encodePair, Ne.symm hb, false_and, ↓reduceIte, zero_mul])]
  simp only [splitIdx_encodePair, matKron_encodePair, and_self, ↓reduceIte, one_mul]
  exact mul_comm (A j1 j2) (B i1 i2)

end ControlledCommutatorAlgebra

/-! #### Exact 2-Qudit `F_4` Heisenberg–Weyl Operators & Quantum Catalytic Ben-Or–Cleve -/

section QuantumBenOrCleveF4

open CommRingOps

/-- Exact rational dyadic `1/2 ∈ Z[1/2] ⊂ DyadicQ` (`q^{-1/2} = 1/2` for `F_4`). -/
def f4Half : DyadicQ := DyadicQ.mk Dyadic.half

/-- Additive character `χ(z) = (-1)^{Tr_{F_4/F_2}(z)} ∈ {±1} ⊂ DyadicQ`. -/
def f4Chi (z : Fin 4) : DyadicQ := if f4Trace z then -1 else 1

/-- Exact rational-dyadic `4 × 4` Fourier transform `(DFT_4)_{u, y} = (1/2) χ(u · y)` over `F_4`. -/
def dft4 : Mat 4 4 DyadicQ := fun u y =>
  if f4Trace (f4Mul u y) then -f4Half else f4Half

/-- Additive shift `X_4^a |y⟩ = |y + a⟩` over `F_4`. -/
def shiftF4 (a : Fin 4) : Mat 4 4 DyadicQ := fun y' y =>
  if y' = f4Add y a then 1 else 0

/-- Diagonal phase `Z_4^b |y⟩ = χ(b · y) |y⟩` over `F_4`. -/
def phaseF4 (b : Fin 4) : Mat 4 4 DyadicQ :=
  matDiag (fun y => f4Chi (f4Mul b y))

/-- Multiplicative scaling `M_u |y⟩ = |u · y⟩` over `F_4` (orthogonal permutation for `u ≠ 0`). -/
def scaleF4 (u : Fin 4) : Mat 4 4 DyadicQ := fun y' y =>
  if y' = f4Mul u y then 1 else 0

/-- Controlled catalytic block family `V_0 = I_4`, `V_u = M_u^T · DFT_4` for `u ∈ F_4*`. -/
def vF4 (u : Fin 4) : Mat 4 4 DyadicQ :=
  if u = 0 then matId 4 else matMul (transpose (scaleF4 u)) dft4

/-- Exact `16 × 16` orthogonal 2-qudit gate
    `W_4 = (DFT_4 ⊗ I_4) · (|0⟩⟨0| ⊗ I_4 + ∑_{u ≠ 0} |u⟩⟨u| ⊗ M_u^T DFT_4) · (DFT_4 ⊗ I_4)`. -/
def wGateF4 : Mat (4 * 4) (4 * 4) DyadicQ :=
  matMul (matMul (matKron dft4 (matId 4)) (blockDiagKron vF4)) (matKron dft4 (matId 4))

/-- Exact `16 × 16` 2-qudit SWAP gate over `DyadicQ`. -/
def swap16 : Mat (4 * 4) (4 * 4) DyadicQ := swapKron 4

theorem dft4_symm : transpose dft4 = dft4 := by
  funext i j; revert i j; decide

theorem dft4_sq : matMul dft4 dft4 = matId 4 := by
  funext i j; revert i j; decide

theorem dft4_orthogonal : IsOrthogonalMat dft4 := by
  rw [IsOrthogonalMat, dft4_symm]; exact ⟨dft4_sq, dft4_sq⟩

theorem shiftF4_zero : shiftF4 0 = matId 4 := by
  funext i j; revert i j; decide

theorem shiftF4_symm (a : Fin 4) : transpose (shiftF4 a) = shiftF4 a := by
  funext i j; revert a i j; decide

theorem shiftF4_mul (a b : Fin 4) : matMul (shiftF4 a) (shiftF4 b) = shiftF4 (f4Add a b) := by
  funext i j; revert a b i j; decide

theorem shiftF4_orthogonal (a : Fin 4) : IsOrthogonalMat (shiftF4 a) := by
  rw [IsOrthogonalMat, shiftF4_symm, shiftF4_mul, f4Add_self, shiftF4_zero]; exact ⟨rfl, rfl⟩

theorem scaleF4_orthogonal (u : Fin 4) (hu : u ≠ 0) : IsOrthogonalMat (scaleF4 u) := by
  constructor <;> (funext i j; revert u hu i j; decide)

theorem scaleF4_conj_shiftF4 (u a : Fin 4) (hu : u ≠ 0) :
    matMul (matMul (scaleF4 u) (shiftF4 a)) (transpose (scaleF4 u)) = shiftF4 (f4Mul u a) := by
  funext i j; revert u hu a i j; decide

theorem dft4_conj_shiftF4 (b : Fin 4) :
    matMul (matMul dft4 (shiftF4 b)) dft4 = phaseF4 b := by
  funext i j; revert b i j; decide

theorem dft4_conj_phaseF4 (b : Fin 4) :
    matMul (matMul dft4 (phaseF4 b)) dft4 = shiftF4 b := by
  funext i j; revert b i j; decide

theorem scaleF4_conj_phaseF4 (u b : Fin 4) (hu : u ≠ 0) :
    matMul (matMul (transpose (scaleF4 u)) (phaseF4 b)) (scaleF4 u) = phaseF4 (f4Mul u b) := by
  funext i j; revert u hu b i j; decide

theorem heisenberg_weyl_f4_comm (a c : Fin 4) :
    matCommR (shiftF4 a) (phaseF4 c) = matScale (f4Chi (f4Mul a c)) (matId 4) := by
  funext i j; revert a c i j; decide

theorem vF4_orthogonal (u : Fin 4) : IsOrthogonalMat (vF4 u) := by
  unfold vF4
  by_cases hu : u = 0
  · simp only [hu, ↓reduceIte]; exact isOrthogonalMat_id 4
  · simp only [hu, ↓reduceIte]
    exact isOrthogonalMat_mul (isOrthogonalMat_transpose (scaleF4_orthogonal u hu)) dft4_orthogonal

/-- `W_4` is an exact `16 × 16` orthogonal matrix in `O(16, DyadicQ)`. -/
theorem wGateF4_orthogonal : IsOrthogonalMat wGateF4 :=
  isOrthogonalMat_mul
    (isOrthogonalMat_mul
      (matKron_orthogonal dft4_orthogonal (isOrthogonalMat_id 4))
      (blockDiagKron_orthogonal vF4_orthogonal))
    (matKron_orthogonal dft4_orthogonal (isOrthogonalMat_id 4))

/-- **Exact 2-Register Quantum Catalytic Ben-Or–Cleve Multiplication over `F_4` (`quantum_ben_or_cleve_f4_mul`)**:
    For all `a, b ∈ F_4`,
    `[I_4 ⊗ X_4^a, W_4 (I_4 ⊗ X_4^b) W_4^T] = X_4^{f4Mul a b} ⊗ I_4`
    with exact `+1` global phase and exact restoration of the catalytic `F_4`-qudit. -/
theorem quantum_ben_or_cleve_f4_mul (a b : Fin 4) :
    matCommR (matKron (matId 4) (shiftF4 a))
      (matMul (matMul wGateF4 (matKron (matId 4) (shiftF4 b))) (transpose wGateF4)) =
      matKron (shiftF4 (f4Mul a b)) (matId 4) := by
  have hW_eq : wGateF4 =
      matMul (matMul (matKron dft4 (matId 4)) (blockDiagKron vF4))
        (matKron (transpose dft4) (matId 4)) := by
    unfold wGateF4; rw [dft4_symm]
  rw [hW_eq]
  rw [controlled_conj_commutator_block_decomp dft4 dft4_orthogonal vF4 (shiftF4 a) (shiftF4 b)]
  have hBlock :
      (fun u : Fin 4 => matCommR (shiftF4 a) (matMul (matMul (vF4 u) (shiftF4 b)) (transpose (vF4 u)))) =
      (fun u : Fin 4 => matScale (f4Chi (f4Mul (f4Mul a b) u)) (matId 4)) := by
    funext u
    by_cases hu : u = 0
    · subst hu
      have hv0 : vF4 0 = matId 4 := by simp [vF4]
      rw [hv0, transpose_matId, matMul_id_left, matMul_id_right]
      have hcomm0 : matCommR (shiftF4 a) (shiftF4 b) = matId 4 := by
        funext i j; revert a b i j; decide
      rw [hcomm0, f4Mul_zero]
      have hchi0 : f4Chi 0 = 1 := by decide
      rw [hchi0, matScale_one_bp]
    · have hvu : vF4 u = matMul (transpose (scaleF4 u)) dft4 := by simp [vF4, hu]
      rw [hvu, transpose_matMul, transpose_transpose, dft4_symm]
      have hconj :
          matMul (matMul (matMul (transpose (scaleF4 u)) dft4) (shiftF4 b))
            (matMul dft4 (scaleF4 u)) = phaseF4 (f4Mul u b) := by
        calc matMul (matMul (matMul (transpose (scaleF4 u)) dft4) (shiftF4 b))
                (matMul dft4 (scaleF4 u))
            = matMul (matMul (transpose (scaleF4 u)) (matMul (matMul dft4 (shiftF4 b)) dft4))
                (scaleF4 u) := by simp only [matMul_assoc]
          _ = matMul (matMul (transpose (scaleF4 u)) (phaseF4 b)) (scaleF4 u) := by
              rw [dft4_conj_shiftF4]
          _ = phaseF4 (f4Mul u b) := scaleF4_conj_phaseF4 u b hu
      rw [hconj, heisenberg_weyl_f4_comm, f4Mul_assoc, f4Mul_comm b u, ← f4Mul_assoc]
  rw [hBlock, blockDiagKron_scalar_id]
  have hdiag : matDiag (fun u => f4Chi (f4Mul (f4Mul a b) u)) = phaseF4 (f4Mul a b) := rfl
  rw [hdiag, dft4_symm, matKron_mul, matKron_mul, matMul_id_left, matMul_id_left, dft4_conj_phaseF4]

/-- Arbitrary-height `F_4`-arithmetic formula over `n` field variables. -/
inductive ArithFormulaF4 (n : Nat) where
  | const (c : Fin 4)
  | var (idx : Fin n)
  | add (F1 F2 : ArithFormulaF4 n)
  | scale (u : Fin 4) (F : ArithFormulaF4 n)
  | mul (F1 F2 : ArithFormulaF4 n)

/-- Exact `F_4` evaluation of an arithmetic formula. -/
def ArithFormulaF4.eval {n : Nat} (x : Fin n → Fin 4) : ArithFormulaF4 n → Fin 4
  | .const c => c
  | .var i => x i
  | .add F1 F2 => f4Add (F1.eval x) (F2.eval x)
  | .scale u F => f4Mul u (F.eval x)
  | .mul F1 F2 => f4Mul (F1.eval x) (F2.eval x)

/-- Exact 2-register (`16`-state: `s = 2` clean + `c = 2` catalytic qubits) recursive quantum
    catalytic compiler for arbitrary-height `F_4`-arithmetic formulas. -/
def evalArithF4 {n : Nat} : ArithFormulaF4 n → (Fin n → Fin 4) → Mat (4 * 4) (4 * 4) DyadicQ
  | .const c, _ => matKron (shiftF4 c) (matId 4)
  | .var i, x => matKron (shiftF4 (x i)) (matId 4)
  | .add F1 F2, x => matMul (evalArithF4 F1 x) (evalArithF4 F2 x)
  | .scale u F, x =>
      if u = 0 then matId (4 * 4)
      else matMul (matMul (matKron (scaleF4 u) (matId 4)) (evalArithF4 F x))
             (matKron (transpose (scaleF4 u)) (matId 4))
  | .mul F1 F2, x =>
      let A := matMul (matMul swap16 (evalArithF4 F1 x)) swap16
      let B := matMul (matMul wGateF4 (matMul (matMul swap16 (evalArithF4 F2 x)) swap16))
        (transpose wGateF4)
      matCommR A B

/-- **Exact 2-Register `F_4` Formula Evaluation (`evalArithF4_correct`)**:
    Every arbitrary-height `F_4`-arithmetic formula compiles into an exact `16 × 16` orthogonal
    circuit `evalArithF4 F x = X_4^{F.eval x} ⊗ I_4` with exact `+1` global phase, using 2
    `F_4`-qudits (16 states) vs. classical Ben-Or–Cleve's 3 registers (64 states). -/
theorem evalArithF4_correct {n : Nat} (F : ArithFormulaF4 n) (x : Fin n → Fin 4) :
    evalArithF4 F x = matKron (shiftF4 (F.eval x)) (matId 4) := by
  induction F with
  | const c => rfl
  | var i => rfl
  | add F1 F2 ih1 ih2 =>
      simp only [evalArithF4, ArithFormulaF4.eval]
      rw [ih1, ih2, matKron_mul, shiftF4_mul, matMul_id_left]
  | scale u F ih =>
      simp only [evalArithF4, ArithFormulaF4.eval]
      by_cases hu : u = 0
      · subst hu
        simp only [↓reduceIte, f4Zero_mul, shiftF4_zero, matKron_id]
      · simp only [hu, ↓reduceIte]
        rw [ih, matKron_mul, matKron_mul, matMul_id_left, matMul_id_left,
            scaleF4_conj_shiftF4 u (F.eval x) hu]
  | mul F1 F2 ih1 ih2 =>
      simp only [evalArithF4, ArithFormulaF4.eval]
      rw [ih1, ih2]
      unfold swap16
      rw [swapKron_conj_kron, swapKron_conj_kron]
      exact quantum_ben_or_cleve_f4_mul (F1.eval x) (F2.eval x)

theorem evalArithF4_orthogonal {n : Nat} (F : ArithFormulaF4 n) (x : Fin n → Fin 4) :
    IsOrthogonalMat (evalArithF4 F x) := by
  rw [evalArithF4_correct]
  exact matKron_orthogonal (shiftF4_orthogonal (F.eval x)) (isOrthogonalMat_id 4)

/-- Exact catalyst restoration for every `F_4`-arithmetic formula on arbitrary clean and catalyst states. -/
theorem evalArithF4_restores_catalyst {n : Nat} (F : ArithFormulaF4 n) (x : Fin n → Fin 4)
    (ψ τ : Fin 4 → DyadicQ) :
    matVec (evalArithF4 F x) (vecKron ψ τ) = vecKron (matVec (shiftF4 (F.eval x)) ψ) τ := by
  rw [evalArithF4_correct, matVec_matKron]
  congr 1
  funext i
  unfold matVec matId
  rw [finSum_eq_single i (fun j hne => by simp [Ne.symm hne, zero_mul])]
  simp [one_mul]

end QuantumBenOrCleveF4

/-! ### Part 3: Algebraic Core of `BQCL ⊆ DQC_1` & Lie-Algebraic Center-Collapse -/

/-! #### Section 3A: Exact-Catalyst Reflection Decoupling & Trajectory Factorization (`Theorems A1, A2, A3`) -/

section ReflectionDecouplingAndTrajectories

open CommRingOps

variable {R : Type} [CommRingOps R]

theorem matMul_matFinSum_left {m k n l : Nat} (F : Fin l → Mat m k R) (B : Mat k n R) :
    matMul (matFinSum F) B = matFinSum (fun t => matMul (F t) B) := by
  funext i j; unfold matMul matFinSum
  calc finSum (fun r => finSum (fun t => F t i r) * B r j)
      = finSum (fun r => finSum (fun t => F t i r * B r j)) :=
        finSum_congr (fun r => (finSum_mul_right _ _).symm)
    _ = finSum (fun t => finSum (fun r => F t i r * B r j)) := finSum_comm _

theorem matKron_matFinSum_left {mS nS mC nC l : Nat} (F : Fin l → Mat mS nS R) (B : Mat mC nC R) :
    matKron (matFinSum F) B = matFinSum (fun t => matKron (F t) B) := by
  apply mat_prod_ext; intro i t1 j t2
  simp only [matKron_encodePair, matFinSum]; rw [← finSum_mul_right]

theorem matSub_matKron_id {dS dC : Nat} (A B : Mat dS dS R) :
    matSub (matKron A (matId dC)) (matKron B (matId dC)) = matKron (matSub A B) (matId dC) := by
  apply mat_prod_ext; intro i t1 j t2
  simp only [matSub, matKron_encodePair]; exact (sub_mul _ _ _).symm

theorem matNeg_matKron_left {dS dC : Nat} (A : Mat dS dS R) (B : Mat dC dC R) :
    matNeg (matKron A B) = matKron (matNeg A) B := by
  apply mat_prod_ext; intro i t1 j t2
  simp only [matNeg, matKron_encodePair]; exact (neg_mul _ _).symm

/-- **Exact-Catalyst Reflection Decoupling (`exact_catalyst_reflection_decoupling`, Theorem A3(1))**:
    If `U` on `H_s ⊗ H_c` maps `|s0⟩ ⊗ |j⟩ ↦ |φ⟩ ⊗ |j⟩` for every catalyst basis ket `|j⟩`, then
    `U (|s0⟩⟨s0| ⊗ I_c) U^T = |φ⟩⟨φ| ⊗ I_c` holds as an exact operator identity on all of `H_s ⊗ H_c`,
    regardless of how `U` acts on `span(|s0⟩)^⊥ ⊗ H_c`. -/
theorem exact_catalyst_reflection_decoupling {dS dC : Nat}
    (U : Mat (dS * dC) (dS * dC) R) (s0 φ : Fin dS → R)
    (hAct : ∀ j : Fin dC, matVec U (vecKron s0 (stdKet j)) = vecKron φ (stdKet j)) :
    matMul (matMul U (matKron (projKet s0) (matId dC))) (transpose U) =
      matKron (projKet φ) (matId dC) := by
  rw [matId_eq_sum_projKet dC, matKron_matFinSum_right,
      matMul_matFinSum_right, matMul_matFinSum_left]
  have hterm : ∀ j : Fin dC,
      matMul (matMul U (matKron (projKet s0) (projKet (stdKet j)))) (transpose U) =
        matKron (projKet φ) (projKet (stdKet j)) := by
    intro j
    rw [matKron_projKet, conj_projKet, hAct j, ← matKron_projKet]
  rw [show (fun j : Fin dC =>
      matMul (matMul U (matKron (projKet s0) (projKet (stdKet j)))) (transpose U)) =
      (fun j : Fin dC => matKron (projKet φ) (projKet (stdKet j))) from funext hterm]
  rw [← matKron_matFinSum_right]

/-- **Exact-Catalyst Grover / QSVT Reflection Iterate Decoupling (`exact_catalyst_grover_iterate_decoupling`)**:
    Under exact catalyst restoration on `|s0⟩ ⊗ H_c` and right-orthogonality `U U^T = I`,
    the conjugated reflection `U (2 |s0⟩⟨s0| ⊗ I_c - I) U^T` equals `(2 |φ⟩⟨φ| - I_s) ⊗ I_c` identically,
    so every alternating reflection iterate `G^k` acts as `G_s^k ⊗ I_c` with zero catalyst error. -/
theorem exact_catalyst_grover_iterate_decoupling {dS dC : Nat}
    (U : Mat (dS * dC) (dS * dC) R) (s0 φ : Fin dS → R) (R_acc : Mat dS dS R)
    (hU : matMul U (transpose U) = matId (dS * dC))
    (hAct : ∀ j : Fin dC, matVec U (vecKron s0 (stdKet j)) = vecKron φ (stdKet j)) :
    let R0 := matSub (matScale (natCast 2) (matKron (projKet s0) (matId dC))) (matId (dS * dC))
    let Rφ_s := matSub (matScale (natCast 2) (projKet φ)) (matId dS)
    let G := matNeg (matMul (matMul (matMul U R0) (transpose U)) (matKron R_acc (matId dC)))
    let G_s := matNeg (matMul Rφ_s R_acc)
    matMul (matMul U R0) (transpose U) = matKron Rφ_s (matId dC) ∧
    ∀ k : Nat, matPow G k = matKron (matPow G_s k) (matId dC) := by
  intro R0 Rφ_s G G_s
  have hRefl : matMul (matMul U R0) (transpose U) = matKron Rφ_s (matId dC) := by
    dsimp only [R0, Rφ_s]
    rw [matMul_sub_right, matMul_sub_left, matMul_scale_right, matMul_scale_left,
        matMul_id_right, hU, exact_catalyst_reflection_decoupling U s0 φ hAct,
        ← matKron_scale_left, ← matKron_id dS dC, matSub_matKron_id]
  refine ⟨hRefl, fun k => ?_⟩
  have hG : G = matKron G_s (matId dC) := by
    dsimp only [G, G_s]
    rw [hRefl, matKron_mul, matMul_id_left, matNeg_matKron_left]
  rw [hG]
  induction k with
  | zero => exact (matKron_id dS dC).symm
  | succ k ih =>
      show matMul (matPow (matKron G_s (matId dC)) k) (matKron G_s (matId dC)) =
        matKron (matMul (matPow G_s k) G_s) (matId dC)
      rw [ih, matKron_mul, matMul_id_left]

/-- Complex Hermitian outer product `|u⟩⟨v|` over `ComplexPair R`. -/
def cOuterKetCP {m n : Nat} (u : Fin m → ComplexPair R) (v : Fin n → ComplexPair R) :
    Mat m n (ComplexPair R) :=
  fun i j => u i * ComplexPair.conj (v j)

/-- Complex rank-1 projector `|ψ⟩⟨ψ|` over `ComplexPair R`. -/
def cProjKetCP {n : Nat} (ψ : Fin n → ComplexPair R) : Mat n n (ComplexPair R) :=
  cOuterKetCP ψ ψ

theorem cConj_cProjKetCP {D : Nat} (U : Mat D D (ComplexPair R)) (v : Fin D → ComplexPair R) :
    matMul (matMul U (cProjKetCP v)) (cAdjoint U) = cProjKetCP (cMatVec U v) := by
  funext i j
  unfold matMul cProjKetCP cOuterKetCP cAdjoint cMatVec
  rw [ComplexPair.conj_finSum]
  calc finSum (fun b => finSum (fun a => U i a * (v a * ComplexPair.conj (v b))) *
          ComplexPair.conj (U j b))
      = finSum (fun b => finSum (fun a => U i a * v a) *
          (ComplexPair.conj (U j b) * ComplexPair.conj (v b))) :=
        finSum_congr (fun b => by
          rw [← finSum_mul_right, ← finSum_mul_right]
          exact finSum_congr (fun a => by poly_ring_r))
    _ = finSum (fun a => U i a * v a) * finSum (fun b => ComplexPair.conj (U j b * v b)) := by
        rw [finSum_mul_left]
        congr 1
        exact finSum_congr (fun b => (ComplexPair.conj_mul (U j b) (v b)).symm)

theorem matKron_cProjKetCP {dS dC : Nat} (ψ : Fin dS → ComplexPair R) (τ : Fin dC → ComplexPair R) :
    matKron (cProjKetCP ψ) (cProjKetCP τ) = cProjKetCP (vecKron ψ τ) := by
  apply mat_prod_ext; intro i t1 j t2
  simp only [matKron_encodePair, cProjKetCP, cOuterKetCP, vecKron_encodePair]
  rw [ComplexPair.conj_mul]; poly_ring_r

theorem matId_eq_sum_cProjKetCP (n : Nat) :
    (matId n : Mat n n (ComplexPair R)) = matFinSum (fun k : Fin n => cProjKetCP (stdKet k)) := by
  funext i j; unfold matId matFinSum cProjKetCP cOuterKetCP stdKet
  have hconj0 : ComplexPair.conj (0 : ComplexPair R) = 0 := by
    ext <;> simp <;> poly_ring_r
  have hconj1 : ComplexPair.conj (1 : ComplexPair R) = 1 := by
    ext <;> simp <;> poly_ring_r
  by_cases hij : i = j
  · subst hij
    rw [finSum_eq_single i (fun k hne => by simp [Ne.symm hne, zero_mul])]
    simp [hconj1, one_mul]
  · simp only [hij, ↓reduceIte]
    exact (finSum_eq_zero (fun k => by
      by_cases hik : i = k
      · subst hik; simp [Ne.symm hij, hconj0, mul_zero]
      · simp [hik, zero_mul])).symm

/-- **Complex Unitary Exact-Catalyst Reflection Decoupling (`exact_catalyst_reflection_decoupling_complex`)**:
    Over `ComplexPair R` (including `Z[1/sqrt(2), i]`), `U (|s0⟩⟨s0| ⊗ I_c) U† = |φ⟩⟨φ| ⊗ I_c`
    identically on all of `H_s ⊗ H_c`. -/
theorem exact_catalyst_reflection_decoupling_complex {dS dC : Nat}
    (U : Mat (dS * dC) (dS * dC) (ComplexPair R)) (s0 φ : Fin dS → ComplexPair R)
    (hAct : ∀ j : Fin dC, cMatVec U (vecKron s0 (stdKet j)) = vecKron φ (stdKet j)) :
    matMul (matMul U (matKron (cProjKetCP s0) (matId dC))) (cAdjoint U) =
      matKron (cProjKetCP φ) (matId dC) := by
  rw [matId_eq_sum_cProjKetCP dC, matKron_matFinSum_right,
      matMul_matFinSum_right, matMul_matFinSum_left]
  have hterm : ∀ j : Fin dC,
      matMul (matMul U (matKron (cProjKetCP s0) (cProjKetCP (stdKet j)))) (cAdjoint U) =
        matKron (cProjKetCP φ) (cProjKetCP (stdKet j)) := by
    intro j
    rw [matKron_cProjKetCP, cConj_cProjKetCP, hAct j, ← matKron_cProjKetCP]
  rw [show (fun j : Fin dC =>
      matMul (matMul U (matKron (cProjKetCP s0) (cProjKetCP (stdKet j)))) (cAdjoint U)) =
      (fun j : Fin dC => matKron (cProjKetCP φ) (cProjKetCP (stdKet j))) from funext hterm]
  rw [← matKron_matFinSum_right]

/-- **Exact Kraus Trajectory Channel Factorization (`exact_trajectory_channel_factorization`, Theorem A1)**:
    If every Kraus operator `K_α` maps `|s0⟩ ⊗ |j⟩ ↦ |φ_α⟩ ⊗ |j⟩` for all catalyst basis kets `|j⟩`,
    then the channel `∑_α K_α (|s0⟩⟨s0| ⊗ ρ) K_α^T` equals `(∑_α |φ_α⟩⟨φ_α|) ⊗ ρ` for EVERY `ρ`. -/
theorem exact_trajectory_channel_factorization {r dS dC : Nat}
    (K : Fin r → Mat (dS * dC) (dS * dC) R) (s0 : Fin dS → R) (φ : Fin r → Fin dS → R)
    (hAct : ∀ (α : Fin r) (j : Fin dC), matVec (K α) (vecKron s0 (stdKet j)) = vecKron (φ α) (stdKet j))
    (ρ : Mat dC dC R) :
    matFinSum (fun α => matMul (matMul (K α) (matKron (projKet s0) ρ)) (transpose (K α))) =
      matKron (matFinSum (fun α => projKet (φ α))) ρ := by
  rw [matKron_matFinSum_left]
  congr 1; funext α
  have hcol : ∀ (i : Fin dS) (t b : Fin dC),
      finSum (fun a : Fin dS => K α (encodePair (i, t)) (encodePair (a, b)) * s0 a) =
        if t = b then φ α i else 0 := by
    intro i t b
    have h := congrFun (hAct α b) (encodePair (i, t))
    simp only [matVec, vecKron_encodePair, stdKet] at h
    rw [finSum_prod_encodePair] at h
    simp only [vecKron_encodePair, stdKet] at h
    have hsum : finSum (fun a : Fin dS => finSum (fun c : Fin dC =>
        K α (encodePair (i, t)) (encodePair (a, c)) * (s0 a * (if c = b then (1 : R) else 0)))) =
        finSum (fun a : Fin dS => K α (encodePair (i, t)) (encodePair (a, b)) * s0 a) := by
      refine finSum_congr (fun a => ?_)
      rw [finSum_eq_single b (fun c hc => by simp [hc, mul_zero])]
      simp [mul_one]
    rw [hsum] at h
    by_cases htb : t = b
    · subst htb; simp only [↓reduceIte, mul_one] at h ⊢; exact h
    · simp only [htb, ↓reduceIte, mul_zero] at h ⊢; exact h
  apply mat_prod_ext; intro i1 t1 i2 t2
  simp only [matMul, transpose, matKron_encodePair, projKet, outerKet]
  rw [finSum_prod_encodePair]
  calc finSum (fun a2 : Fin dS => finSum (fun b2 : Fin dC =>
          finSum (fun l => K α (encodePair (i1, t1)) l * matKron (projKet s0) ρ l (encodePair (a2, b2))) *
            K α (encodePair (i2, t2)) (encodePair (a2, b2))))
      = finSum (fun a2 : Fin dS => finSum (fun b2 : Fin dC =>
          (φ α i1 * ρ t1 b2 * s0 a2) * K α (encodePair (i2, t2)) (encodePair (a2, b2)))) := by
        refine finSum_congr (fun a2 => finSum_congr (fun b2 => ?_))
        congr 1
        rw [finSum_prod_encodePair]
        simp only [matKron_encodePair, projKet, outerKet]
        calc finSum (fun a1 : Fin dS => finSum (fun b1 : Fin dC =>
                K α (encodePair (i1, t1)) (encodePair (a1, b1)) * (s0 a1 * s0 a2 * ρ b1 b2)))
            = finSum (fun b1 : Fin dC =>
                (finSum (fun a1 : Fin dS => K α (encodePair (i1, t1)) (encodePair (a1, b1)) * s0 a1)) *
                  (s0 a2 * ρ b1 b2)) := by
              rw [finSum_comm]
              refine finSum_congr (fun b1 => ?_)
              rw [← finSum_mul_right]
              exact finSum_congr (fun a1 => by poly_ring_r)
          _ = finSum (fun b1 : Fin dC => (if t1 = b1 then φ α i1 else 0) * (s0 a2 * ρ b1 b2)) :=
              finSum_congr (fun b1 => by rw [hcol i1 t1 b1])
          _ = φ α i1 * ρ t1 b2 * s0 a2 := by
              rw [finSum_eq_single t1 (fun b1 hb1 => by simp [Ne.symm hb1, zero_mul])]
              simp only [↓reduceIte]; poly_ring_r
    _ = finSum (fun b2 : Fin dC => (φ α i1 * ρ t1 b2) *
          finSum (fun a2 : Fin dS => K α (encodePair (i2, t2)) (encodePair (a2, b2)) * s0 a2)) := by
        rw [finSum_comm]
        refine finSum_congr (fun b2 => ?_)
        rw [← finSum_mul_left]
        exact finSum_congr (fun a2 => by poly_ring_r)
    _ = finSum (fun b2 : Fin dC => (φ α i1 * ρ t1 b2) * (if t2 = b2 then φ α i2 else 0)) :=
        finSum_congr (fun b2 => by rw [hcol i2 t2 b2])
    _ = φ α i1 * φ α i2 * ρ t1 t2 := by
        rw [finSum_eq_single t2 (fun b2 hb2 => by simp [Ne.symm hb2, mul_zero])]
        simp only [↓reduceIte]; poly_ring_r

/-- **Exact Prefix Scalar-Gram & Knill–Laflamme Prefix Isometry (`exact_prefix_scalar_gram`, Theorem A1(3) & A2(1))**:
    Given prefix Kraus operators `A_α : H_c → H_s ⊗ H_c` and a trace-preserving suffix Kraus family
    `∑_β L_β^T L_β = I_{sc}` whose composites factor as `L_β A_α = |φ_{β,α}⟩ ⊗ I_c`,
    the prefix Gram operators are exact scalar multiples of `I_c`:
    `A_{α1}^T A_{α2} = (∑_β ⟨φ_{β,α1} | φ_{β,α2}⟩) • I_c`. -/
theorem exact_prefix_scalar_gram {rA rL dS dC : Nat}
    (A : Fin rA → Mat (dS * dC) dC R)
    (L : Fin rL → Mat (dS * dC) (dS * dC) R)
    (φ : Fin rL → Fin rA → Fin dS → R)
    (hTP : matFinSum (fun β => matMul (transpose (L β)) (L β)) = matId (dS * dC))
    (hComp : ∀ (β : Fin rL) (α : Fin rA) (i : Fin dS) (t1 t2 : Fin dC),
      matMul (L β) (A α) (encodePair (i, t1)) t2 = if t1 = t2 then φ β α i else 0)
    (α1 α2 : Fin rA) :
    matMul (transpose (A α1)) (A α2) =
      matScale (finSum (fun β => ketDot (φ β α1) (φ β α2))) (matId dC) := by
  have hIns : matMul (transpose (A α1)) (A α2) =
      matFinSum (fun β => matMul (transpose (matMul (L β) (A α1))) (matMul (L β) (A α2))) := by
    calc matMul (transpose (A α1)) (A α2)
        = matMul (transpose (A α1)) (matMul (matId (dS * dC)) (A α2)) := by rw [matMul_id_left]
      _ = matMul (transpose (A α1))
            (matMul (matFinSum (fun β => matMul (transpose (L β)) (L β))) (A α2)) := by rw [hTP]
      _ = matFinSum (fun β => matMul (transpose (A α1)) (matMul (matMul (transpose (L β)) (L β)) (A α2))) := by
          rw [matMul_matFinSum_left, matMul_matFinSum_right]
      _ = matFinSum (fun β => matMul (transpose (matMul (L β) (A α1))) (matMul (L β) (A α2))) := by
          congr 1; funext β; rw [transpose_matMul]; simp only [matMul_assoc]
  rw [hIns]
  funext t1 t2
  simp only [matFinSum, matMul, transpose, matScale, matId]
  rw [← finSum_mul_right]
  refine finSum_congr (fun β => ?_)
  rw [finSum_prod_encodePair]
  have hinner : finSum (fun i : Fin dS => finSum (fun t : Fin dC =>
      matMul (L β) (A α1) (encodePair (i, t)) t1 * matMul (L β) (A α2) (encodePair (i, t)) t2)) =
      ketDot (φ β α1) (φ β α2) * (if t1 = t2 then (1 : R) else 0) := by
    unfold ketDot
    rw [← finSum_mul_right]
    refine finSum_congr (fun i => ?_)
    rw [finSum_congr (fun t => by rw [hComp β α1 i t t1, hComp β α2 i t t2])]
    rw [finSum_eq_single t1 (fun t ht => by simp [ht, zero_mul])]
    by_cases h12 : t1 = t2
    · subst h12; simp [mul_one]
    · simp [h12, mul_zero]
  exact hinner

end ReflectionDecouplingAndTrajectories

/-! #### Section 3B: Universal CPTP Choi–Frobenius Bound, Markov SV Count, & `4^c`-Cancellation (`Theorem A4`) -/

section ChoiFrobeniusAnd4cCancellation

open CommRingOps LinearOrderedCommRing

/-- Vectorization `vec(A) ∈ R^{D^2}` of a `D × D` matrix `A`. -/
def vecMat {D : Nat} {R : Type} (A : Mat D D R) : Fin (D * D) → R :=
  fun idx => A (splitIdx idx).1 (splitIdx idx).2

/-- Choi matrix `J(K) = ∑_α |vec(K_α)⟩⟨vec(K_α)|` of a Kraus family `K`. -/
def choiMat {r D : Nat} {R : Type} [CommRingOps R]
    (K : Fin r → Mat D D R) : Mat (D * D) (D * D) R :=
  matFinSum (fun α => projKet (vecMat (K α)))

/-- Liouville superoperator matrix `M_K = ∑_α K_α ⊗ K_α` of a Kraus family `K`. -/
def liouvilleMat {r D : Nat} {R : Type} [CommRingOps R]
    (K : Fin r → Mat D D R) : Mat (D * D) (D * D) R :=
  matFinSum (fun α => matKron (K α) (K α))

/-- Triangular number `m(m + 1)/2` (`triNum (T + 1) = (T + 1)(T + 2)/2 = binom(T + 2, 2)`). -/
def triNum (m : Nat) : Nat := m * (m + 1) / 2

theorem triNum_zero : triNum 0 = 0 := rfl

theorem triNum_succ (m : Nat) : triNum (m + 1) = triNum m + (m + 1) := by
  unfold triNum
  have h1 : (m + 1) * (m + 2) = m * (m + 1) + 2 * (m + 1) := by
    have : (m + 1) * (m + 2) = (m + 1) * m + (m + 1) * 2 := Nat.mul_add (m + 1) m 2
    rw [this, Nat.mul_comm (m + 1) m, Nat.mul_comm (m + 1) 2]
  rw [h1, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

/-- Count how many `i : Fin N` satisfy a Boolean predicate `p i = true`. -/
def countFinTrue : {N : Nat} → (Fin N → Bool) → Nat
  | 0, _ => 0
  | N + 1, p => countFinTrue (fun i : Fin N => p i.castSucc) + if p (Fin.last N) then 1 else 0

section ChoiRingIdentities

variable {R : Type} [CommRingOps R]

theorem ketDot_vecMat {D : Nat} (A B : Mat D D R) :
    ketDot (vecMat A) (vecMat B) = matTrace (matMul (transpose A) B) := by
  unfold ketDot vecMat
  rw [finSum_prod_encodePair, matTrace_transpose_mul_eq_entrySum]
  exact finSum_congr (fun i => finSum_congr (fun j => by simp))

theorem matTrace_psd_sum {r M : Nat} (v : Fin r → Fin M → R) :
    matTrace (matFinSum (fun α => projKet (v α))) = finSum (fun α => ketDot (v α) (v α)) := by
  rw [matTrace_matFinSum_bp]
  exact finSum_congr (fun α => matTrace_projKet (v α))

theorem matTrace_mul_projKet_projKet {M : Nat} (u v : Fin M → R) :
    matTrace (matMul (projKet u) (projKet v)) = ketDot u v * ketDot u v := by
  unfold matTrace matMul projKet outerKet ketDot
  calc finSum (fun i => finSum (fun k => (u i * u k) * (v k * v i)))
      = finSum (fun i => (u i * v i) * finSum (fun k => u k * v k)) :=
        finSum_congr (fun i => by
          rw [← finSum_mul_left]; exact finSum_congr (fun k => by poly_ring_r))
    _ = finSum (fun i => u i * v i) * finSum (fun k => u k * v k) := finSum_mul_right _ _

theorem matTrace_psd_sum_sq {r M : Nat} (v : Fin r → Fin M → R) :
    matTrace (matMul (matFinSum (fun α => projKet (v α))) (matFinSum (fun β => projKet (v β)))) =
      finSum (fun α => finSum (fun β => ketDot (v α) (v β) * ketDot (v α) (v β))) := by
  rw [matMul_matFinSum_left, matTrace_matFinSum_bp]
  refine finSum_congr (fun α => ?_)
  rw [matMul_matFinSum_right, matTrace_matFinSum_bp]
  exact finSum_congr (fun β => matTrace_mul_projKet_projKet (v α) (v β))

/-- Exact Choi–Liouville Frobenius identity:
    `‖∑_α K_α ⊗ K_α‖_F^2 = ∑_{α, β} (Tr(K_α^T K_β))^2 = Tr(J(K)^2)`. -/
theorem frobNormSq_liouvilleMat_eq_choi_trace_sq {r D : Nat} (K : Fin r → Mat D D R) :
    frobNormSq (liouvilleMat K) =
      finSum (fun α => finSum (fun β =>
        matTrace (matMul (transpose (K α)) (K β)) * matTrace (matMul (transpose (K α)) (K β)))) ∧
    frobNormSq (liouvilleMat K) = matTrace (matMul (choiMat K) (choiMat K)) := by
  have hT : transpose (liouvilleMat K) = matFinSum (fun α => matKron (transpose (K α)) (transpose (K α))) := by
    funext i j; unfold transpose liouvilleMat matFinSum
    exact finSum_congr (fun α => by
      have h := congrFun (congrFun (transpose_matKron (K α) (K α)) i) j
      exact h)
  have h1 : frobNormSq (liouvilleMat K) =
      finSum (fun α => finSum (fun β =>
        matTrace (matMul (transpose (K α)) (K β)) * matTrace (matMul (transpose (K α)) (K β)))) := by
    rw [frobNormSq_eq_trace_transpose_mul, hT, matMul_matFinSum_left, matTrace_matFinSum_bp]
    refine finSum_congr (fun α => ?_)
    unfold liouvilleMat
    rw [matMul_matFinSum_right, matTrace_matFinSum_bp]
    refine finSum_congr (fun β => ?_)
    rw [matKron_mul, matTrace_matKron]
  refine ⟨h1, ?_⟩
  rw [h1, choiMat, matTrace_psd_sum_sq]
  exact finSum_congr (fun α => finSum_congr (fun β => by rw [ketDot_vecMat]))

theorem matTrace_choiMat_of_cptp {r D : Nat} (K : Fin r → Mat D D R)
    (hTP : matFinSum (fun α => matMul (transpose (K α)) (K α)) = matId D) :
    matTrace (choiMat K) = natCast D := by
  unfold choiMat
  rw [matTrace_psd_sum]
  calc finSum (fun α => ketDot (vecMat (K α)) (vecMat (K α)))
      = finSum (fun α => matTrace (matMul (transpose (K α)) (K α))) :=
        finSum_congr (fun α => ketDot_vecMat (K α) (K α))
    _ = matTrace (matFinSum (fun α => matMul (transpose (K α)) (K α))) :=
        (matTrace_matFinSum_bp _).symm
    _ = matTrace (matId D) := by rw [hTP]
    _ = natCast D := matTrace_matId_bp D

theorem finSum_countFinTrue_eq_natCast :
    ∀ {N : Nat} (p : Fin N → Bool),
      finSum (fun i : Fin N => if p i then (1 : R) else 0) = natCast (countFinTrue p)
  | 0, _ => rfl
  | N + 1, p => by
      simp only [finSum, countFinTrue, natCast_add]
      rw [finSum_countFinTrue_eq_natCast (fun i : Fin N => p i.castSucc)]
      cases p (Fin.last N) <;> simp [natCast_zero, natCast_one]

/-- Exact Neumann series telescoping identity over any `CommRingOps R`:
    `(I - X) · ∑_{k < K} X^k = I - X^K`. -/
theorem neumann_series_telescope {N : Nat} (X : Mat N N R) (K : Nat) :
    matMul (matSub (matId N) X) (matFinSum (fun k : Fin K => matPow X k.val)) =
      matSub (matId N) (matPow X K) := by
  induction K with
  | zero =>
      funext i j
      simp only [matMul, matSub, matFinSum, matPow, finSum, mul_zero, finSum_zero, sub_self]
  | succ K ih =>
      have hsplit : matFinSum (fun k : Fin (K + 1) => matPow X k.val) =
          matAdd (matFinSum (fun k : Fin K => matPow X k.val)) (matPow X K) := by
        funext i j; simp only [matFinSum, matAdd, finSum]; rfl
      rw [hsplit, matMul_add_right, ih, matMul_sub_left, matMul_id_left, ← matPow_succ_left]
      funext i j; simp only [matAdd, matSub]; poly_ring_r

end ChoiRingIdentities

section ChoiOrderedBounds

variable {R : Type} [LinearOrderedCommRing R]

/-- **Constructive PSD Gram Trace-Squared Bound (`psd_gram_trace_sq_le_sq_trace`)**:
    Over ANY `LinearOrderedCommRing R` (no eigenvalues or `Classical.choice`), every PSD matrix
    `J = ∑_α |v_α⟩⟨v_α|` satisfies `Tr(J^2) = ∑_{α,β} ⟨v_α, v_β⟩^2 ≤ (∑_α ‖v_α‖^2)^2 = (Tr J)^2`. -/
theorem psd_gram_trace_sq_le_sq_trace {r M : Nat} (v : Fin r → Fin M → R) :
    let J := matFinSum (fun α => projKet (v α))
    le (matTrace (matMul J J)) (matTrace J * matTrace J) := by
  intro J
  dsimp only [J]
  rw [matTrace_psd_sum_sq, matTrace_psd_sum]
  rw [← finSum_outer_prod (fun α => ketDot (v α) (v α)) (fun β => ketDot (v β) (v β))]
  exact finSum_le_bp (fun α => finSum_le_bp (fun β => finSum_cauchy_schwarz (v α) (v β)))

/-- **Universal CPTP Choi–Frobenius Bound (`cptp_liouville_frobenius_le_dim_sq`, Theorem A4 Lemma 1)**:
    For ANY trace-preserving Kraus family `K : Fin r → Mat D D R` (`∑_α K_α^T K_α = I_D`),
    its Liouville operator Frobenius norm squared satisfies
    `‖M_K‖_F^2 = ∑_{α,β} (Tr(K_α^T K_β))^2 = Tr(J(K)^2) ≤ (Tr J(K))^2 = D^2`. -/
theorem cptp_liouville_frobenius_le_dim_sq {r D : Nat} (K : Fin r → Mat D D R)
    (hTP : matFinSum (fun α => matMul (transpose (K α)) (K α)) = matId D) :
    frobNormSq (liouvilleMat K) = matTrace (matMul (choiMat K) (choiMat K)) ∧
    matTrace (choiMat K) = natCast D ∧
    le (frobNormSq (liouvilleMat K)) (natCast D * natCast D) := by
  have hEq := (frobNormSq_liouvilleMat_eq_choi_trace_sq K).2
  have hTr := matTrace_choiMat_of_cptp K hTP
  refine ⟨hEq, hTr, ?_⟩
  rw [hEq, ← hTr]
  unfold choiMat
  exact psd_gram_trace_sq_le_sq_trace (fun α => vecMat (K α))

theorem finSum_lowerTri_ones :
    ∀ (m : Nat),
      finSum (fun a : Fin m => finSum (fun b : Fin m => if b.val ≤ a.val then (1 : R) else 0)) =
        natCast (triNum m)
  | 0 => rfl
  | m + 1 => by
      simp only [finSum]
      have htop : finSum (fun a : Fin m =>
          finSum (fun b : Fin m => if b.castSucc.val ≤ a.castSucc.val then (1 : R) else 0) +
            if (Fin.last m).val ≤ a.castSucc.val then (1 : R) else 0) =
          natCast (triNum m) := by
        have hzero : ∀ a : Fin m, (if (Fin.last m).val ≤ a.castSucc.val then (1 : R) else 0) = 0 := by
          intro a; have := a.isLt; simp [show ¬ (m ≤ a.val) by omega]
        rw [finSum_congr (fun a => by rw [hzero a, add_zero])]
        exact finSum_lowerTri_ones m
      have hlast : finSum (fun b : Fin m => if b.castSucc.val ≤ (Fin.last m).val then (1 : R) else 0) +
          (if (Fin.last m).val ≤ (Fin.last m).val then (1 : R) else 0) = natCast (m + 1) := by
        have hall : ∀ b : Fin m, (if b.castSucc.val ≤ (Fin.last m).val then (1 : R) else 0) = 1 := by
          intro b; have := b.isLt; simp [show b.val ≤ m by omega]
        rw [finSum_congr hall, finSum_one m]
        simp only [Nat.le_refl, ↓reduceIte]; rfl
      rw [htop, hlast, triNum_succ, natCast_add (triNum m) (m + 1)]

theorem frobNormSq_ofBlocks {B M : Nat} (F : Fin B → Fin B → Mat M M R) :
    frobNormSq (ofBlocks F) = finSum (fun a : Fin B => finSum (fun b : Fin B => frobNormSq (F a b))) := by
  unfold frobNormSq
  rw [finSum_blockIdx (R := R)]
  refine finSum_congr (fun a => ?_)
  rw [finSum_congr (fun i => finSum_blockIdx (R := R) _), finSum_comm]
  exact finSum_congr (fun b => finSum_congr (fun i => finSum_congr (fun j => by simp only [ofBlocks_blockIdx])))

/-- **Triangular Clock-Block CPTP Frobenius Bound (`block_lower_tri_cptp_frob_bound`)**:
    A `(T + 1) × (T + 1)` block lower-triangular transition inverse `A^{-1} = ofBlocks F` whose
    lower-triangular blocks each satisfy `‖F_{a,b}‖_F^2 ≤ B` obeys `‖A^{-1}‖_F^2 ≤ binom(T + 2, 2) · B`. -/
theorem block_lower_tri_cptp_frob_bound {T M : Nat}
    (F : Fin (T + 1) → Fin (T + 1) → Mat M M R) (B : R)
    (hUpper : ∀ a b : Fin (T + 1), ¬ b.val ≤ a.val → F a b = matZero M M)
    (hLower : ∀ a b : Fin (T + 1), b.val ≤ a.val → le (frobNormSq (F a b)) B) :
    le (frobNormSq (ofBlocks F)) (natCast (triNum (T + 1)) * B) := by
  rw [frobNormSq_ofBlocks]
  have hle : le (finSum (fun a : Fin (T + 1) => finSum (fun b : Fin (T + 1) => frobNormSq (F a b))))
      (finSum (fun a : Fin (T + 1) => finSum (fun b : Fin (T + 1) =>
        (if b.val ≤ a.val then (1 : R) else 0) * B))) := by
    refine finSum_le_bp (fun a => finSum_le_bp (fun b => ?_))
    by_cases hba : b.val ≤ a.val
    · simp only [hba, ↓reduceIte, one_mul]; exact hLower a b hba
    · simp only [hba, ↓reduceIte, zero_mul]
      rw [hUpper a b hba]
      have hz : frobNormSq (matZero M M : Mat M M R) = 0 := by
        unfold frobNormSq matZero
        exact finSum_eq_zero (fun _ => finSum_eq_zero (fun _ => mul_zero 0))
      rw [hz]; exact le_refl 0
  have hsum : finSum (fun a : Fin (T + 1) => finSum (fun b : Fin (T + 1) =>
      (if b.val ≤ a.val then (1 : R) else 0) * B)) = natCast (triNum (T + 1)) * B := by
    rw [finSum_congr (fun a => finSum_mul_right _ B), finSum_mul_right, finSum_lowerTri_ones]
  rwa [hsum] at hle

/-- **Constructive Markov Singular-Value Count Bound (`markov_small_sv_count_bound`)**:
    Given singular values `s_i > 0` with inverses `s_i · r_i = 1` obeying `∑_i r_i^2 ≤ B`,
    the number `K_{δ0}` of singular values with `s_i ≤ δ0` satisfies
    `K_{δ0} ≤ δ0^2 · B` (and `K_{δ0} · δ0^{-2} ≤ B` whenever `δ0 · δ0_inv = 1`). -/
theorem markov_small_sv_count_bound {N : Nat}
    (s r : Fin N → R) (δ0 B : R) (isSmall : Fin N → Bool)
    (hs_pos : ∀ i, 0 < s i) (hinv : ∀ i, s i * r i = 1)
    (hSmall : ∀ i, isSmall i = true → le (s i) δ0)
    (hSum : le (finSum (fun i => r i * r i)) B) :
    le (natCast (countFinTrue isSmall)) ((δ0 * δ0) * B) ∧
    (∀ δ0_inv : R, δ0 * δ0_inv = 1 →
      le (natCast (countFinTrue isSmall) * (δ0_inv * δ0_inv)) B) := by
  have hr_pos : ∀ i, 0 < r i := by
    intro i
    rcases lt_trichotomy (r i) 0 with hneg | hz | hpos
    · have hlt := mul_lt_mul_of_pos_left_bp (hs_pos i) hneg
      rw [hinv i, mul_zero] at hlt
      exact absurd (lt_trans zero_lt_one hlt) (lt_irrefl 0)
    · have := hinv i; rw [hz, mul_zero] at this
      exact absurd this (ne_of_lt zero_lt_one)
    · exact hpos
  have hpt : ∀ i : Fin N, le (if isSmall i then (1 : R) else 0) ((δ0 * δ0) * (r i * r i)) := by
    intro i
    cases hi : isSmall i with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact mul_nonneg (mul_self_nonneg δ0) (mul_self_nonneg (r i))
    | true =>
        simp only [↓reduceIte]
        have h1 : le (1 : R) (δ0 * r i) := by
          have hm := mul_le_mul_of_nonneg_right_bp (hSmall i hi) (Or.inl (hr_pos i))
          rwa [hinv i] at hm
        have h2 := mul_le_mul_of_nonneg_left_bp (Or.inl zero_lt_one) h1
        have h3 := mul_le_mul_of_nonneg_right_bp h1 (le_trans (Or.inl zero_lt_one) h1)
        have hsq : le (1 : R) ((δ0 * r i) * (δ0 * r i)) := by
          rw [mul_one, one_mul] at h2; rw [one_mul] at h3; exact le_trans h2 h3
        rwa [show (δ0 * r i) * (δ0 * r i) = (δ0 * δ0) * (r i * r i) by poly_ring_r] at hsq
  have hBound : le (natCast (countFinTrue isSmall)) ((δ0 * δ0) * B) := by
    rw [← finSum_countFinTrue_eq_natCast isSmall]
    have h1 := finSum_le_bp hpt
    rw [finSum_mul_left] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_left_bp (mul_self_nonneg δ0) hSum)
  refine ⟨hBound, fun δ0_inv hδ => ?_⟩
  have hmul := mul_le_mul_of_nonneg_right_bp hBound (mul_self_nonneg δ0_inv)
  rwa [show ((δ0 * δ0) * B) * (δ0_inv * δ0_inv) = ((δ0 * δ0_inv) * (δ0 * δ0_inv)) * B by poly_ring_r,
       hδ, one_mul, one_mul] at hmul

/-- Zero-overshoot truncated Neumann shrinkage: for `0 ≤ s̃ ≤ 1` and `r ≥ 0`,
    `0 ≤ (1 - s̃^2)^K ≤ 1` and `((1 - s̃^2)^K · r)^2 ≤ r^2` everywhere. -/
theorem neumann_truncation_shrinkage {sTilde r : R} (hs0 : le 0 sTilde) (hs1 : le sTilde 1)
    (K : Nat) :
    le 0 (ringPow (1 - sTilde * sTilde) K) ∧
    le (ringPow (1 - sTilde * sTilde) K) 1 ∧
    le ((ringPow (1 - sTilde * sTilde) K * r) * (ringPow (1 - sTilde * sTilde) K * r)) (r * r) := by
  have hsq_le : le (sTilde * sTilde) 1 := by
    have h1 := mul_le_mul_of_nonneg_right_bp hs1 hs0
    rw [one_mul] at h1
    exact le_trans h1 hs1
  have hbase0 : le 0 (1 - sTilde * sTilde) := le_iff_sub_nonneg_bp.mp hsq_le
  have hbase1 : le (1 - sTilde * sTilde) 1 := by
    rw [le_iff_sub_nonneg_bp, show (1 : R) - (1 - sTilde * sTilde) = sTilde * sTilde by poly_ring_r]
    exact mul_self_nonneg sTilde
  have hp0 := ringPow_nonneg hbase0 K
  have hp1 := ringPow_le_one hbase0 hbase1 K
  refine ⟨hp0, hp1, ?_⟩
  have hp2 : le (ringPow (1 - sTilde * sTilde) K * ringPow (1 - sTilde * sTilde) K) 1 := by
    have hm := mul_le_mul_of_nonneg_right_bp hp1 hp0
    rw [one_mul] at hm; exact le_trans hm hp1
  have hm := mul_le_mul_of_nonneg_right_bp hp2 (mul_self_nonneg r)
  rwa [one_mul, show (ringPow (1 - sTilde * sTilde) K * ringPow (1 - sTilde * sTilde) K) * (r * r) =
      (ringPow (1 - sTilde * sTilde) K * r) * (ringPow (1 - sTilde * sTilde) K * r) by poly_ring_r] at hm

/-- **Cauchy–Schwarz `4^c`-Cancellation Law (`neumann_small_sv_4c_cancellation`, Theorem A4 Core)**:
    In the small-singular-value error term `E_small = (2^{s/2} / 4^c) Tr(X^T Y)` (represented in
    cleared squared form `(4^c)^2 E_small^2 = 2^s (Tr(X^T Y))^2`), multiplying the Markov-CPT
    bound `‖X‖_F^2 ≤ δ0^2 · binom(T + 2, 2) · 4^{s+c}` against `‖Y‖_F^2 ≤ (T + 1) · 4^c` (exact
    `BQCL`, Theorem A2) or `‖Y‖_F^2 ≤ (T + 1) · 4^{s+c}` (`BQCL_{EPR,ε}`, Lemma 1) cancels
    `D_c^4 = (4^c)^2` identically on both sides, yielding a `c`-independent error bound. -/
theorem neumann_small_sv_4c_cancellation {N : Nat}
    (X Y : Mat N N R) (T s c : Nat) (δ0 E_small : R)
    (hE : (natCast (4 ^ c) * natCast (4 ^ c)) * (E_small * E_small) =
      natCast (2 ^ s) * (matTrace (matMul (transpose X) Y) * matTrace (matMul (transpose X) Y)))
    (hX : le (frobNormSq X) (δ0 * δ0 * natCast (triNum (T + 1)) * natCast (4 ^ (s + c)))) :
    (le (frobNormSq Y) (natCast (T + 1) * natCast (4 ^ c)) →
      le (E_small * E_small)
        (δ0 * δ0 * natCast (triNum (T + 1)) * natCast (T + 1) * natCast (2 ^ (3 * s)))) ∧
    (le (frobNormSq Y) (natCast (T + 1) * natCast (4 ^ (s + c))) →
      le (E_small * E_small)
        (δ0 * δ0 * natCast (triNum (T + 1)) * natCast (T + 1) * natCast (2 ^ (5 * s)))) := by
  have hCS := matTrace_transpose_mul_sq_le_frob X Y
  have hXnn : le 0 (frobNormSq X) := finSum_nonneg (fun _ => finSum_nonneg (fun _ => mul_self_nonneg _))
  have hYnn : le 0 (frobNormSq Y) := finSum_nonneg (fun _ => finSum_nonneg (fun _ => mul_self_nonneg _))
  have h4c_pos : (0 : R) < natCast (4 ^ c) := natCast_pos_bp (Nat.pow_pos (by decide))
  have h4c2_pos : (0 : R) < natCast (4 ^ c) * natCast (4 ^ c) := mul_pos h4c_pos h4c_pos
  have h4sc : (natCast (4 ^ (s + c)) : R) = natCast (4 ^ s) * natCast (4 ^ c) := by
    rw [Nat.pow_add, natCast_mul]
  have h2s_4s : (natCast (2 ^ s) : R) * natCast (4 ^ s) = natCast (2 ^ (3 * s)) := by
    rw [← natCast_mul, show 4 ^ s = 2 ^ (2 * s) by
      rw [show (4 : Nat) = 2 ^ 2 by rfl, ← Nat.pow_mul], ← Nat.pow_add,
      show s + 2 * s = 3 * s by omega]
  have h2s_4s_4s : (natCast (2 ^ s) : R) * (natCast (4 ^ s) * natCast (4 ^ s)) = natCast (2 ^ (5 * s)) := by
    rw [← natCast_mul, ← natCast_mul, show 4 ^ s = 2 ^ (2 * s) by
      rw [show (4 : Nat) = 2 ^ 2 by rfl, ← Nat.pow_mul], ← Nat.pow_add, ← Nat.pow_add,
      show s + (2 * s + 2 * s) = 5 * s by omega]
  constructor
  · intro hY
    have hprod : le (frobNormSq X * frobNormSq Y)
        ((δ0 * δ0 * natCast (triNum (T + 1)) * natCast (4 ^ (s + c))) *
          (natCast (T + 1) * natCast (4 ^ c))) :=
      le_trans (mul_le_mul_of_nonneg_right_bp hX hYnn)
        (mul_le_mul_of_nonneg_left_bp (le_trans hXnn hX) hY)
    have hscaled := mul_le_mul_of_nonneg_left_bp (natCast_nonneg_bp (2 ^ s)) (le_trans hCS hprod)
    rw [← hE, h4sc] at hscaled
    apply le_of_mul_le_mul_pos_left_bp h4c2_pos
    have hrew : natCast (2 ^ s) *
        ((δ0 * δ0 * natCast (triNum (T + 1)) * (natCast (4 ^ s) * natCast (4 ^ c))) *
          (natCast (T + 1) * natCast (4 ^ c))) =
        (natCast (4 ^ c) * natCast (4 ^ c)) *
          (δ0 * δ0 * natCast (triNum (T + 1)) * natCast (T + 1) * (natCast (2 ^ s) * natCast (4 ^ s))) := by
      poly_ring_r
    rw [hrew, h2s_4s] at hscaled
    exact hscaled
  · intro hY
    have hprod : le (frobNormSq X * frobNormSq Y)
        ((δ0 * δ0 * natCast (triNum (T + 1)) * natCast (4 ^ (s + c))) *
          (natCast (T + 1) * natCast (4 ^ (s + c)))) :=
      le_trans (mul_le_mul_of_nonneg_right_bp hX hYnn)
        (mul_le_mul_of_nonneg_left_bp (le_trans hXnn hX) hY)
    have hscaled := mul_le_mul_of_nonneg_left_bp (natCast_nonneg_bp (2 ^ s)) (le_trans hCS hprod)
    rw [← hE, h4sc] at hscaled
    apply le_of_mul_le_mul_pos_left_bp h4c2_pos
    have hrew : natCast (2 ^ s) *
        ((δ0 * δ0 * natCast (triNum (T + 1)) * (natCast (4 ^ s) * natCast (4 ^ c))) *
          (natCast (T + 1) * (natCast (4 ^ s) * natCast (4 ^ c)))) =
        (natCast (4 ^ c) * natCast (4 ^ c)) *
          (δ0 * δ0 * natCast (triNum (T + 1)) * natCast (T + 1) *
            (natCast (2 ^ s) * (natCast (4 ^ s) * natCast (4 ^ s)))) := by
      poly_ring_r
    rw [hrew, h2s_4s_4s] at hscaled
    exact hscaled

end ChoiOrderedBounds

end ChoiFrobeniusAnd4cCancellation

/-! #### Section 3C: Szegedy/Jordan Reflection Walk Chebyshev Identity & Binomial–Chebyshev Expansion -/

section SzegedyChebyshevWalk

open CommRingOps

variable {R : Type} [CommRingOps R]

/-- Matrix Chebyshev polynomial of the first kind `T_j(M)` over any `CommRingOps R`:
    `T_0(M) = I`, `T_1(M) = M`, `T_{j+2}(M) = 2 M T_{j+1}(M) - T_j(M)`. -/
def matChebyshevT {N : Nat} (M : Mat N N R) : Nat → Mat N N R
  | 0 => matId N
  | 1 => M
  | j + 2 => matSub (matScale (natCast 2) (matMul M (matChebyshevT M (j + 1)))) (matChebyshevT M j)

/-- Scalar Chebyshev polynomial of the first kind `T_j(x)` over any `CommRingOps R`. -/
def chebyshevT (x : R) : Nat → R
  | 0 => 1
  | 1 => x
  | j + 2 => natCast 2 * x * chebyshevT x (j + 1) - chebyshevT x j

private theorem matMul_neg_left_ab {m k n : Nat} (A : Mat m k R) (B : Mat k n R) :
    matMul (matNeg A) B = matNeg (matMul A B) := by
  funext i j; simp only [matMul, matNeg, ← finSum_neg]
  exact finSum_congr (fun _ => neg_mul _ _)

private theorem matMul_neg_right_ab {m k n : Nat} (A : Mat m k R) (B : Mat k n R) :
    matMul A (matNeg B) = matNeg (matMul A B) := by
  funext i j; simp only [matMul, matNeg, ← finSum_neg]
  exact finSum_congr (fun _ => mul_neg _ _)

private theorem matNeg_neg_ab {m n : Nat} (A : Mat m n R) : matNeg (matNeg A) = A :=
  funext (fun _ => funext (fun _ => neg_neg _))

/-- **Szegedy/Jordan Reflection Walk Step Identity (`szegedy_walk_chebyshev_step`)**:
    For any two reflections `R0^2 = I, R1^2 = I` over ANY `CommRingOps R`, letting
    `W = -R0 R1` and `Winv = -R1 R0`, we have `W Winv = I`, `Winv W = I`,
    `W + Winv = -R0 R1 - R1 R0`, and the exact 3-term Chebyshev recurrence
    `W^{j+2} = (W + Winv) W^{j+1} - W^j` for all `j : Nat`. -/
theorem szegedy_walk_chebyshev_step {N : Nat} (R0 R1 : Mat N N R)
    (hR0 : matMul R0 R0 = matId N) (hR1 : matMul R1 R1 = matId N) :
    let W := matNeg (matMul R0 R1)
    let Winv := matNeg (matMul R1 R0)
    matMul W Winv = matId N ∧
    matMul Winv W = matId N ∧
    matAdd W Winv = matSub (matNeg (matMul R0 R1)) (matMul R1 R0) ∧
    ∀ j : Nat, matPow W (j + 2) = matSub (matMul (matAdd W Winv) (matPow W (j + 1))) (matPow W j) := by
  intro W Winv
  have hWWi : matMul W Winv = matId N := by
    dsimp only [W, Winv]
    rw [matMul_neg_left_ab, matMul_neg_right_ab, matNeg_neg_ab,
        matMul_assoc, ← matMul_assoc R1 R1 R0, hR1, matMul_id_left, hR0]
  have hWiW : matMul Winv W = matId N := by
    dsimp only [W, Winv]
    rw [matMul_neg_left_ab, matMul_neg_right_ab, matNeg_neg_ab,
        matMul_assoc, ← matMul_assoc R0 R0 R1, hR0, matMul_id_left, hR1]
  have hSum : matAdd W Winv = matSub (matNeg (matMul R0 R1)) (matMul R1 R0) := by
    funext i j; simp only [W, Winv, matAdd, matSub, matNeg]; poly_ring_r
  refine ⟨hWWi, hWiW, hSum, fun j => ?_⟩
  rw [matMul_add_left, ← matPow_succ_left W (j + 1), matPow_succ_left W j,
      ← matMul_assoc Winv W (matPow W j), hWiW, matMul_id_left]
  funext i j; simp only [matAdd, matSub]; poly_ring_r

/-- **Dimension-Independent Algebraic Jordan–Szegedy Chebyshev Theorem (`szegedy_walk_projector_chebyshev`)**:
    For ANY two idempotent projectors `Π0^2 = Π0`, `Π1^2 = Π1` over ANY `CommRingOps R`
    (with zero spectral decomposition or division by 2), letting `R0 = 2 Π0 - I`, `R1 = 2 Π1 - I`,
    and `W = -R0 R1`, for every `j : Nat`:
    `Π0 · W^j · Π0 = Π0 · T_j(I - 2 Π0 Π1 Π0) · Π0`. -/
theorem szegedy_walk_projector_chebyshev {N : Nat} (Pi0 Pi1 : Mat N N R)
    (hPi0 : matMul Pi0 Pi0 = Pi0) (hPi1 : matMul Pi1 Pi1 = Pi1) :
    let R0 := matSub (matScale (natCast 2) Pi0) (matId N)
    let R1 := matSub (matScale (natCast 2) Pi1) (matId N)
    let W := matNeg (matMul R0 R1)
    let M0 := matSub (matId N) (matScale (natCast 2) (matMul (matMul Pi0 Pi1) Pi0))
    ∀ j : Nat, matMul (matMul Pi0 (matPow W j)) Pi0 = matMul (matMul Pi0 (matChebyshevT M0 j)) Pi0 := by
  intro R0 R1 W M0
  have hRefl : ∀ P : Mat N N R, matMul P P = P →
      matMul (matSub (matScale (natCast 2) P) (matId N))
        (matSub (matScale (natCast 2) P) (matId N)) = matId N := by
    intro P hP
    rw [matMul_sub_left, matMul_sub_right, matMul_sub_right,
        matMul_scale_left, matMul_scale_right, matScale_mul_bp, hP,
        matMul_id_left, matMul_id_right, matMul_id_right]
    funext i j; simp only [matSub, matScale, natCast_two_eq_one_add_one]; poly_ring_r
  have hR0 : matMul R0 R0 = matId N := hRefl Pi0 hPi0
  have hR1 : matMul R1 R1 = matId N := hRefl Pi1 hPi1
  have hStep := szegedy_walk_chebyshev_step R0 R1 hR0 hR1
  have hPi0R0 : matMul Pi0 R0 = Pi0 := by
    dsimp only [R0]
    rw [matMul_sub_right, matMul_scale_right, hPi0, matMul_id_right]
    funext i j; simp only [matSub, matScale, natCast_two_eq_one_add_one]; poly_ring_r
  have hIdAddR0 : matAdd (matId N) R0 = matScale (natCast 2) Pi0 := by
    funext i j; simp only [R0, matAdd, matSub, matScale]; poly_ring_r
  have hPi0M0 : matMul Pi0 M0 = matSub Pi0 (matScale (natCast 2) (matMul (matMul Pi0 Pi1) Pi0)) := by
    dsimp only [M0]
    rw [matMul_sub_right, matMul_id_right, matMul_scale_right,
        ← matMul_assoc Pi0 (matMul Pi0 Pi1) Pi0, ← matMul_assoc Pi0 Pi0 Pi1, hPi0]
  have hM0Pi0 : matMul M0 Pi0 = matSub Pi0 (matScale (natCast 2) (matMul (matMul Pi0 Pi1) Pi0)) := by
    dsimp only [M0]
    rw [matMul_sub_left, matMul_id_left, matMul_scale_left, matMul_assoc (matMul Pi0 Pi1) Pi0 Pi0, hPi0]
  have hCommM0 : matMul M0 Pi0 = matMul Pi0 M0 := by rw [hM0Pi0, hPi0M0]
  have hNegPi0R1Pi0 : matNeg (matMul (matMul Pi0 R1) Pi0) = matMul M0 Pi0 := by
    dsimp only [R1]
    rw [matMul_sub_right, matMul_sub_left, matMul_scale_right, matMul_scale_left,
        matMul_id_right, hPi0, hM0Pi0]
    funext i j; simp only [matNeg, matSub, matScale]; poly_ring_r
  have hPi0_WW : matMul Pi0 (matAdd W (matNeg (matMul R1 R0))) = matScale (natCast 2) (matMul M0 Pi0) := by
    have h1 : matMul Pi0 W = matNeg (matMul Pi0 R1) := by
      dsimp only [W]; rw [matMul_neg_right_ab, ← matMul_assoc, hPi0R0]
    rw [matMul_add_right, h1, matMul_neg_right_ab, ← matMul_assoc Pi0 R1 R0]
    have h2 : matAdd (matNeg (matMul Pi0 R1)) (matNeg (matMul (matMul Pi0 R1) R0)) =
        matNeg (matMul (matMul Pi0 R1) (matAdd (matId N) R0)) := by
      rw [matMul_add_right, matMul_id_right]
      funext i j; simp only [matAdd, matNeg]; poly_ring_r
    rw [h2, hIdAddR0, matMul_scale_right, ← hNegPi0R1Pi0]
    funext i j; simp only [matNeg, matScale]; poly_ring_r
  suffices hall : ∀ j : Nat,
      matMul (matMul Pi0 (matPow W j)) Pi0 = matMul (matMul Pi0 (matChebyshevT M0 j)) Pi0 ∧
      matMul (matMul Pi0 (matPow W (j + 1))) Pi0 = matMul (matMul Pi0 (matChebyshevT M0 (j + 1))) Pi0 from
    fun j => (hall j).1
  intro j
  induction j with
  | zero =>
      refine ⟨rfl, ?_⟩
      show matMul (matMul Pi0 (matMul (matId N) W)) Pi0 = matMul (matMul Pi0 M0) Pi0
      rw [matMul_id_left]
      have h1 : matMul Pi0 W = matNeg (matMul Pi0 R1) := by
        dsimp only [W]; rw [matMul_neg_right_ab, ← matMul_assoc, hPi0R0]
      rw [h1, matMul_neg_left_ab, hNegPi0R1Pi0, hCommM0]
      calc matMul Pi0 M0 = matMul (matMul Pi0 Pi0) M0 := by rw [hPi0]
        _ = matMul Pi0 (matMul Pi0 M0) := matMul_assoc _ _ _
        _ = matMul Pi0 (matMul M0 Pi0) := by rw [← hCommM0]
        _ = matMul (matMul Pi0 M0) Pi0 := (matMul_assoc _ _ _).symm
  | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have hrec := hStep.2.2.2 k
      show matMul (matMul Pi0 (matPow W (k + 2))) Pi0 = matMul (matMul Pi0 (matChebyshevT M0 (k + 2))) Pi0
      rw [hrec, matMul_sub_right, matMul_sub_left, ← matMul_assoc Pi0 _ (matPow W (k + 1)),
          hPi0_WW, matMul_scale_left, matMul_scale_left, matMul_assoc M0 Pi0 _,
          matMul_assoc M0 (matMul Pi0 (matPow W (k + 1))) Pi0, ih.2, ih.1,
          ← matMul_assoc M0 (matMul Pi0 (matChebyshevT M0 (k + 1))) Pi0,
          ← matMul_assoc M0 Pi0 (matChebyshevT M0 (k + 1)), hCommM0,
          matMul_assoc Pi0 M0 (matChebyshevT M0 (k + 1)),
          ← matMul_scale_left, ← matMul_scale_right, ← matMul_sub_left, ← matMul_sub_right]
      rfl

/-- **Block-Encoding Szegedy Walk Chebyshev Identity (`szegedy_walk_block_encoding_chebyshev`)**:
    When `U` is orthogonal (`U^T U = I`), `Pi0 = |0⟩⟨0| ⊗ I_D`, `Pi1 = U Pi0 U^T`, and
    `Pi0 U Pi0 = |0⟩⟨0| ⊗ Atilde`, the projected walk power satisfies
    `Pi0 W^j Pi0 = |0⟩⟨0| ⊗ T_j(I_D - 2 Atilde Atilde^T)` for ALL `j : Nat`. -/
theorem szegedy_walk_block_encoding_chebyshev {dA D : Nat} (hdA : 0 < dA)
    (U : Mat (dA * D) (dA * D) R) (Atilde : Mat D D R)
    (hUTU : matMul (transpose U) U = matId (dA * D))
    (hBlock : matMul (matMul (matKron (projKet (stdKet (⟨0, hdA⟩ : Fin dA))) (matId D)) U)
      (matKron (projKet (stdKet (⟨0, hdA⟩ : Fin dA))) (matId D)) =
      matKron (projKet (stdKet (⟨0, hdA⟩ : Fin dA))) Atilde) :
    let P0 : Mat dA dA R := projKet (stdKet (⟨0, hdA⟩ : Fin dA))
    let Pi0 := matKron P0 (matId D)
    let Pi1 := matMul (matMul U Pi0) (transpose U)
    let R0 := matSub (matScale (natCast 2) Pi0) (matId (dA * D))
    let R1 := matSub (matScale (natCast 2) Pi1) (matId (dA * D))
    let W := matNeg (matMul R0 R1)
    ∀ j : Nat,
      matMul (matMul Pi0 (matPow W j)) Pi0 =
        matKron P0 (matChebyshevT (matSub (matId D) (matScale (natCast 2) (matMul Atilde (transpose Atilde)))) j) := by
  intro P0 Pi0 Pi1 R0 R1 W j
  have hP0_sq : matMul P0 P0 = P0 := by
    funext i k; simp only [P0, matMul, projKet, outerKet, stdKet]
    rw [finSum_eq_single ⟨0, hdA⟩ (fun l hl => by simp [hl, mul_zero, zero_mul])]
    simp [mul_one, one_mul]
  have hP0_symm : transpose P0 = P0 := by
    funext i k; simp only [P0, transpose, projKet, outerKet]; exact mul_comm _ _
  have hPi0_sq : matMul Pi0 Pi0 = Pi0 := by
    dsimp only [Pi0]; rw [matKron_mul, hP0_sq, matMul_id_left]
  have hPi0_symm : transpose Pi0 = Pi0 := by
    dsimp only [Pi0]; rw [transpose_matKron, hP0_symm, transpose_matId]
  have hPi1_sq : matMul Pi1 Pi1 = Pi1 := by
    dsimp only [Pi1]
    calc matMul (matMul (matMul U Pi0) (transpose U)) (matMul (matMul U Pi0) (transpose U))
        = matMul (matMul U (matMul Pi0 (matMul (matMul (transpose U) U) Pi0))) (transpose U) := by
          simp only [matMul_assoc]
      _ = matMul (matMul U Pi0) (transpose U) := by rw [hUTU, matMul_id_left, hPi0_sq]
  have hPi0Pi1Pi0 : matMul (matMul Pi0 Pi1) Pi0 = matKron P0 (matMul Atilde (transpose Atilde)) := by
    have hTr : matMul (matMul Pi0 (transpose U)) Pi0 = matKron P0 (transpose Atilde) := by
      calc matMul (matMul Pi0 (transpose U)) Pi0
          = transpose (matMul (matMul Pi0 U) Pi0) := by
            rw [transpose_matMul, transpose_matMul, hPi0_symm, matMul_assoc]
        _ = transpose (matKron P0 Atilde) := by rw [hBlock]
        _ = matKron P0 (transpose Atilde) := by rw [transpose_matKron, hP0_symm]
    calc matMul (matMul Pi0 Pi1) Pi0
        = matMul (matMul (matMul Pi0 U) Pi0) (matMul (matMul Pi0 (transpose U)) Pi0) := by
          dsimp only [Pi1]
          calc matMul (matMul Pi0 (matMul (matMul U Pi0) (transpose U))) Pi0
              = matMul (matMul (matMul Pi0 U) (matMul Pi0 Pi0)) (matMul (transpose U) Pi0) := by
                rw [hPi0_sq]; simp only [matMul_assoc]
            _ = matMul (matMul (matMul Pi0 U) Pi0) (matMul (matMul Pi0 (transpose U)) Pi0) := by
                simp only [matMul_assoc]
      _ = matMul (matKron P0 Atilde) (matKron P0 (transpose Atilde)) := by rw [hBlock, hTr]
      _ = matKron P0 (matMul Atilde (transpose Atilde)) := by rw [matKron_mul, hP0_sq]
  rw [szegedy_walk_projector_chebyshev Pi0 Pi1 hPi0_sq hPi1_sq j, hPi0Pi1Pi0]
  let B := matMul Atilde (transpose Atilde)
  let M0 := matSub (matId (dA * D)) (matScale (natCast 2) (matKron P0 B))
  let MD := matSub (matId D) (matScale (natCast 2) B)
  have hM0_act : ∀ Y : Mat D D R,
      matMul M0 (matKron P0 Y) = matKron P0 (matMul MD Y) := by
    intro Y
    dsimp only [M0, MD]
    rw [matMul_sub_left, matMul_id_left, matMul_scale_left, matKron_mul, hP0_sq,
        matMul_sub_left, matMul_id_left, matMul_scale_left, ← matKron_scale_right]
    apply mat_prod_ext; intro i t1 k t2
    simp only [matSub, matKron_encodePair]; exact (mul_sub _ _ _).symm
  have hPi0_comm_M0 : matMul Pi0 M0 = matMul M0 Pi0 := by
    dsimp only [Pi0, M0]
    rw [matMul_sub_right, matMul_sub_left, matMul_id_right, matMul_id_left,
        matMul_scale_right, matMul_scale_left, matKron_mul, matKron_mul,
        hP0_sq, matMul_id_left, matMul_id_right]
  suffices hpair : ∀ k : Nat,
      matMul (matMul Pi0 (matChebyshevT M0 k)) Pi0 = matKron P0 (matChebyshevT MD k) ∧
      matMul (matMul Pi0 (matChebyshevT M0 (k + 1))) Pi0 = matKron P0 (matChebyshevT MD (k + 1)) from
    (hpair j).1
  intro k
  induction k with
  | zero =>
      refine ⟨?_, ?_⟩
      · show matMul (matMul Pi0 (matId (dA * D))) Pi0 = matKron P0 (matId D)
        rw [matMul_id_right, hPi0_sq]
      · show matMul (matMul Pi0 M0) Pi0 = matKron P0 MD
        rw [matMul_assoc, hM0_act (matId D), matMul_id_right, matKron_mul, hP0_sq, matMul_id_left]
  | succ m ihm =>
      refine ⟨ihm.2, ?_⟩
      show matMul (matMul Pi0 (matSub (matScale (natCast 2) (matMul M0 (matChebyshevT M0 (m + 1))))
          (matChebyshevT M0 m))) Pi0 =
        matKron P0 (matSub (matScale (natCast 2) (matMul MD (matChebyshevT MD (m + 1))))
          (matChebyshevT MD m))
      rw [matMul_sub_right, matMul_sub_left, matMul_scale_right, matMul_scale_left,
          ← matMul_assoc Pi0 M0 _, hPi0_comm_M0, matMul_assoc M0 Pi0 _,
          matMul_assoc M0 (matMul Pi0 (matChebyshevT M0 (m + 1))) Pi0,
          ihm.2, ihm.1, hM0_act, ← matKron_scale_right]
      apply mat_prod_ext; intro i t1 l t2
      simp only [matSub, matKron_encodePair]; exact (mul_sub _ _ _).symm

/-- Constructive binomial coefficient `binom n k = C(n, k)`. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

private theorem binom_zero_right (n : Nat) : binom n 0 = 1 := by cases n <;> rfl

private theorem binom_eq_zero_of_lt : ∀ {n k : Nat}, n < k → binom n k = 0
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, k + 1, h => by
      simp only [binom, binom_eq_zero_of_lt (by omega : n < k),
        binom_eq_zero_of_lt (by omega : n < k + 1)]

private theorem binom_self : ∀ n : Nat, binom n n = 1
  | 0 => rfl
  | n + 1 => by simp only [binom, binom_self n, binom_eq_zero_of_lt (Nat.lt_succ_self n)]

private theorem binom_one_right : ∀ n : Nat, binom n 1 = n
  | 0 => rfl
  | n + 1 => by simp only [binom, binom_zero_right, binom_one_right n]; omega

private theorem binom_symm : ∀ {n k : Nat}, k ≤ n → binom n (n - k) = binom n k
  | 0, 0, _ => rfl
  | 0, _ + 1, h => absurd h (Nat.not_succ_le_zero _)
  | n + 1, 0, _ => by simp [binom_zero_right, binom_self]
  | n + 1, k + 1, h => by
      by_cases hk : k = n
      · subst hk; simp [binom_zero_right, binom_self]
      · have hle : k + 1 ≤ n := by omega
        have hsub : n + 1 - (k + 1) = (n - (k + 1)) + 1 := by omega
        rw [hsub, binom, binom, binom_symm hle,
            show n - (k + 1) + 1 = n - k by omega, binom_symm (by omega : k ≤ n), Nat.add_comm]

/-- Absolute distance `|a - b|` in `Nat`. -/
def distNat (a b : Nat) : Nat := if a ≤ b then b - a else a - b

/-- Cleared binomial–Chebyshev coefficient `(2 - δ_{j, 0}) · binom(2k, k - j)`. -/
def binomChebCoeff (k j : Nat) : Nat :=
  (if j = 0 then 1 else 2) * binom (2 * k) (k - j)

private theorem two_one_add_mul_chebyshevT (x : R) (k i : Nat) :
    natCast 2 * (1 + x) * chebyshevT x (distNat i k) =
      chebyshevT x (distNat i (k + 1)) +
      natCast 2 * chebyshevT x (distNat (i + 1) (k + 1)) +
      chebyshevT x (distNat (i + 2) (k + 1)) := by
  have hmid : distNat (i + 1) (k + 1) = distNat i k := by
    unfold distNat; by_cases h : i ≤ k <;> simp [h] <;> omega
  rw [hmid]
  by_cases hlt : i < k
  · have d1 : distNat i k = (k - i - 1) + 1 := by unfold distNat; simp [show i ≤ k by omega]; omega
    have d2 : distNat i (k + 1) = (k - i - 1) + 2 := by unfold distNat; simp [show i ≤ k + 1 by omega]; omega
    have d3 : distNat (i + 2) (k + 1) = k - i - 1 := by
      unfold distNat; by_cases h2 : i + 2 ≤ k + 1 <;> simp [h2] <;> omega
    rw [d1, d2, d3, chebyshevT, natCast_two_eq_one_add_one]; poly_ring_r
  · by_cases heq : i = k
    · subst heq
      have d0 : distNat i i = 0 := by unfold distNat; simp
      have d1 : distNat i (i + 1) = 1 := by unfold distNat; simp
      have d2 : distNat (i + 2) (i + 1) = 1 := by unfold distNat; simp
      rw [d0, d1, d2]; unfold chebyshevT; rw [natCast_two_eq_one_add_one]; poly_ring_r
    · have hgt : k < i := by omega
      have d1 : distNat i k = (i - k - 1) + 1 := by
        unfold distNat; simp [show ¬ (i ≤ k) by omega]; omega
      have d2 : distNat i (k + 1) = i - k - 1 := by
        unfold distNat; by_cases h2 : i ≤ k + 1 <;> simp [h2] <;> omega
      have d3 : distNat (i + 2) (k + 1) = (i - k - 1) + 2 := by
        unfold distNat; simp [show ¬ (i + 2 ≤ k + 1) by omega]; omega
      rw [d1, d2, d3, chebyshevT, natCast_two_eq_one_add_one]; poly_ring_r

private theorem binom_two_succ (n m : Nat) :
    binom (n + 2) (m + 2) = binom n (m + 2) + 2 * binom n (m + 1) + binom n m := by
  change binom (n + 1 + 1) (m + 1 + 1) = binom n (m + 1 + 1) + 2 * binom n (m + 1) + binom n m
  simp only [binom]; omega

private theorem finSum_val_cast {a b : Nat} (h : a = b) (g : Nat → R) :
    finSum (fun i : Fin a => g i.val) = finSum (fun i : Fin b => g i.val) := by
  subst h; rfl

private theorem symmetric_binomial_chebyshev (x : R) :
    ∀ k : Nat,
      ringPow (natCast 2 * (1 + x)) k =
        finSum (fun i : Fin (2 * k + 1) =>
          natCast (binom (2 * k) i.val) * chebyshevT x (distNat i.val k))
  | 0 => by
      simp only [ringPow, finSum, Fin.last_zero, Nat.mul_zero, Fin.val_zero, binom_zero_right,
        distNat, Nat.le_refl, ↓reduceIte, Nat.sub_self, chebyshevT, natCast_one, mul_one, zero_add]
  | k + 1 => by
      rw [ringPow_succ, mul_comm, symmetric_binomial_chebyshev x k, ← finSum_mul_left]
      have hStep : finSum (fun i : Fin (2 * k + 1) =>
          natCast 2 * (1 + x) * (natCast (binom (2 * k) i.val) * chebyshevT x (distNat i.val k))) =
          finSum (fun i : Fin (2 * k + 1) =>
            natCast (binom (2 * k) i.val) * chebyshevT x (distNat i.val (k + 1))) +
          finSum (fun i : Fin (2 * k + 1) =>
            natCast (2 * binom (2 * k) i.val) * chebyshevT x (distNat (i.val + 1) (k + 1))) +
          finSum (fun i : Fin (2 * k + 1) =>
            natCast (binom (2 * k) i.val) * chebyshevT x (distNat (i.val + 2) (k + 1))) := by
        rw [← finSum_add, ← finSum_add]
        refine finSum_congr (fun i => ?_)
        have hmul := congrArg (fun z => natCast (binom (2 * k) i.val) * z)
          (two_one_add_mul_chebyshevT x k i.val)
        rw [natCast_mul]
        calc natCast 2 * (1 + x) * (natCast (binom (2 * k) i.val) * chebyshevT x (distNat i.val k))
            = natCast (binom (2 * k) i.val) *
                (natCast 2 * (1 + x) * chebyshevT x (distNat i.val k)) := by poly_ring_r
          _ = natCast (binom (2 * k) i.val) *
                (chebyshevT x (distNat i.val (k + 1)) +
                 natCast 2 * chebyshevT x (distNat (i.val + 1) (k + 1)) +
                 chebyshevT x (distNat (i.val + 2) (k + 1))) := hmul
          _ = _ := by poly_ring_r
      rw [hStep]
      have hdim : 2 * (k + 1) + 1 = (2 * k + 1 + 1) + 1 := by omega
      have hpad0 : finSum (fun i : Fin (2 * k + 1) =>
          natCast (binom (2 * k) i.val) * chebyshevT x (distNat i.val (k + 1))) =
          finSum (fun j : Fin (2 * (k + 1) + 1) =>
            natCast (binom (2 * k) j.val) * chebyshevT x (distNat j.val (k + 1))) := by
        rw [finSum_val_cast hdim (fun m => natCast (binom (2 * k) m) * chebyshevT x (distNat m (k + 1)))]
        simp only [finSum, Fin.val_castSucc, Fin.val_last,
          binom_eq_zero_of_lt (by omega : 2 * k < 2 * k + 1),
          binom_eq_zero_of_lt (by omega : 2 * k < 2 * k + 1 + 1),
          natCast_zero, zero_mul, add_zero]
      have hpad1 : finSum (fun i : Fin (2 * k + 1) =>
          natCast (2 * binom (2 * k) i.val) * chebyshevT x (distNat (i.val + 1) (k + 1))) =
          finSum (fun j : Fin (2 * (k + 1) + 1) =>
            (if j.val = 0 then (0 : R) else natCast (2 * binom (2 * k) (j.val - 1))) *
              chebyshevT x (distNat j.val (k + 1))) := by
        rw [finSum_val_cast hdim (fun m =>
          (if m = 0 then (0 : R) else natCast (2 * binom (2 * k) (m - 1))) *
            chebyshevT x (distNat m (k + 1)))]
        have hlast : (if (Fin.last (2 * k + 1 + 1)).val = 0 then (0 : R)
            else natCast (2 * binom (2 * k) ((Fin.last (2 * k + 1 + 1)).val - 1))) *
            chebyshevT x (distNat (Fin.last (2 * k + 1 + 1)).val (k + 1)) = 0 := by
          simp only [Fin.val_last, show 2 * k + 1 + 1 ≠ 0 by omega, ↓reduceIte,
            show 2 * k + 1 + 1 - 1 = 2 * k + 1 by omega,
            binom_eq_zero_of_lt (by omega : 2 * k < 2 * k + 1), Nat.mul_zero, natCast_zero, zero_mul]
        have hstep1 : finSum (fun j : Fin ((2 * k + 1 + 1) + 1) =>
            (if j.val = 0 then (0 : R) else natCast (2 * binom (2 * k) (j.val - 1))) *
              chebyshevT x (distNat j.val (k + 1))) =
            finSum (fun j : Fin (2 * k + 1 + 1) =>
              (if j.val = 0 then (0 : R) else natCast (2 * binom (2 * k) (j.val - 1))) *
                chebyshevT x (distNat j.val (k + 1))) := by
          show finSum (fun j : Fin (2 * k + 1 + 1) => _) + _ = _
          dsimp only
          rw [hlast, add_zero]; rfl
        rw [hstep1]
        conv =>
          rhs
          rw [finSum_succ]
          simp only [Fin.val_zero, ↓reduceIte, zero_mul, zero_add]
        refine finSum_congr (fun i => ?_)
        simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hpad2 : finSum (fun i : Fin (2 * k + 1) =>
          natCast (binom (2 * k) i.val) * chebyshevT x (distNat (i.val + 2) (k + 1))) =
          finSum (fun j : Fin (2 * (k + 1) + 1) =>
            (if j.val < 2 then (0 : R) else natCast (binom (2 * k) (j.val - 2))) *
              chebyshevT x (distNat j.val (k + 1))) := by
        rw [finSum_val_cast hdim (fun m =>
          (if m < 2 then (0 : R) else natCast (binom (2 * k) (m - 2))) *
            chebyshevT x (distNat m (k + 1)))]
        conv =>
          rhs
          rw [finSum_succ, finSum_succ]
          simp only [Fin.val_zero, Fin.val_succ, show (0 : Nat) < 2 by decide,
            show (0 + 1 : Nat) < 2 by decide, ↓reduceIte, zero_mul, zero_add]
        refine finSum_congr (fun i => ?_)
        simp only [show ¬ (i.val + 1 + 1 < 2) by omega, ↓reduceIte,
          show i.val + 1 + 1 - 2 = i.val by omega, show i.val + 1 + 1 = i.val + 2 by omega]
      rw [hpad0, hpad1, hpad2, ← finSum_add, ← finSum_add]
      refine finSum_congr (fun j => ?_)
      rw [← right_distrib, ← right_distrib]
      congr 1
      match hj : j.val with
      | 0 =>
          simp only [↓reduceIte, show (0 : Nat) < 2 by decide, binom_zero_right, add_zero]
      | 1 =>
          simp only [show (1 : Nat) ≠ 0 by decide, show (1 : Nat) < 2 by decide, ↓reduceIte,
            add_zero, show (1 : Nat) - 1 = 0 by rfl, binom_zero_right, Nat.mul_one,
            binom_one_right, show 2 * (k + 1) = 2 * k + 2 by omega, ← natCast_add]
      | m + 2 =>
          simp only [show m + 2 ≠ 0 by omega, show ¬ (m + 2 < 2) by omega, ↓reduceIte,
            show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega,
            show 2 * (k + 1) = 2 * k + 2 by omega, binom_two_succ, natCast_add]

/-- **Exact Binomial–Chebyshev Expansion (`binomial_chebyshev_expansion`, Theorem A4 Core)**:
    Over ANY `CommRingOps R`,
    `2^k (1 + x)^k = ∑_{j = 0}^k (2 - δ_{j, 0}) · binom(2k, k - j) · T_j(x)` for every `k : Nat`. -/
theorem binomial_chebyshev_expansion (x : R) (k : Nat) :
    ringPow (natCast 2 * (1 + x)) k =
      finSum (fun j : Fin (k + 1) => natCast (binomChebCoeff k j.val) * chebyshevT x j.val) := by
  rw [symmetric_binomial_chebyshev x k]
  let f : Nat → R := fun i => natCast (binom (2 * k) i) * chebyshevT x (distNat i k)
  change finSum (fun i : Fin (2 * k + 1) => f i.val) = _
  have hsplit : finSum (fun i : Fin (2 * k + 1) => f i.val) =
      finSum (fun i : Fin (k + 1) => f i.val) + finSum (fun j : Fin k => f (k + 1 + j.val)) := by
    rw [finSum_val_cast (by omega : 2 * k + 1 = (k + 1) + k) f, finSum_split]
    rfl
  rw [hsplit]
  let revP : Perm (k + 1) :=
    ⟨fun i => ⟨k - i.val, by omega⟩, fun i => ⟨k - i.val, by omega⟩,
     fun i => by ext; dsimp; have := i.isLt; omega,
     fun i => by ext; dsimp; have := i.isLt; omega⟩
  rw [← finSum_perm revP (fun i : Fin (k + 1) => f i.val)]
  rw [finSum_succ (fun j : Fin (k + 1) => f (revP.toFun j).val)]
  rw [finSum_succ (fun j : Fin (k + 1) => natCast (binomChebCoeff k j.val) * chebyshevT x j.val)]
  rw [add_assoc]
  congr 1
  · simp only [f, revP, Fin.val_zero, Nat.sub_zero, distNat, Nat.le_refl, ↓reduceIte,
      Nat.sub_self, binomChebCoeff, Nat.one_mul]
  · rw [← finSum_add]
    refine finSum_congr (fun j => ?_)
    have hj_lt : j.val < k := j.isLt
    have h1 : (revP.toFun j.succ).val = k - (j.val + 1) := rfl
    have hd1 : distNat (k - (j.val + 1)) k = j.val + 1 := by
      unfold distNat; simp [show k - (j.val + 1) ≤ k by omega]; omega
    have hd2 : distNat (k + 1 + j.val) k = j.val + 1 := by
      unfold distNat; simp [show ¬ (k + 1 + j.val ≤ k) by omega]; omega
    have hsymm : binom (2 * k) (k + 1 + j.val) = binom (2 * k) (k - (j.val + 1)) := by
      have hle : k - (j.val + 1) ≤ 2 * k := by omega
      have hsub : 2 * k - (k - (j.val + 1)) = k + 1 + j.val := by omega
      rw [← hsub, binom_symm hle]
    simp only [f, h1, hd1, hd2, hsymm, binomChebCoeff, Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte,
      natCast_mul, natCast_two_eq_one_add_one]
    poly_ring_r

end SzegedyChebyshevWalk

/-! #### Section 3D: General `matDet_mul`, Determinant-Center Commutator Identity, & `SU(2)` Center-Collapse (`Theorem B4`) -/

section DeterminantCenterCollapse

open CommRingOps

variable {R : Type} [CommRingOps R]

/-- Replace row `r` of `A : Mat n n R` by `v : Fin n → R`. -/
def setRow {n : Nat} (A : Mat n n R) (r : Fin n) (v : Fin n → R) : Mat n n R :=
  fun i j => if i = r then v j else A i j

/-- Swap rows `r1` and `r2` of `A : Mat n n R`. -/
def swapRows {n : Nat} (A : Mat n n R) (r1 r2 : Fin n) : Mat n n R :=
  fun i => A (swapFin r1 r2 i)

/-- Move row `j` of `A : Mat (n + 1) (n + 1) R` to row `0`, shifting rows `0..j-1` down by one. -/
def moveRowTop {n : Nat} (A : Mat (n + 1) (n + 1) R) (j : Fin (n + 1)) : Mat (n + 1) (n + 1) R :=
  Fin.cases (A j) (fun r => A (skipIdx j r))

/-- Embed an `n × n` matrix `C` into an `(n + 1) × (n + 1)` matrix with row `0` = `e_k` and column `k`
    zeroed below row `0`. -/
def embedMinor {n : Nat} (k : Fin (n + 1)) (C : Mat n n R) : Mat (n + 1) (n + 1) R :=
  Fin.cases (stdKet k) (fun i j =>
    if hj : j.val < k.val then C i ⟨j.val, by have := k.isLt; omega⟩
    else if hjk : j = k then 0
    else C i ⟨j.val - 1, by have := j.isLt; have : j.val ≠ k.val := fun e => hjk (Fin.ext e); omega⟩)

/-- Alternating row-multilinear functional on `Mat n n R`. -/
structure AltMultilinearRow (n : Nat) (R : Type) [CommRingOps R] where
  toFun : Mat n n R → R
  row_add : ∀ (A : Mat n n R) (r : Fin n) (u v : Fin n → R),
    toFun (setRow A r (fun j => u j + v j)) = toFun (setRow A r u) + toFun (setRow A r v)
  row_scale : ∀ (A : Mat n n R) (r : Fin n) (c : R) (u : Fin n → R),
    toFun (setRow A r (fun j => c * u j)) = c * toFun (setRow A r u)
  row_alt : ∀ (A : Mat n n R) {r1 r2 : Fin n}, r1 ≠ r2 → A r1 = A r2 → toFun A = 0

omit [CommRingOps R] in
private theorem setRow_self {n : Nat} (A : Mat n n R) (r : Fin n) : setRow A r (A r) = A := by
  funext i j; unfold setRow; by_cases h : i = r <;> simp [h]

omit [CommRingOps R] in
private theorem setRow_setRow {n : Nat} (A : Mat n n R) (r : Fin n) (u v : Fin n → R) :
    setRow (setRow A r u) r v = setRow A r v := by
  funext i j; unfold setRow; by_cases h : i = r <;> simp [h]

omit [CommRingOps R] in
private theorem setRow_comm {n : Nat} (A : Mat n n R) {r1 r2 : Fin n} (hne : r1 ≠ r2)
    (u v : Fin n → R) :
    setRow (setRow A r1 u) r2 v = setRow (setRow A r2 v) r1 u := by
  funext i j; unfold setRow
  by_cases h2 : i = r2
  · subst h2; simp [hne.symm]
  · by_cases h1 : i = r1
    · subst h1; simp [hne]
    · simp [h1, h2]

private theorem AltMultilinearRow.row_zero {n : Nat} (F : AltMultilinearRow n R)
    (A : Mat n n R) (r : Fin n) :
    F.toFun (setRow A r (fun _ => 0)) = 0 := by
  have h := F.row_scale A r 0 (fun _ => 0)
  simp only [zero_mul] at h
  exact h

private theorem AltMultilinearRow.row_finSum {n : Nat} (F : AltMultilinearRow n R)
    (A : Mat n n R) (r : Fin n) :
    ∀ {m : Nat} (w : Fin m → R) (u : Fin m → Fin n → R),
      F.toFun (setRow A r (fun j => finSum (fun k => w k * u k j))) =
        finSum (fun k => w k * F.toFun (setRow A r (u k)))
  | 0, _, _ => by simp only [finSum]; exact F.row_zero A r
  | m + 1, w, u => by
      simp only [finSum]
      rw [F.row_add, F.row_finSum A r (fun k => w k.castSucc) (fun k => u k.castSucc), F.row_scale]

private theorem AltMultilinearRow.row_add_mul_other {n : Nat} (F : AltMultilinearRow n R)
    (A : Mat n n R) {r1 r2 : Fin n} (hne : r1 ≠ r2) (c : R) :
    F.toFun (setRow A r2 (fun j => A r2 j + c * A r1 j)) = F.toFun A := by
  rw [F.row_add, setRow_self, F.row_scale]
  have h0 : F.toFun (setRow A r2 (A r1)) = 0 := by
    apply F.row_alt _ hne
    funext j; simp [setRow, hne]
  rw [h0, mul_zero, add_zero]

private theorem AltMultilinearRow.row_swap {n : Nat} (F : AltMultilinearRow n R)
    (A : Mat n n R) {r1 r2 : Fin n} (hne : r1 ≠ r2) :
    F.toFun (swapRows A r1 r2) = -F.toFun A := by
  let u := A r1; let v := A r2
  have h0 : F.toFun (setRow (setRow A r1 (fun j => u j + v j)) r2 (fun j => u j + v j)) = 0 := by
    apply F.row_alt _ hne
    funext j; simp [setRow, hne]
  rw [F.row_add, setRow_comm _ hne, F.row_add, setRow_comm _ hne, F.row_add] at h0
  have huu : F.toFun (setRow (setRow A r2 u) r1 u) = 0 := by
    apply F.row_alt _ hne; funext j; simp [setRow]
  have hvv : F.toFun (setRow (setRow A r2 v) r1 v) = 0 := by
    apply F.row_alt _ hne; funext j; simp [setRow]
  have hA : setRow (setRow A r2 v) r1 u = A := by
    dsimp [u, v]; rw [setRow_self, setRow_self]
  have hSwap : setRow (setRow A r2 u) r1 v = swapRows A r1 r2 := by
    funext i j; unfold setRow swapRows swapFin
    by_cases h1 : i = r1
    · subst h1; simp [v]
    · by_cases h2 : i = r2
      · subst h2; simp [h1, u]
      · simp [h1, h2]
  rw [huu, hvv, hA, hSwap, zero_add, add_zero] at h0
  exact eq_neg_of_add_eq_zero h0

private theorem AltMultilinearRow.moveRowTop_eq {n : Nat} (F : AltMultilinearRow (n + 1) R)
    (A : Mat (n + 1) (n + 1) R) (j : Fin (n + 1)) :
    F.toFun (moveRowTop A j) = altSign j.val * F.toFun A := by
  suffices h : ∀ (k : Nat) (hk : k < n + 1) (M : Mat (n + 1) (n + 1) R),
      F.toFun (moveRowTop M ⟨k, hk⟩) = altSign k * F.toFun M from h j.val j.isLt A
  intro k
  induction k with
  | zero =>
      intro hk M
      have h0 : moveRowTop M ⟨0, hk⟩ = M := by
        funext i c; refine Fin.cases rfl (fun r => ?_) i
        simp only [moveRowTop, Fin.cases_succ, skipIdx, Nat.not_lt_zero, ↓reduceIte]; rfl
      rw [h0]; show F.toFun M = 1 * F.toFun M; exact (one_mul _).symm
  | succ k ih =>
      intro hk M
      have hk' : k < n + 1 := by omega
      let r1 : Fin (n + 1) := ⟨k, hk'⟩
      let r2 : Fin (n + 1) := ⟨k + 1, hk⟩
      have hne : r1 ≠ r2 := fun e => by have := congrArg Fin.val e; dsimp [r1, r2] at this; omega
      have hmat : moveRowTop M r2 = moveRowTop (swapRows M r1 r2) r1 := by
        funext i c
        refine Fin.cases ?_ (fun r => ?_) i
        · simp [moveRowTop, swapRows, swapFin, r1, r2]
        · simp only [moveRowTop, Fin.cases_succ, swapRows]
          congr 1; apply Fin.ext
          unfold swapFin skipIdx
          by_cases hlt : r.val < k
          · have h1 : r.val < k + 1 := by omega
            have hne1 : (⟨r.val, by omega⟩ : Fin (n + 1)) ≠ ⟨k, hk'⟩ := fun e => by
              have := congrArg Fin.val e; dsimp at this; omega
            have hne2 : (⟨r.val, by omega⟩ : Fin (n + 1)) ≠ ⟨k + 1, hk⟩ := fun e => by
              have := congrArg Fin.val e; dsimp at this; omega
            simp only [r1, r2, hlt, h1, hne1, hne2, ↓reduceIte]
          · by_cases heq : r.val = k
            · have h1 : r.val < k + 1 := by omega
              have hne1 : (⟨k + 1, hk⟩ : Fin (n + 1)) ≠ ⟨k, hk'⟩ := hne.symm
              have heq2 : (⟨r.val + 1, by omega⟩ : Fin (n + 1)) = ⟨k + 1, hk⟩ := by
                ext; dsimp; omega
              simp only [r1, r2, hlt, h1, heq2, hne1, ↓reduceIte]; exact heq
            · have h1 : ¬ (r.val < k + 1) := by omega
              have hne1 : (⟨r.val + 1, by omega⟩ : Fin (n + 1)) ≠ ⟨k, hk'⟩ := fun e => by
                have := congrArg Fin.val e; dsimp at this; omega
              have hne2 : (⟨r.val + 1, by omega⟩ : Fin (n + 1)) ≠ ⟨k + 1, hk⟩ := fun e => by
                have := congrArg Fin.val e; dsimp at this; omega
              simp only [r1, r2, hlt, h1, hne1, hne2, ↓reduceIte]
      rw [hmat, ih hk' (swapRows M r1 r2), F.row_swap M hne, altSign_add k 1]
      change altSign k * -(F.toFun M) = altSign k * (-1) * F.toFun M
      poly_ring_r

private theorem embedMinor_eraseRowCol {n : Nat} (A : Mat (n + 1) (n + 1) R) (k : Fin (n + 1)) :
    embedMinor k (eraseRowCol A 0 k) =
      fun i j => if i = 0 then stdKet k j else if j = k then 0 else A i j := by
  funext i j
  refine Fin.cases ?_ (fun i' => ?_) i
  · simp [embedMinor]
  · simp only [embedMinor, Fin.cases_succ, eraseRowCol, skipIdx_zero, Fin.succ_ne_zero, ↓reduceIte]
    by_cases hj : j.val < k.val
    · have hne : j ≠ k := fun e => by subst e; exact Nat.lt_irrefl _ hj
      simp only [hj, hne, ↓reduceDIte, ↓reduceIte, skipIdx]
    · by_cases hjk : j = k
      · subst hjk; simp [hj]
      · have hgt : ¬ (j.val - 1 < k.val) := by
          have : j.val ≠ k.val := fun e => hjk (Fin.ext e); omega
        simp only [hj, hjk, ↓reduceDIte, ↓reduceIte, skipIdx, hgt]
        congr 1; ext; dsimp; have : j.val ≠ k.val := fun e => hjk (Fin.ext e); omega

private theorem embedMinor_matId {n : Nat} (k : Fin (n + 1)) :
    embedMinor k (matId n (R := R)) = moveRowTop (matId (n + 1)) k := by
  funext i j
  refine Fin.cases ?_ (fun i' => ?_) i
  · simp only [embedMinor, moveRowTop, Fin.cases_zero, stdKet, matId]
    by_cases h : j = k
    · subst h; simp
    · simp [h, Ne.symm h]
  · simp only [embedMinor, moveRowTop, Fin.cases_succ, matId, skipIdx]
    by_cases hj : j.val < k.val
    · simp only [hj, ↓reduceDIte]
      by_cases hi : i'.val < k.val
      · simp only [hi, ↓reduceIte]
        by_cases heq : i'.val = j.val
        · simp [show i' = ⟨j.val, by have := k.isLt; omega⟩ by ext; exact heq]
        · simp [show i' ≠ ⟨j.val, by have := k.isLt; omega⟩ from fun e => heq (congrArg Fin.val e),
                show (⟨i'.val, by have := i'.isLt; omega⟩ : Fin (n + 1)) ≠ j from fun e => heq (congrArg Fin.val e)]
      · simp only [hi, ↓reduceIte]
        simp [show i' ≠ ⟨j.val, by have := k.isLt; omega⟩ from fun e => by
                have := congrArg Fin.val e; dsimp at this; omega,
              show (⟨i'.val + 1, by have := i'.isLt; omega⟩ : Fin (n + 1)) ≠ j from fun e => by
                have := congrArg Fin.val e; dsimp at this; omega]
    · by_cases hjk : j = k
      · subst hjk
        simp only [hj, ↓reduceDIte]
        by_cases hi : i'.val < j.val
        · simp only [hi, ↓reduceIte]
          simp [show (⟨i'.val, by have := i'.isLt; omega⟩ : Fin (n + 1)) ≠ j from fun e => by
            have := congrArg Fin.val e; dsimp at this; omega]
        · simp only [hi, ↓reduceIte]
          simp [show (⟨i'.val + 1, by have := i'.isLt; omega⟩ : Fin (n + 1)) ≠ j from fun e => by
            have := congrArg Fin.val e; dsimp at this; omega]
      · simp only [hj, hjk, ↓reduceDIte]
        have hgt : k.val < j.val := by have : j.val ≠ k.val := fun e => hjk (Fin.ext e); omega
        by_cases hi : i'.val < k.val
        · simp only [hi, ↓reduceIte]
          simp [show i' ≠ ⟨j.val - 1, by have := j.isLt; omega⟩ from fun e => by
                  have := congrArg Fin.val e; dsimp at this; omega,
                show (⟨i'.val, by have := i'.isLt; omega⟩ : Fin (n + 1)) ≠ j from fun e => by
                  have := congrArg Fin.val e; dsimp at this; omega]
        · simp only [hi, ↓reduceIte]
          by_cases heq : i'.val + 1 = j.val
          · have h1 : i' = ⟨j.val - 1, by have := j.isLt; omega⟩ := by ext; dsimp; omega
            have h2 : (⟨i'.val + 1, by have := i'.isLt; omega⟩ : Fin (n + 1)) = j := by ext; exact heq
            rw [h2, h1]; simp
          · simp [show i' ≠ ⟨j.val - 1, by have := j.isLt; omega⟩ from fun e => by
                    have := congrArg Fin.val e; dsimp at this; omega,
                  show (⟨i'.val + 1, by have := i'.isLt; omega⟩ : Fin (n + 1)) ≠ j from fun e => by
                    have := congrArg Fin.val e; dsimp at this; omega]

private theorem embedMinor_setRow {n : Nat} (k : Fin (n + 1)) (C : Mat n n R)
    (r : Fin n) (v : Fin n → R) :
    embedMinor k (setRow C r v) =
      setRow (embedMinor k C) r.succ (fun j =>
        if hj : j.val < k.val then v ⟨j.val, by have := k.isLt; omega⟩
        else if hjk : j = k then 0
        else v ⟨j.val - 1, by have := j.isLt; have : j.val ≠ k.val := fun e => hjk (Fin.ext e); omega⟩) := by
  funext i j
  refine Fin.cases ?_ (fun i' => ?_) i
  · simp [embedMinor, setRow, (Fin.succ_ne_zero r).symm]
  · simp only [embedMinor, Fin.cases_succ, setRow, Fin.succ_inj]
    by_cases hi : i' = r
    · subst hi; simp
    · simp only [hi, ↓reduceIte]

private theorem clear_col_below_row0 {n : Nat} (F : AltMultilinearRow (n + 1) R)
    (A : Mat (n + 1) (n + 1) R) (k : Fin (n + 1)) :
    F.toFun (setRow A 0 (stdKet k)) = F.toFun (embedMinor k (eraseRowCol A 0 k)) := by
  let clearM (m : Nat) : Mat (n + 1) (n + 1) R :=
    fun i j => if i = 0 then stdKet k j else if i.val ≤ m ∧ j = k then 0 else A i j
  have hstep : ∀ m : Nat, m ≤ n → F.toFun (clearM m) = F.toFun (clearM 0) := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
        intro hm
        let r : Fin (n + 1) := ⟨m + 1, by omega⟩
        have hne : (0 : Fin (n + 1)) ≠ r := fun e => by
          have := congrArg Fin.val e; dsimp [r] at this; omega
        have heq : clearM (m + 1) =
            setRow (clearM m) r (fun j => clearM m r j + (-(A r k)) * clearM m 0 j) := by
          funext i j
          by_cases hir : i = r
          · subst hir
            simp only [clearM, setRow, hne.symm, ↓reduceIte, show (r : Fin (n + 1)).val ≤ m + 1 by dsimp [r]; omega,
              show ¬ (r : Fin (n + 1)).val ≤ m by dsimp [r]; omega, false_and, true_and, stdKet]
            by_cases hjk : j = k
            · subst hjk; simp only [↓reduceIte, mul_one]; exact (add_neg _).symm
            · simp only [hjk, ↓reduceIte, mul_zero, add_zero]
          · simp only [clearM, setRow, hir, ↓reduceIte]
            by_cases hi0 : i = 0
            · subst hi0; simp
            · simp only [hi0, ↓reduceIte]
              have hne_val : i.val ≠ m + 1 := fun e => hir (Fin.ext e)
              by_cases hle : i.val ≤ m
              · simp [hle, show i.val ≤ m + 1 by omega]
              · simp [hle, show ¬ (i.val ≤ m + 1) by omega]
        rw [heq, F.row_add_mul_other (clearM m) hne (-(A r k)), ih (by omega)]
  have h0 : clearM 0 = setRow A 0 (stdKet k) := by
    funext i j; simp only [clearM, setRow]
    by_cases hi : i = 0
    · subst hi; simp
    · have : ¬ i.val ≤ 0 := by have : i.val ≠ 0 := fun e => hi (Fin.ext e); omega
      simp [hi, this]
  have hn : clearM n = embedMinor k (eraseRowCol A 0 k) := by
    rw [embedMinor_eraseRowCol]
    funext i j; simp only [clearM]
    by_cases hi : i = 0
    · subst hi; simp
    · simp [hi, show i.val ≤ n by have := i.isLt; omega]
  rw [← h0, ← hn, hstep n (Nat.le_refl n)]

/-- **Uniqueness of Alternating Row-Multilinear Forms (`altMultilinearRow_eq_det_mul_id`)**:
    Every alternating row-multilinear functional `F` on `Mat n n R` satisfies
    `F(A) = matDet(A) * F(matId n)` for all `A : Mat n n R` over any `CommRingOps R`. -/
theorem altMultilinearRow_eq_det_mul_id :
    ∀ {n : Nat} (F : AltMultilinearRow n R) (A : Mat n n R),
      F.toFun A = matDet A * F.toFun (matId n)
  | 0, F, A => by
      have hA : A = matId 0 := funext (fun i => Fin.elim0 i)
      rw [hA, matDet_zero, one_mul]
  | n + 1, F, A => by
      have hrow0 : A = setRow A 0 (fun j => finSum (fun k : Fin (n + 1) => A 0 k * stdKet k j)) := by
        funext i j; simp only [setRow]
        by_cases hi : i = 0
        · subst hi; simp only [↓reduceIte, stdKet]
          rw [finSum_eq_single j (fun k hk => by simp [Ne.symm hk, mul_zero])]
          simp [mul_one]
        · simp [hi]
      conv => lhs; rw [hrow0]
      rw [F.row_finSum]
      unfold matDet
      rw [← finSum_mul_right]
      refine finSum_congr (fun k => ?_)
      rw [clear_col_below_row0 F A k]
      let Gk : AltMultilinearRow n R :=
        { toFun := fun C => F.toFun (embedMinor k C)
          row_add := fun C r u v => by
            rw [embedMinor_setRow, embedMinor_setRow, embedMinor_setRow]
            have hlin : (fun j : Fin (n + 1) =>
                if hj : j.val < k.val then u ⟨j.val, by have := k.isLt; omega⟩ + v ⟨j.val, by have := k.isLt; omega⟩
                else if hjk : j = k then (0 : R)
                else u ⟨j.val - 1, by have := j.isLt; have : j.val ≠ k.val := fun e => hjk (Fin.ext e); omega⟩ +
                     v ⟨j.val - 1, by have := j.isLt; have : j.val ≠ k.val := fun e => hjk (Fin.ext e); omega⟩) =
                (fun j : Fin (n + 1) =>
                  (if hj : j.val < k.val then u ⟨j.val, by have := k.isLt; omega⟩
                   else if hjk : j = k then 0
                   else u ⟨j.val - 1, by have := j.isLt; have : j.val ≠ k.val := fun e => hjk (Fin.ext e); omega⟩) +
                  (if hj : j.val < k.val then v ⟨j.val, by have := k.isLt; omega⟩
                   else if hjk : j = k then 0
                   else v ⟨j.val - 1, by have := j.isLt; have : j.val ≠ k.val := fun e => hjk (Fin.ext e); omega⟩)) := by
              funext j
              by_cases hj : j.val < k.val
              · simp [hj]
              · by_cases hjk : j = k
                · subst hjk; simp [hj, add_zero]
                · simp [hj, hjk]
            rw [hlin, F.row_add]
          row_scale := fun C r c u => by
            rw [embedMinor_setRow, embedMinor_setRow]
            have hlin : (fun j : Fin (n + 1) =>
                if hj : j.val < k.val then c * u ⟨j.val, by have := k.isLt; omega⟩
                else if hjk : j = k then (0 : R)
                else c * u ⟨j.val - 1, by have := j.isLt; have : j.val ≠ k.val := fun e => hjk (Fin.ext e); omega⟩) =
                (fun j : Fin (n + 1) =>
                  c * (if hj : j.val < k.val then u ⟨j.val, by have := k.isLt; omega⟩
                       else if hjk : j = k then 0
                       else u ⟨j.val - 1, by have := j.isLt; have : j.val ≠ k.val := fun e => hjk (Fin.ext e); omega⟩)) := by
              funext j
              by_cases hj : j.val < k.val
              · simp [hj]
              · by_cases hjk : j = k
                · subst hjk; simp [hj, mul_zero]
                · simp [hj, hjk]
            rw [hlin, F.row_scale]
          row_alt := fun C r1 r2 hne heq => by
            apply F.row_alt _ (fun e => hne (Fin.succ_inj.mp e))
            funext j; simp only [embedMinor, Fin.cases_succ]
            by_cases hj : j.val < k.val
            · simp only [hj, ↓reduceDIte]; exact congrFun heq _
            · by_cases hjk : j = k
              · simp [hjk]
              · simp only [hj, hjk, ↓reduceDIte]; exact congrFun heq _ }
      have hih := altMultilinearRow_eq_det_mul_id Gk (eraseRowCol A 0 k)
      change A 0 k * Gk.toFun (eraseRowCol A 0 k) = _
      rw [hih]
      have hGkId : Gk.toFun (matId n) = altSign k.val * F.toFun (matId (n + 1)) := by
        change F.toFun (embedMinor k (matId n)) = _
        rw [embedMinor_matId, F.moveRowTop_eq]
      rw [hGkId]; poly_ring_r

private theorem matDet_row_add :
    ∀ {n : Nat} (A : Mat n n R) (r : Fin n) (u v : Fin n → R),
      matDet (setRow A r (fun j => u j + v j)) = matDet (setRow A r u) + matDet (setRow A r v)
  | 0, _, r, _, _ => Fin.elim0 r
  | n + 1, A, r, u, v => by
      refine Fin.cases ?_ (fun r' => ?_) r
      · unfold matDet
        rw [← finSum_add]
        refine finSum_congr (fun j => ?_)
        have he1 : eraseRowCol (setRow A 0 (fun c => u c + v c)) 0 j = eraseRowCol A 0 j := by
          funext a b; simp [eraseRowCol, skipIdx_zero, setRow, Fin.succ_ne_zero]
        have he2 : eraseRowCol (setRow A 0 u) 0 j = eraseRowCol A 0 j := by
          funext a b; simp [eraseRowCol, skipIdx_zero, setRow, Fin.succ_ne_zero]
        have he3 : eraseRowCol (setRow A 0 v) 0 j = eraseRowCol A 0 j := by
          funext a b; simp [eraseRowCol, skipIdx_zero, setRow, Fin.succ_ne_zero]
        rw [he1, he2, he3]; simp only [setRow, ↓reduceIte]; poly_ring_r
      · unfold matDet
        rw [← finSum_add]
        refine finSum_congr (fun j => ?_)
        have hr0 : (0 : Fin (n + 1)) ≠ r'.succ := (Fin.succ_ne_zero r').symm
        have he : ∀ w : Fin (n + 1) → R,
            eraseRowCol (setRow A r'.succ w) 0 j =
              setRow (eraseRowCol A 0 j) r' (fun c => w (skipIdx j c)) := by
          intro w; funext a b
          simp only [eraseRowCol, skipIdx_zero, setRow, Fin.succ_inj]
        rw [he, he, he, matDet_row_add (eraseRowCol A 0 j) r'
          (fun c => u (skipIdx j c)) (fun c => v (skipIdx j c))]
        simp only [setRow, hr0, ↓reduceIte]; poly_ring_r

private theorem matDet_row_scale :
    ∀ {n : Nat} (A : Mat n n R) (r : Fin n) (c : R) (u : Fin n → R),
      matDet (setRow A r (fun j => c * u j)) = c * matDet (setRow A r u)
  | 0, _, r, _, _ => Fin.elim0 r
  | n + 1, A, r, c, u => by
      refine Fin.cases ?_ (fun r' => ?_) r
      · unfold matDet
        rw [← finSum_mul_left]
        refine finSum_congr (fun j => ?_)
        have he1 : eraseRowCol (setRow A 0 (fun col => c * u col)) 0 j = eraseRowCol A 0 j := by
          funext a b; simp [eraseRowCol, skipIdx_zero, setRow, Fin.succ_ne_zero]
        have he2 : eraseRowCol (setRow A 0 u) 0 j = eraseRowCol A 0 j := by
          funext a b; simp [eraseRowCol, skipIdx_zero, setRow, Fin.succ_ne_zero]
        rw [he1, he2]; simp only [setRow, ↓reduceIte]; poly_ring_r
      · unfold matDet
        rw [← finSum_mul_left]
        refine finSum_congr (fun j => ?_)
        have hr0 : (0 : Fin (n + 1)) ≠ r'.succ := (Fin.succ_ne_zero r').symm
        have he : ∀ w : Fin (n + 1) → R,
            eraseRowCol (setRow A r'.succ w) 0 j =
              setRow (eraseRowCol A 0 j) r' (fun col => w (skipIdx j col)) := by
          intro w; funext a b
          simp only [eraseRowCol, skipIdx_zero, setRow, Fin.succ_inj]
        rw [he, he, matDet_row_scale (eraseRowCol A 0 j) r' c (fun col => u (skipIdx j col))]
        simp only [setRow, hr0, ↓reduceIte]; poly_ring_r

private theorem matDet_row_alt {n : Nat} (A : Mat n n R) {r1 r2 : Fin n}
    (hne : r1 ≠ r2) (heq : A r1 = A r2) : matDet A = 0 := by
  cases n with
  | zero => exact Fin.elim0 r1
  | succ m => exact matDet_eq_zero_of_row_eq A hne heq

/-- **General Multiplicativity of the Determinant (`matDet_mul`)**:
    For ALL dimensions `n : Nat` and ALL `A, B : Mat n n R` over ANY `CommRingOps R`,
    `matDet (matMul A B) = matDet A * matDet B`. -/
theorem matDet_mul {n : Nat} (A B : Mat n n R) :
    matDet (matMul A B) = matDet A * matDet B := by
  let FB : AltMultilinearRow n R :=
    { toFun := fun X => matDet (matMul X B)
      row_add := fun X r u v => by
        have h : matMul (setRow X r (fun j => u j + v j)) B =
            setRow (matMul X B) r (fun j =>
              finSum (fun k => u k * B k j) + finSum (fun k => v k * B k j)) := by
          funext i j; simp only [matMul, setRow]
          by_cases hi : i = r
          · subst hi; simp only [↓reduceIte, ← finSum_add]
            exact finSum_congr (fun k => right_distrib _ _ _)
          · simp [hi]
        have hu : matMul (setRow X r u) B = setRow (matMul X B) r (fun j => finSum (fun k => u k * B k j)) := by
          funext i j; simp only [matMul, setRow]; by_cases hi : i = r <;> simp [hi]
        have hv : matMul (setRow X r v) B = setRow (matMul X B) r (fun j => finSum (fun k => v k * B k j)) := by
          funext i j; simp only [matMul, setRow]; by_cases hi : i = r <;> simp [hi]
        rw [h, hu, hv, matDet_row_add]
      row_scale := fun X r c u => by
        have h : matMul (setRow X r (fun j => c * u j)) B =
            setRow (matMul X B) r (fun j => c * finSum (fun k => u k * B k j)) := by
          funext i j; simp only [matMul, setRow]
          by_cases hi : i = r
          · subst hi; simp only [↓reduceIte, ← finSum_mul_left]
            exact finSum_congr (fun k => mul_assoc _ _ _)
          · simp [hi]
        have hu : matMul (setRow X r u) B = setRow (matMul X B) r (fun j => finSum (fun k => u k * B k j)) := by
          funext i j; simp only [matMul, setRow]; by_cases hi : i = r <;> simp [hi]
        rw [h, hu, matDet_row_scale]
      row_alt := fun X r1 r2 hne heq => by
        apply matDet_row_alt _ hne
        funext j; simp only [matMul]
        exact finSum_congr (fun k => by rw [congrFun heq k]) }
  have h := altMultilinearRow_eq_det_mul_id FB A
  simpa only [FB, matMul_id_left] using h

theorem matDet_matId (n : Nat) : matDet (matId n (R := R)) = 1 :=
  matDet_lowerTriangular_unit (matId n) (fun _ => by simp [matId])
    (fun i j hij => by simp [matId, show i ≠ j from fun e => by subst e; exact Nat.lt_irrefl _ hij])

theorem matDet_matScale {n : Nat} (c : R) (A : Mat n n R) :
    matDet (matScale c A) = ringPow c n * matDet A := by
  let scaleK (k : Nat) : Mat n n R := fun i j => if i.val < k then c * A i j else A i j
  have hstep : ∀ k : Nat, k ≤ n → matDet (scaleK k) = ringPow c k * matDet A := by
    intro k
    induction k with
    | zero =>
        intro _
        have h0 : scaleK 0 = A := funext (fun i => funext (fun j => by simp [scaleK]))
        rw [h0, ringPow_zero, one_mul]
    | succ k ih =>
        intro hk
        let r : Fin n := ⟨k, hk⟩
        have heq : scaleK (k + 1) = setRow (scaleK k) r (fun j => c * A r j) := by
          funext i j; simp only [scaleK, setRow]
          by_cases hi : i = r
          · subst hi; simp [r]
          · have hne : i.val ≠ k := fun e => hi (Fin.ext e)
            by_cases hlt : i.val < k
            · simp [hi, hlt, show i.val < k + 1 by omega]
            · simp [hi, hlt, show ¬ (i.val < k + 1) by omega]
        have hbase : setRow (scaleK k) r (A r) = scaleK k := by
          funext i j; simp only [scaleK, setRow]
          by_cases hi : i = r
          · subst hi; simp [r]
          · simp [hi]
        rw [heq, matDet_row_scale, hbase, ih (by omega), ringPow_succ]; poly_ring_r
  have hn : scaleK n = matScale c A :=
    funext (fun i => funext (fun j => by simp [scaleK, matScale, i.isLt]))
  rw [← hn, hstep n (Nat.le_refl n)]

/-- **Determinant-Center Commutator Identity (`det_commutator_eq_one`, Theorem B4 Core)**:
    Over ANY `CommRingOps R` and dimension `n : Nat`, whenever `det A * det A_inv = 1` and
    `det B * det B_inv = 1`, the group commutator satisfies `det(A B A_inv B_inv) = 1`. -/
theorem det_commutator_eq_one {n : Nat} (A A_inv B B_inv : Mat n n R)
    (hA : matDet A * matDet A_inv = 1) (hB : matDet B * matDet B_inv = 1) :
    matDet (matMul (matMul (matMul A B) A_inv) B_inv) = 1 := by
  rw [matDet_mul, matDet_mul, matDet_mul]
  calc matDet A * matDet B * matDet A_inv * matDet B_inv
      = (matDet A * matDet A_inv) * (matDet B * matDet B_inv) := by poly_ring_r
    _ = 1 * 1 := by rw [hA, hB]
    _ = 1 := one_mul 1

/-- Matrix-inverse form of `det_commutator_eq_one`. -/
theorem det_commutator_eq_one_of_inv {n : Nat} (A A_inv B B_inv : Mat n n R)
    (hA : matMul A A_inv = matId n) (hB : matMul B B_inv = matId n) :
    matDet (matMul (matMul (matMul A B) A_inv) B_inv) = 1 := by
  apply det_commutator_eq_one A A_inv B B_inv
  · rw [← matDet_mul, hA, matDet_matId]
  · rw [← matDet_mul, hB, matDet_matId]

/-- **Center-Collapse Root-of-Unity Obstruction (`center_commutator_root_of_unity`, Theorem B4(2))**:
    If a conjugated commutator `[A, V B V^{-1}]` lands in the scalar center `λ • I_n` of `GL_n(R)`,
    then `λ^n = 1` (forcing `λ ∈ μ_n`, the discrete `n`-th roots of unity). -/
theorem center_commutator_root_of_unity {n : Nat}
    (A A_inv B B_inv V V_inv : Mat n n R) (lam : R)
    (hA : matMul A A_inv = matId n) (hB : matMul B B_inv = matId n) (hV : matMul V V_inv = matId n)
    (hCenter : matMul (matMul (matMul A (matMul (matMul V B) V_inv)) A_inv)
      (matMul (matMul V B_inv) V_inv) = matScale lam (matId n)) :
    ringPow lam n = 1 := by
  have hDetA : matDet A * matDet A_inv = 1 := by rw [← matDet_mul, hA, matDet_matId]
  have hDetB : matDet B * matDet B_inv = 1 := by rw [← matDet_mul, hB, matDet_matId]
  have hDetV : matDet V * matDet V_inv = 1 := by rw [← matDet_mul, hV, matDet_matId]
  have hDetConj : matDet (matMul (matMul V B) V_inv) * matDet (matMul (matMul V B_inv) V_inv) = 1 := by
    rw [matDet_mul, matDet_mul, matDet_mul, matDet_mul]
    calc matDet V * matDet B * matDet V_inv * (matDet V * matDet B_inv * matDet V_inv)
        = (matDet V * matDet V_inv) * (matDet V * matDet V_inv) * (matDet B * matDet B_inv) := by poly_ring_r
      _ = 1 := by rw [hDetV, hDetB, one_mul, one_mul]
  have h1 := det_commutator_eq_one A A_inv (matMul (matMul V B) V_inv)
    (matMul (matMul V B_inv) V_inv) hDetA hDetConj
  rw [hCenter, matDet_matScale, matDet_matId, mul_one] at h1
  exact h1

/-- Parametric `SU(2)` X-rotation `R_x(θ) = cos(θ/2) I - i sin(θ/2) X` over `ComplexPair R`. -/
def su2Rx (c s : R) : Mat 2 2 (ComplexPair R) := fun i j =>
  match i.val, j.val with
  | 0, 0 => ⟨c, 0⟩
  | 0, 1 => ⟨0, -s⟩
  | 1, 0 => ⟨0, -s⟩
  | _, _ => ⟨c, 0⟩

/-- Parametric `SU(2)` Z-rotation `R_z(θ) = cos(θ/2) I - i sin(θ/2) Z` over `ComplexPair R`. -/
def su2Rz (c s : R) : Mat 2 2 (ComplexPair R) := fun i j =>
  match i.val, j.val with
  | 0, 0 => ⟨c, -s⟩
  | 1, 1 => ⟨c, s⟩
  | _, _ => 0

private theorem finSum2_cp (f : Fin 2 → ComplexPair R) : finSum f = f 0 + f 1 := by
  simp only [finSum, zero_add]; rfl

/-- **`SU(2)` Commutator Trace Formula (`su2_rx_rz_commutator_trace`, Theorem B4(3))**:
    Over ANY `CommRingOps R`, for unit-circle parameters `c1^2 + s1^2 = 1` and `c2^2 + s2^2 = 1`,
    `Tr([R_x(θ1), R_z(θ2)]) = 2 - 4 s1^2 s2^2` (i.e. `(1/2) Tr = 1 - 2 sin^2(θ1/2) sin^2(θ2/2)`). -/
theorem su2_rx_rz_commutator_trace (c1 s1 c2 s2 : R)
    (h1 : c1 * c1 + s1 * s1 = 1) (h2 : c2 * c2 + s2 * s2 = 1) :
    matTrace (cmatComm (su2Rx c1 s1) (su2Rz c2 s2)) =
      ComplexPair.ofReal (natCast 2 - natCast 4 * (s1 * s1) * (s2 * s2)) := by
  have h1' : c1 * c1 = 1 - s1 * s1 := by
    have := congrArg (fun z => z - s1 * s1) h1
    simpa only [add_sub_cancel] using this
  have h2' : c2 * c2 = 1 - s2 * s2 := by
    have := congrArg (fun z => z - s2 * s2) h2
    simpa only [add_sub_cancel] using this
  have h4 : (natCast 4 : R) = (1 + 1) + (1 + 1) := by
    show (((0 : R) + 1) + 1) + 1 + 1 = _; poly_ring_r
  have h00 : su2Rx c1 s1 0 0 = ⟨c1, 0⟩ := rfl
  have h01 : su2Rx c1 s1 0 1 = ⟨0, -s1⟩ := rfl
  have h10 : su2Rx c1 s1 1 0 = ⟨0, -s1⟩ := rfl
  have h11 : su2Rx c1 s1 1 1 = ⟨c1, 0⟩ := rfl
  have z00 : su2Rz c2 s2 0 0 = ⟨c2, -s2⟩ := rfl
  have z01 : su2Rz c2 s2 0 1 = 0 := rfl
  have z10 : su2Rz c2 s2 1 0 = 0 := rfl
  have z11 : su2Rz c2 s2 1 1 = ⟨c2, s2⟩ := rfl
  apply ComplexPair.ext
  · simp only [matTrace, cmatComm, matMul, cAdjoint, finSum2_cp,
      h00, h01, h10, h11, z00, z01, z10, z11,
      ComplexPair.add_re, ComplexPair.add_im, ComplexPair.mul_re, ComplexPair.mul_im,
      ComplexPair.conj_re, ComplexPair.conj_im, ComplexPair.ofReal_re,
      ComplexPair.zero_re, ComplexPair.zero_im]
    rw [natCast_two_eq_one_add_one, h4]
    calc _ = (1 + 1) * (c1 * c1) * (c2 * c2) + (1 + 1) * (c1 * c1) * (s2 * s2) +
             (1 + 1) * (s1 * s1) * (c2 * c2) - (1 + 1) * (s1 * s1) * (s2 * s2) := by poly_ring_r
      _ = (1 + 1) * (1 - s1 * s1) * (1 - s2 * s2) + (1 + 1) * (1 - s1 * s1) * (s2 * s2) +
          (1 + 1) * (s1 * s1) * (1 - s2 * s2) - (1 + 1) * (s1 * s1) * (s2 * s2) := by rw [h1', h2']
      _ = (1 + 1) - ((1 + 1) + (1 + 1)) * (s1 * s1) * (s2 * s2) := by poly_ring_r
  · simp only [matTrace, cmatComm, matMul, cAdjoint, finSum2_cp,
      h00, h01, h10, h11, z00, z01, z10, z11,
      ComplexPair.add_re, ComplexPair.add_im, ComplexPair.mul_re, ComplexPair.mul_im,
      ComplexPair.conj_re, ComplexPair.conj_im, ComplexPair.ofReal_im,
      ComplexPair.zero_re, ComplexPair.zero_im]
    poly_ring_r

end DeterminantCenterCollapse

/-- **Boolean Pauli Locus of `SU(2)` Exact Restoration (`su2_rx_rz_exact_restoration_locus`, Theorem B4(3))**:
    Over ANY `LinearOrderedCommRing R`, `t = 1 - 2 s1^2 s2^2` satisfies `t^2 = 1` (entanglement
    fidelity `F_e = (1 + t^2)/2 = 1`) iff `s1 = 0 ∨ s2 = 0 ∨ (s1^2 = 1 ∧ s2^2 = 1)`—exclusively
    the discrete Pauli points `{I, X}`. -/
theorem su2_rx_rz_exact_restoration_locus {R : Type} [LinearOrderedCommRing R]
    {c1 s1 c2 s2 : R} (h1 : c1 * c1 + s1 * s1 = 1) (h2 : c2 * c2 + s2 * s2 = 1) :
    let t := 1 - CommRingOps.natCast 2 * (s1 * s1) * (s2 * s2)
    t * t = 1 ↔ s1 = 0 ∨ s2 = 0 ∨ (s1 * s1 = 1 ∧ s2 * s2 = 1) := by
  open CommRingOps LinearOrderedCommRing in
  intro t
  have hfac : t * t - 1 = -(natCast 4 * (s1 * s1 * (s2 * s2)) * (1 - s1 * s1 * (s2 * s2))) := by
    dsimp only [t]
    have h4 : (natCast 4 : R) = natCast 2 * natCast 2 := by rw [← natCast_mul]
    rw [h4]; poly_ring_r
  have hs1_le : le (s1 * s1) 1 := by
    rw [le_iff_sub_nonneg_bp, show (1 : R) - s1 * s1 = c1 * c1 by
      have := congrArg (fun z => z - s1 * s1) h1
      simpa only [add_sub_cancel] using this.symm]
    exact mul_self_nonneg c1
  have hs2_le : le (s2 * s2) 1 := by
    rw [le_iff_sub_nonneg_bp, show (1 : R) - s2 * s2 = c2 * c2 by
      have := congrArg (fun z => z - s2 * s2) h2
      simpa only [add_sub_cancel] using this.symm]
    exact mul_self_nonneg c2
  constructor
  · intro ht
    have hzero : natCast 4 * (s1 * s1 * (s2 * s2)) * (1 - s1 * s1 * (s2 * s2)) = 0 := by
      have h0 : t * t - 1 = 0 := by rw [ht, sub_self]
      rw [hfac, neg_eq_zero_iff] at h0; exact h0
    have h4ne : (natCast 4 : R) ≠ 0 := (ne_of_lt (natCast_pos_bp (by decide : 0 < 4))).symm
    rcases mul_eq_zero hzero with hleft | hprod1
    · rcases mul_eq_zero hleft with h4z | hss
      · exact absurd h4z h4ne
      · rcases mul_eq_zero hss with hs1sq | hs2sq
        · exact Or.inl ((mul_eq_zero hs1sq).elim id id)
        · exact Or.inr (Or.inl ((mul_eq_zero hs2sq).elim id id))
    · have hprod : s1 * s1 * (s2 * s2) = 1 := ((sub_eq_zero_iff 1 _).mp hprod1).symm
      right; right
      have hs1_eq : s1 * s1 = 1 := by
        rcases hs1_le with hlt | heq
        · have hle := mul_le_mul_of_nonneg_left_bp (mul_self_nonneg s1) hs2_le
          rw [mul_one] at hle
          exact absurd (hprod ▸ lt_of_le_of_lt hle hlt) (lt_irrefl 1)
        · exact heq
      have hs2_eq : s2 * s2 = 1 := by rwa [hs1_eq, one_mul] at hprod
      exact ⟨hs1_eq, hs2_eq⟩
  · intro h
    rw [← sub_eq_zero_iff, hfac, neg_eq_zero_iff]
    rcases h with rfl | rfl | ⟨hs1, hs2⟩
    · rw [zero_mul, zero_mul, mul_zero, zero_mul]
    · rw [zero_mul, mul_zero, mul_zero, zero_mul]
    · rw [hs1, hs2, one_mul, sub_self, mul_zero]

/-! ### Part 4: Shor–Jordan `DQC_k → DQC_1` Pauli Expansion & Dual-Subspace Oracle Identities -/

section ShorJordanPauliExpansion

open CommRingOps

variable {R : Type} [CommRingOps R]

/-- `inv2^k`. -/
def abqcl_invPow (inv2 : R) : Nat → R
  | 0 => 1
  | k + 1 => inv2 * abqcl_invPow inv2 k

theorem abqcl_intCast_two : (intCast (2 : Int) : R) = 1 + 1 := by
  show natCast 2 = (1 : R) + 1
  rw [natCast_succ, natCast_one]

theorem abqcl_invPow_mul_two_pow (inv2 : R) (h2 : inv2 + inv2 = 1) :
    ∀ k : Nat, abqcl_invPow inv2 k * intCast ((2 : Int) ^ k) = 1
  | 0 => by show (1 : R) * intCast 1 = 1; rw [intCast_one, one_mul]
  | k + 1 => by
      have ih := abqcl_invPow_mul_two_pow inv2 h2 k
      rw [Int.pow_succ, intCast_mul, abqcl_intCast_two]
      show inv2 * abqcl_invPow inv2 k * (intCast ((2 : Int) ^ k) * (1 + 1)) = 1
      calc inv2 * abqcl_invPow inv2 k * (intCast ((2 : Int) ^ k) * (1 + 1))
          = (inv2 + inv2) * (abqcl_invPow inv2 k * intCast ((2 : Int) ^ k)) := by poly_ring_r
        _ = 1 := by rw [h2, ih, one_mul]

theorem abqcl_intCast_cubeSum : ∀ {N : Nat} (f : (Fin N → Bool) → Int),
    (intCast (cubeSum f) : R) = cubeSum (fun x => (intCast (f x) : R))
  | 0, _ => rfl
  | N + 1, f => by
      simp only [cubeSum]
      rw [intCast_add, abqcl_intCast_cubeSum, abqcl_intCast_cubeSum]

theorem abqcl_cubeSum_zero : ∀ {N : Nat}, cubeSum (fun _ : Fin N → Bool => (0 : R)) = 0
  | 0 => rfl
  | N + 1 => by simp only [cubeSum]; rw [abqcl_cubeSum_zero, add_zero]

theorem abqcl_cubeSum_mul_right {N : Nat} (f : (Fin N → Bool) → R) (c : R) :
    cubeSum (fun x => f x * c) = cubeSum f * c := by
  rw [show (fun x => f x * c) = (fun x => c * f x) from funext fun x => mul_comm _ _,
    cubeSum_mul_left, mul_comm]

theorem abqcl_finSum_cubeSum_comm : ∀ {N n : Nat} (f : (Fin N → Bool) → Fin n → R),
    finSum (fun a => cubeSum (fun m => f m a)) = cubeSum (fun m => finSum (fun a => f m a))
  | 0, _, _ => rfl
  | N + 1, _, f => by
      simp only [cubeSum]
      rw [finSum_add, abqcl_finSum_cubeSum_comm, abqcl_finSum_cubeSum_comm]

/-- Walsh orthogonality over masks: `∑_{mask ∈ {0,1}^k} (-1)^{mask · i} = 2^k [i = 0^k]`. -/
theorem abqcl_mask_walsh_sum {k : Nat} (i : Fin (2 ^ k)) :
    cubeSum (fun mask : Fin k → Bool => walshChar mask (basisBits i)) =
      if i = basisIndex (fun _ : Fin k => false) then (2 : Int) ^ k else 0 := by
  by_cases h : i = basisIndex (fun _ : Fin k => false)
  · subst h
    simp only [basisBits_basisIndex, ↓reduceIte]
    rw [show (fun mask : Fin k → Bool => walshChar mask (fun _ : Fin k => false)) = fun _ => (1 : Int)
      from funext fun mask => by rw [walshChar_symm, walshChar_zero_left]]
    exact cubeSum_const_one k
  · simp only [h, ↓reduceIte]
    have hne : basisBits i ≠ (fun _ : Fin k => false) := by
      intro e; apply h; rw [← e, basisIndex_basisBits]
    rw [show (fun mask : Fin k → Bool => walshChar mask (basisBits i)) =
        fun mask => walshChar (basisBits i) mask from funext fun mask => walshChar_symm _ _]
    exact cubeSum_walshChar_eq_zero_of_ne_zero hne

/-- `|0^k⟩⟨0^k|` on the `k` clean qubits. -/
def abqcl_zeroProjK (k : Nat) : Mat (2 ^ k) (2 ^ k) R :=
  fun i j => if i = j ∧ i = basisIndex (fun _ : Fin k => false) then 1 else 0

/-- Diagonal Pauli product `Z_mask = ⊗_{t ∈ mask} Z_t` with entries `(-1)^{mask · i}`. -/
def abqcl_zMask (k : Nat) (mask : Fin k → Bool) : Mat (2 ^ k) (2 ^ k) R :=
  fun i j => if i = j then intCast (walshChar mask (basisBits i)) else 0

theorem abqcl_zeroProjK_expansion (inv2 : R) (h2 : inv2 + inv2 = 1) (k : Nat)
    (i j : Fin (2 ^ k)) :
    abqcl_zeroProjK k i j = abqcl_invPow inv2 k * cubeSum (fun mask => abqcl_zMask k mask i j) := by
  unfold abqcl_zeroProjK abqcl_zMask
  by_cases hij : i = j
  · subst hij
    simp only [true_and, ↓reduceIte]
    rw [← abqcl_intCast_cubeSum, abqcl_mask_walsh_sum]
    by_cases h0 : i = basisIndex (fun _ : Fin k => false)
    · simp only [h0, ↓reduceIte]; rw [abqcl_invPow_mul_two_pow inv2 h2 k]
    · simp only [h0, ↓reduceIte, intCast_zero, mul_zero]
  · simp only [hij, false_and, ↓reduceIte]
    rw [abqcl_cubeSum_zero, mul_zero]

/-- **Shor–Jordan Pauli Projector Expansion (`abqcl_shor_jordan_pauli_projector_decomp`)**:
    over any `CommRingOps R` with `inv2 + inv2 = 1`, on `k` clean and `c` maximally mixed qubits,
    `|0^k⟩⟨0^k| ⊗ I_{2^c} = 2^{-k} ∑_{mask ∈ {0,1}^k} Z_mask ⊗ I_{2^c}` entrywise. -/
theorem abqcl_shor_jordan_pauli_projector_decomp (inv2 : R) (h2 : inv2 + inv2 = 1) (k c : Nat) :
    matKron (abqcl_zeroProjK k) (matId (2 ^ c)) =
      fun a b => abqcl_invPow inv2 k *
        cubeSum (fun mask => matKron (abqcl_zMask k mask) (matId (2 ^ c) : Mat _ _ R) a b) := by
  apply mat_prod_ext; intro i τ1 j τ2
  simp only [matKron_encodePair]
  rw [abqcl_zeroProjK_expansion inv2 h2 k i j, abqcl_cubeSum_mul_right, mul_assoc]

/-- **`DQC_k` Trace as an Average of `DQC_1` Pauli Traces
    (`abqcl_dqck_trace_eq_average_dqc1_pauli_traces`)**: for every matrix `W` on
    `Fin (2^k * 2^c)`, `Tr((|0^k⟩⟨0^k| ⊗ I) W) = 2^{-k} ∑_{mask} Tr((Z_mask ⊗ I) W)`. Each summand
    is the trace of a single matrix, i.e. a one-clean-qubit Hadamard-test value
    (`abqcl_dqc1_hadamard_test_trace`). -/
theorem abqcl_dqck_trace_eq_average_dqc1_pauli_traces (inv2 : R) (h2 : inv2 + inv2 = 1)
    (k c : Nat) (W : Mat (2 ^ k * 2 ^ c) (2 ^ k * 2 ^ c) R) :
    matTrace (matMul (matKron (abqcl_zeroProjK k) (matId (2 ^ c))) W) =
      abqcl_invPow inv2 k *
        cubeSum (fun mask => matTrace (matMul (matKron (abqcl_zMask k mask) (matId (2 ^ c))) W)) := by
  rw [abqcl_shor_jordan_pauli_projector_decomp inv2 h2 k c]
  unfold matTrace matMul
  calc finSum (fun i => finSum (fun l => (abqcl_invPow inv2 k * cubeSum (fun mask =>
          matKron (abqcl_zMask k mask) (matId (2 ^ c) : Mat _ _ R) i l)) * W l i))
      = finSum (fun i => abqcl_invPow inv2 k * finSum (fun l => cubeSum (fun mask =>
          matKron (abqcl_zMask k mask) (matId (2 ^ c) : Mat _ _ R) i l * W l i))) := by
        refine finSum_congr (fun i => ?_)
        rw [← finSum_mul_left]
        exact finSum_congr (fun l => by rw [mul_assoc, abqcl_cubeSum_mul_right])
    _ = abqcl_invPow inv2 k * finSum (fun i => cubeSum (fun mask => finSum (fun l =>
          matKron (abqcl_zMask k mask) (matId (2 ^ c) : Mat _ _ R) i l * W l i))) := by
        rw [← finSum_mul_left]
        exact finSum_congr (fun i => by rw [abqcl_finSum_cubeSum_comm])
    _ = _ := by rw [abqcl_finSum_cubeSum_comm]

/-! #### One-Clean-Qubit Hadamard Test -/

/-- Single-qubit `X`, `|0⟩⟨0|`, `|1⟩⟨1|`, and `|+⟩⟨+| = inv2 · J_2`. -/
def abqcl_X2 : Mat 2 2 R := fun i j => if i = j then 0 else 1
def abqcl_P0 : Mat 2 2 R := fun i j => if i.val = 0 ∧ j.val = 0 then 1 else 0
def abqcl_P1 : Mat 2 2 R := fun i j => if i.val = 1 ∧ j.val = 1 then 1 else 0
def abqcl_plusProj (inv2 : R) : Mat 2 2 R := fun _ _ => inv2

/-- Controlled-`V`: `|0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ V`. -/
def abqcl_ctrl {N : Nat} (V : Mat N N R) : Mat (2 * N) (2 * N) R :=
  matAdd (matKron abqcl_P0 (matId N)) (matKron abqcl_P1 V)

theorem abqcl_matTrace_add {N : Nat} (A B : Mat N N R) :
    matTrace (matAdd A B) = matTrace A + matTrace B := by
  unfold matTrace matAdd; exact finSum_add _ _

theorem abqcl_transpose_matAdd {m n : Nat} (A B : Mat m n R) :
    transpose (matAdd A B) = matAdd (transpose A) (transpose B) := rfl

/-- **One-Clean-Qubit Hadamard Test (`abqcl_dqc1_hadamard_test_trace`)**: preparing
    `|+⟩⟨+| ⊗ I_N`, applying controlled-`V`, and measuring `X ⊗ I_N` yields exactly `Tr(V)`:
    `Tr((X ⊗ I) · C_V (|+⟩⟨+| ⊗ I) C_V^T) = Tr(V)` over any `CommRingOps R` with
    `inv2 + inv2 = 1` (real circuits; the unitary version reads off `Re Tr V`). -/
theorem abqcl_dqc1_hadamard_test_trace (inv2 : R) (h2 : inv2 + inv2 = 1) {N : Nat}
    (V : Mat N N R) :
    matTrace (matMul (matKron abqcl_X2 (matId N))
      (matMul (matMul (abqcl_ctrl V) (matKron (abqcl_plusProj inv2) (matId N)))
        (transpose (abqcl_ctrl V)))) = matTrace V := by
  unfold abqcl_ctrl
  rw [abqcl_transpose_matAdd, transpose_matKron, transpose_matKron]
  simp only [matMul_add_left, matMul_add_right, matKron_mul, abqcl_matTrace_add, matTrace_matKron]
  simp only [matMul_id_left, matMul_id_right, transpose_matId]
  have t00 : matTrace (matMul abqcl_X2 (matMul (matMul abqcl_P0 (abqcl_plusProj inv2))
      (transpose abqcl_P0))) = (0 : R) := by
    simp [matTrace, matMul, finSum, abqcl_X2, abqcl_P0, abqcl_plusProj, transpose]
    poly_ring_r
  have t01 : matTrace (matMul abqcl_X2 (matMul (matMul abqcl_P0 (abqcl_plusProj inv2))
      (transpose abqcl_P1))) = inv2 := by
    simp [matTrace, matMul, finSum, abqcl_X2, abqcl_P0, abqcl_P1, abqcl_plusProj, transpose]
    poly_ring_r
  have t10 : matTrace (matMul abqcl_X2 (matMul (matMul abqcl_P1 (abqcl_plusProj inv2))
      (transpose abqcl_P0))) = inv2 := by
    simp [matTrace, matMul, finSum, abqcl_X2, abqcl_P0, abqcl_P1, abqcl_plusProj, transpose]
    poly_ring_r
  have t11 : matTrace (matMul abqcl_X2 (matMul (matMul abqcl_P1 (abqcl_plusProj inv2))
      (transpose abqcl_P1))) = (0 : R) := by
    simp [matTrace, matMul, finSum, abqcl_X2, abqcl_P1, abqcl_plusProj, transpose]
    poly_ring_r
  rw [t00, t01, t10, t11]
  have htr : matTrace (transpose V) = matTrace V := rfl
  rw [htr]
  calc 0 * matTrace (matId N : Mat N N R) + inv2 * matTrace V +
        (inv2 * matTrace V + 0 * matTrace (matMul V (transpose V)))
      = (inv2 + inv2) * matTrace V := by poly_ring_r
    _ = matTrace V := by rw [h2, one_mul]

end ShorJordanPauliExpansion

/-! #### Dual-Subspace Graph Oracle: Exact `QNC^0` Acceptance & One-Query `DQC_1` Trace Bias

  For `M ∈ 𝔽₂^{m×m}` let `S_M = {(x, M x)}` (`|S_M| = 2^m` inside `𝔽₂^{2m}`) with dual
  `S_M^⊥ = {(M^T v, v)}`. The `B2` oracle pair is `h` constant on cosets of `S_M` and
  `f_YES = 1_{S_M^⊥ \ 0}` versus `f_NO = 0`. -/

section DualSubspaceOracle

open CommRingOps

/-- `M x` and `M^T v` over `𝔽₂`. -/
def abqcl_graphMul {m : Nat} (M : Fin m → Fin m → Bool) (x : Fin m → Bool) : Fin m → Bool :=
  fun i => dotBool (M i) x

def abqcl_graphMulT {m : Nat} (M : Fin m → Fin m → Bool) (v : Fin m → Bool) : Fin m → Bool :=
  fun j => dotBool (fun i => M i j) v

theorem abqcl_dot_graphMul {m : Nat} (M : Fin m → Fin m → Bool) (v x : Fin m → Bool) :
    dotBool v (abqcl_graphMul M x) = dotBool (abqcl_graphMulT M v) x := by
  unfold abqcl_graphMul abqcl_graphMulT dotBool
  rw [boolParity_congr (fun i => (boolParity_and_left (v i) (fun j => M i j && x j)).symm),
    boolParity_comm]
  refine boolParity_congr (fun j => ?_)
  rw [← boolParity_and_right]
  refine boolParity_congr (fun i => ?_)
  dsimp only
  cases v i <;> cases M i j <;> cases x j <;> rfl

/-- Unnormalized Fourier amplitude `∑_x (-1)^{u · x ⊕ v · M x}` of the uniform state on `S_M`
    at frequency `(u, v)`. -/
def abqcl_graphFourier {m : Nat} (M : Fin m → Fin m → Bool) (u v : Fin m → Bool) : Int :=
  cubeSum (fun x => walshChar u x * walshChar v (abqcl_graphMul M x))

theorem abqcl_graphFourier_eq {m : Nat} (M : Fin m → Fin m → Bool) (u v : Fin m → Bool) :
    abqcl_graphFourier M u v =
      cubeSum (fun x => walshChar (fun k => xor (u k) (abqcl_graphMulT M v k)) x) := by
  unfold abqcl_graphFourier
  congr 1
  funext x
  have h : walshChar v (abqcl_graphMul M x) = walshChar (abqcl_graphMulT M v) x := by
    rw [walshChar_eq_if_dotBool, walshChar_eq_if_dotBool, dotBool_comm (abqcl_graphMul M x) v,
      abqcl_dot_graphMul, dotBool_comm]
  rw [h, walshChar_mul]

/-- **Dual-subspace Fourier support (`abqcl_dual_subspace_fourier`)**: the Hadamard transform of
    the uniform superposition over `S_M` is supported exactly on `S_M^⊥ = {(M^T v, v)}`, with the
    flat amplitude `2^m` there. -/
theorem abqcl_dual_subspace_fourier {m : Nat} (M : Fin m → Fin m → Bool) (u v : Fin m → Bool) :
    (u = abqcl_graphMulT M v → abqcl_graphFourier M u v = 2 ^ m) ∧
    (u ≠ abqcl_graphMulT M v → abqcl_graphFourier M u v = 0) := by
  rw [abqcl_graphFourier_eq]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hz : (fun k => xor (u k) (abqcl_graphMulT M v k)) = fun _ => false := by
      funext k; rw [h, Bool.xor_self]
    rw [hz]
    rw [show (fun x : Fin m → Bool => walshChar (fun _ : Fin m => false) x) = fun _ => (1 : Int)
      from funext fun x => walshChar_zero_left x]
    exact cubeSum_const_one m
  · apply cubeSum_walshChar_eq_zero_of_ne_zero
    intro e
    apply h
    funext k
    have hk := congrFun e k
    cases hu : u k <;> cases hw : abqcl_graphMulT M v k <;> simp_all

/-- Boolean equality test on bit vectors. -/
def abqcl_bitEqB : {m : Nat} → (Fin m → Bool) → (Fin m → Bool) → Bool
  | 0, _, _ => true
  | _ + 1, u, w => abqcl_bitEqB (fun i => u i.castSucc) (fun i => w i.castSucc) &&
      (u (Fin.last _) == w (Fin.last _))

theorem abqcl_bitEqB_iff : ∀ {m : Nat} (u w : Fin m → Bool), abqcl_bitEqB u w = true ↔ u = w
  | 0, u, w => ⟨fun _ => funext fun i => i.elim0, fun _ => rfl⟩
  | m + 1, u, w => by
      simp only [abqcl_bitEqB, Bool.and_eq_true, beq_iff_eq, abqcl_bitEqB_iff]
      constructor
      · rintro ⟨h1, h2⟩
        funext i
        refine Fin.lastCases h2 (fun j => congrFun h1 j) i
      · intro h; subst h; exact ⟨rfl, rfl⟩

theorem abqcl_bitEqB_bsnoc {m : Nat} (w : Fin (m + 1) → Bool) (y : Fin m → Bool) (b : Bool) :
    abqcl_bitEqB (bsnoc y b) w =
      (abqcl_bitEqB y (fun i => w i.castSucc) && (b == w (Fin.last m))) := by
  simp only [abqcl_bitEqB, bsnoc_last]
  congr 2
  funext i; exact bsnoc_castSucc y b i

/-- Every point of the cube is counted exactly once. -/
theorem abqcl_cubeSum_point : ∀ {m : Nat} (w : Fin m → Bool),
    cubeSum (fun u : Fin m → Bool => if abqcl_bitEqB u w then (1 : Int) else 0) = 1
  | 0, _ => rfl
  | m + 1, w => by
      simp only [cubeSum, abqcl_bitEqB_bsnoc w]
      have ih := abqcl_cubeSum_point (fun i : Fin m => w i.castSucc)
      have hzero : cubeSum (fun _ : Fin m → Bool => (0 : Int)) = 0 := abqcl_cubeSum_zero
      have eT : ∀ b c : Bool, (b && (c == c)) = b := by intro b c; cases b <;> cases c <;> rfl
      have eF : ∀ b c : Bool, (b && (c == !c)) = false := by intro b c; cases b <;> cases c <;> rfl
      cases hw : w (Fin.last m)
      · have e2 : ∀ b : Bool, (b && (true == false)) = false := fun b => eF b true
        simp only [eT, e2, Bool.false_eq_true, ↓reduceIte]
        rw [ih, hzero]; rfl
      · have e2 : ∀ b : Bool, (b && (false == true)) = false := fun b => eF b false
        simp only [eT, e2, Bool.false_eq_true, ↓reduceIte]
        rw [ih, hzero]; rfl

/-- `f_YES(u, v) = 1` iff `(u, v) ∈ S_M^⊥ \ {0}`, i.e. `u = M^T v` and `v ≠ 0`. -/
def abqcl_fYes {m : Nat} (M : Fin m → Fin m → Bool) (u v : Fin m → Bool) : Bool :=
  abqcl_bitEqB u (abqcl_graphMulT M v) && !(abqcl_bitEqB v (fun _ => false))

/-- `|S_M^⊥ \ {0}| = 2^m - 1` for every `M`. -/
theorem abqcl_fYes_count {m : Nat} (M : Fin m → Fin m → Bool) :
    cubeSum (fun v => cubeSum (fun u => if abqcl_fYes M u v then (1 : Int) else 0)) = 2 ^ m - 1 := by
  have hinner : ∀ v : Fin m → Bool,
      cubeSum (fun u => if abqcl_fYes M u v then (1 : Int) else 0) =
        1 - (if abqcl_bitEqB v (fun _ => false) then 1 else 0) := by
    intro v
    unfold abqcl_fYes
    cases hv : abqcl_bitEqB v (fun _ => false)
    · simp only [Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
      rw [abqcl_cubeSum_point]; rfl
    · simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, ↓reduceIte]
      exact abqcl_cubeSum_zero
  rw [show (fun v => cubeSum (fun u => if abqcl_fYes M u v then (1 : Int) else 0)) =
      fun v => 1 - (if abqcl_bitEqB v (fun _ => false) then 1 else 0) from funext hinner,
    cubeSum_sub, cubeSum_const_one, abqcl_cubeSum_point]

/-- `QNC^0` acceptance numerator: `∑_{(u,v)} |∑_x (-1)^{(u,v)·(x, Mx)}|^2 f(u, v)`, so that the
    acceptance probability of `H^{⊗2m}`-sampling a coset state of `S_M` and querying `f` is this
    number divided by `2^{3m}`. -/
def abqcl_qnc0AcceptNumer {m : Nat} (M : Fin m → Fin m → Bool)
    (f : (Fin m → Bool) → (Fin m → Bool) → Bool) : Int :=
  cubeSum (fun v => cubeSum (fun u =>
    abqcl_graphFourier M u v * abqcl_graphFourier M u v * (if f u v then 1 else 0)))

/-- **Exact `QNC^0` Dual-Subspace Acceptance (`abqcl_dual_subspace_qnc0_exact`)**: for every
    `M ∈ 𝔽₂^{m×m}`, the acceptance numerator is `2^{2m} (2^m - 1)` for `f_YES` (probability
    exactly `1 - 2^{-m}`) and `0` for `f_NO`. -/
theorem abqcl_dual_subspace_qnc0_exact {m : Nat} (M : Fin m → Fin m → Bool) :
    abqcl_qnc0AcceptNumer M (abqcl_fYes M) = 2 ^ m * 2 ^ m * (2 ^ m - 1) ∧
    abqcl_qnc0AcceptNumer M (fun _ _ => false) = 0 := by
  refine ⟨?_, ?_⟩
  · have hpt : ∀ u v : Fin m → Bool,
        abqcl_graphFourier M u v * abqcl_graphFourier M u v * (if abqcl_fYes M u v then 1 else 0) =
          2 ^ m * 2 ^ m * (if abqcl_fYes M u v then (1 : Int) else 0) := by
      intro u v
      cases hf : abqcl_fYes M u v
      · simp only [Bool.false_eq_true, ↓reduceIte, Int.mul_zero]
      · have hu : abqcl_bitEqB u (abqcl_graphMulT M v) = true := by
          unfold abqcl_fYes at hf
          cases h1 : abqcl_bitEqB u (abqcl_graphMulT M v)
          · rw [h1, Bool.false_and] at hf; cases hf
          · rfl
        rw [(abqcl_dual_subspace_fourier M u v).1 ((abqcl_bitEqB_iff _ _).mp hu)]
    unfold abqcl_qnc0AcceptNumer
    simp only [hpt]
    rw [show (fun v : Fin m → Bool => cubeSum (fun u =>
        2 ^ m * 2 ^ m * (if abqcl_fYes M u v then (1 : Int) else 0))) =
        fun v => 2 ^ m * 2 ^ m * cubeSum (fun u => if abqcl_fYes M u v then (1 : Int) else 0)
      from funext fun v => cubeSum_mul_left _ _,
      cubeSum_mul_left, abqcl_fYes_count]
  · unfold abqcl_qnc0AcceptNumer
    simp only [Bool.false_eq_true, ↓reduceIte, Int.mul_zero]
    rw [show (fun _ : Fin m → Bool => cubeSum (fun _ : Fin m → Bool => (0 : Int))) =
        fun _ => (0 : Int) from funext fun _ => abqcl_cubeSum_zero]
    exact abqcl_cubeSum_zero

theorem abqcl_cubeSum_absLe {R : Type} [LinearOrderedCommRing R] :
    ∀ {N : Nat} (g b : (Fin N → Bool) → R), (∀ x, absLe (g x) (b x)) →
      absLe (cubeSum g) (cubeSum b)
  | 0, _, _, h => h _
  | N + 1, g, b, h => by
      simp only [cubeSum]
      exact absLe_add (abqcl_cubeSum_absLe _ _ (fun x => h _)) (abqcl_cubeSum_absLe _ _ (fun x => h _))

/-- **One-Query `DQC_1` Trace Bias on the Dual-Subspace Oracle
    (`abqcl_dual_subspace_dqc1_bias_sq_le`)**: let `q(u, v) = ⟨u, v| Q |u, v⟩` be the diagonal of
    any `2m`-qubit trace test `Q` with `|q| ≤ 1` (e.g. any unitary). Then for every `M`
    1. `Tr(Q D_YES) - Tr(Q D_NO) = -2 ∑_{(u,v) ∈ S_M^⊥ \ 0} q(u, v)` with `D_f = diag((-1)^f)`, and
    2. `|∑_{(u,v) ∈ S_M^⊥ \ 0} q(u, v)| ≤ 2^m - 1`,
    so the normalized one-query trace difference is at most `2 (2^m - 1) / 2^{2m} < 2^{1 - m}`;
    its square is at most `4 · 2^{-2m}`. This is the diagonal one-query case; the general
    `T`-query `DQC_k` bound is `abqcl_dual_subspace_dqck_T_query_lower_bound`. -/
theorem abqcl_dual_subspace_dqc1_bias_sq_le {R : Type} [LinearOrderedCommRing R] {m : Nat}
    (M : Fin m → Fin m → Bool) (q : (Fin m → Bool) → (Fin m → Bool) → R)
    (hq : ∀ u v, absLe (q u v) 1) :
    cubeSum (fun v => cubeSum (fun u => q u v * (if abqcl_fYes M u v then -1 else 1))) -
        cubeSum (fun v => cubeSum (fun u => q u v)) =
      -((1 + 1) * cubeSum (fun v => cubeSum (fun u =>
        (if abqcl_fYes M u v then (1 : R) else 0) * q u v))) ∧
    absLe (cubeSum (fun v => cubeSum (fun u => (if abqcl_fYes M u v then (1 : R) else 0) * q u v)))
      (intCast ((2 : Int) ^ m - 1)) := by
  refine ⟨?_, ?_⟩
  · rw [← cubeSum_sub, ← cubeSum_mul_left, ← cubeSum_neg]
    congr 1; funext v
    rw [← cubeSum_sub, ← cubeSum_mul_left, ← cubeSum_neg]
    congr 1; funext u
    cases abqcl_fYes M u v <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> poly_ring_r
  · have hbound := abqcl_cubeSum_absLe
      (fun v => cubeSum (fun u => (if abqcl_fYes M u v then (1 : R) else 0) * q u v))
      (fun v => cubeSum (fun u => if abqcl_fYes M u v then (1 : R) else 0))
      (fun v => abqcl_cubeSum_absLe _ _ (fun u => by
        cases abqcl_fYes M u v
        · simp only [Bool.false_eq_true, ↓reduceIte, zero_mul]; exact absLe_refl_zero
        · simp only [↓reduceIte, one_mul]; exact hq u v))
    have hcount : cubeSum (fun v => cubeSum (fun u => if abqcl_fYes M u v then (1 : R) else 0)) =
        intCast ((2 : Int) ^ m - 1) := by
      rw [← abqcl_fYes_count M, abqcl_intCast_cubeSum]
      congr 1; funext v
      rw [abqcl_intCast_cubeSum]
      congr 1; funext u
      cases abqcl_fYes M u v
      · rfl
      · exact intCast_one.symm
    rw [hcount] at hbound
    exact hbound

end DualSubspaceOracle

/-! #### `T`-Query `DQC_k` Lower Bound for the Dual-Subspace Oracle

  A `T`-query `DQC_k` circuit acts on `2^k` clean dimensions, the `2m`-qubit oracle register
  (indexed as `Fin (2^m * 2^m)`, pairs `(u, v)`), and a `d`-dimensional maximally mixed workspace.
  Between phase queries `D_f = I ⊗ diag((-1)^{f(u,v)}) ⊗ I` it applies arbitrary orthogonal maps,
  which already include any number of queries to the coset oracle and any dependence on `M`.
  The telescoping hybrid plus Frobenius Cauchy–Schwarz bounds the trace difference between
  `f_YES` and `f_NO`. -/

section DQCkMultiQueryLowerBound

open CommRingOps LinearOrderedCommRing

variable {R : Type} [LinearOrderedCommRing R]

/-- Diagonal matrix. -/
def abqcl_diagMat {n : Nat} (g : Fin n → R) : Mat n n R := fun i j => if i = j then g i else 0

theorem abqcl_diagMat_mul {n : Nat} (g h : Fin n → R) :
    matMul (abqcl_diagMat g) (abqcl_diagMat h) = abqcl_diagMat (fun i => g i * h i) := by
  funext i j
  simp only [matMul, abqcl_diagMat]
  rw [finSum_eq_single i (fun l hl => by
    have hne : ¬ i = l := fun e => hl e.symm
    simp only [hne, ↓reduceIte, zero_mul])]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]
  · simp only [hij, ↓reduceIte, mul_zero]

theorem abqcl_diagMat_transpose {n : Nat} (g : Fin n → R) :
    transpose (abqcl_diagMat g) = abqcl_diagMat g := by
  funext i j
  simp only [transpose, abqcl_diagMat]
  by_cases hij : i = j
  · subst hij; rfl
  · have hji : ¬ j = i := fun e => hij e.symm
    simp only [hij, hji, ↓reduceIte]

theorem abqcl_diagMat_sub {n : Nat} (g h : Fin n → R) :
    matSub (abqcl_diagMat g) (abqcl_diagMat h) = abqcl_diagMat (fun i => g i - h i) := by
  funext i j
  simp only [matSub, abqcl_diagMat]
  by_cases hij : i = j
  · simp only [hij, ↓reduceIte]
  · simp only [hij, ↓reduceIte]; exact sub_self 0

theorem abqcl_frobNormSq_diagMat {n : Nat} (g : Fin n → R) :
    frobNormSq (abqcl_diagMat g) = finSum (fun i => g i * g i) := by
  unfold frobNormSq
  refine finSum_congr (fun i => ?_)
  rw [finSum_eq_single i (fun j hj => by
    have hne : ¬ i = j := fun e => hj e.symm
    simp only [abqcl_diagMat, hne, ↓reduceIte, mul_zero])]
  simp only [abqcl_diagMat, ↓reduceIte]

theorem abqcl_transpose_matSub {m n : Nat} (A B : Mat m n R) :
    transpose (matSub A B) = matSub (transpose A) (transpose B) := rfl

theorem abqcl_le_of_sub_eq {x y z : R} (h : y - x = z) (hz : le 0 z) : le x y := by
  rw [le_iff_sub_nonneg_bp, h]; exact hz

theorem abqcl_matSub_matKron_id_left {n mC nC : Nat} (B C : Mat mC nC R) :
    matSub (matKron (matId n) B) (matKron (matId n) C) = matKron (matId n) (matSub B C) := by
  apply mat_prod_ext; intro i τ1 j τ2
  simp only [matSub, matKron_encodePair]; exact (mul_sub _ _ _).symm

/-- Phase `(-1)^{f(u, v)}` on the oracle register `Fin (2^m * 2^m)`. -/
def abqcl_oraclePhase (m : Nat) (f : (Fin m → Bool) → (Fin m → Bool) → Bool) :
    Fin (2 ^ m * 2 ^ m) → R :=
  fun a => if f (basisBits (splitIdx a).1) (basisBits (splitIdx a).2) then -1 else 1

/-- Lifted phase oracle `I_{2^k} ⊗ diag((-1)^f) ⊗ I_d`. -/
def abqcl_liftPhaseOracle (k m d : Nat) (f : (Fin m → Bool) → (Fin m → Bool) → Bool) :
    Mat (2 ^ k * ((2 ^ m * 2 ^ m) * d)) (2 ^ k * ((2 ^ m * 2 ^ m) * d)) R :=
  matKron (matId (2 ^ k)) (matKron (abqcl_diagMat (abqcl_oraclePhase m f)) (matId d))

theorem abqcl_liftPhaseOracle_symm (k m d : Nat) (f : (Fin m → Bool) → (Fin m → Bool) → Bool) :
    transpose (abqcl_liftPhaseOracle (R := R) k m d f) = abqcl_liftPhaseOracle k m d f := by
  unfold abqcl_liftPhaseOracle
  rw [transpose_matKron, transpose_matKron, transpose_matId, transpose_matId,
    abqcl_diagMat_transpose]

theorem abqcl_liftPhaseOracle_orth (k m d : Nat) (f : (Fin m → Bool) → (Fin m → Bool) → Bool) :
    IsOrthogonalMat (abqcl_liftPhaseOracle (R := R) k m d f) := by
  have hD : IsOrthogonalMat (abqcl_diagMat (abqcl_oraclePhase (R := R) m f)) := by
    have hsq : matMul (abqcl_diagMat (abqcl_oraclePhase (R := R) m f))
        (abqcl_diagMat (abqcl_oraclePhase m f)) = matId (2 ^ m * 2 ^ m) := by
      rw [abqcl_diagMat_mul]
      funext i j
      simp only [abqcl_diagMat, matId, abqcl_oraclePhase]
      by_cases hij : i = j
      · simp only [hij, ↓reduceIte]
        split
        · rw [neg_mul_neg, one_mul]
        · exact one_mul 1
      · simp only [hij, ↓reduceIte]
    exact ⟨by rw [abqcl_diagMat_transpose, hsq], by rw [abqcl_diagMat_transpose, hsq]⟩
  exact matKron_orthogonal (isOrthogonalMat_id _) (matKron_orthogonal hD (isOrthogonalMat_id _))

theorem abqcl_liftPhaseOracle_false (k m d : Nat) :
    abqcl_liftPhaseOracle (R := R) k m d (fun _ _ => false) =
      matId (2 ^ k * ((2 ^ m * 2 ^ m) * d)) := by
  unfold abqcl_liftPhaseOracle
  have h1 : abqcl_diagMat (abqcl_oraclePhase (R := R) m (fun _ _ => false)) =
      matId (2 ^ m * 2 ^ m) := rfl
  rw [h1, matKron_id, matKron_id]

/-- `T`-step query product `U_{T-1} D U_{T-2} D ⋯ U_0 D U_init`. -/
def abqcl_queryProd {D : Nat} : (T : Nat) → (Fin T → Mat D D R) → Mat D D R → Mat D D R → Mat D D R
  | 0, _, _, U0 => U0
  | T + 1, U, Dor, U0 =>
      matMul (U (Fin.last T)) (matMul Dor (abqcl_queryProd T (fun t => U t.castSucc) Dor U0))

theorem abqcl_queryProd_orth {D : Nat} : ∀ (T : Nat) (U : Fin T → Mat D D R) (Dor U0 : Mat D D R),
    (∀ t, IsOrthogonalMat (U t)) → IsOrthogonalMat Dor → IsOrthogonalMat U0 →
      IsOrthogonalMat (abqcl_queryProd T U Dor U0)
  | 0, _, _, _, _, _, h0 => h0
  | T + 1, _, Dor, U0, hU, hD, h0 =>
      isOrthogonalMat_mul (hU _) (isOrthogonalMat_mul hD
        (abqcl_queryProd_orth T _ Dor U0 (fun _ => hU _) hD h0))

/-- Append `x` after `f` (a `Fin.snoc` with elementary evaluation lemmas). -/
def abqcl_finSnoc {α : Type} {T : Nat} (f : Fin T → α) (x : α) : Fin (T + 1) → α :=
  fun t => if h : t.val < T then f ⟨t.val, h⟩ else x

theorem abqcl_finSnoc_castSucc {α : Type} {T : Nat} (f : Fin T → α) (x : α) (t : Fin T) :
    abqcl_finSnoc f x t.castSucc = f t := by
  show (if h : t.val < T then f ⟨t.val, h⟩ else x) = f t
  simp only [t.isLt, ↓reduceDIte]

theorem abqcl_finSnoc_last {α : Type} {T : Nat} (f : Fin T → α) (x : α) :
    abqcl_finSnoc f x (Fin.last T) = x := by
  show (if h : T < T then f ⟨T, h⟩ else x) = x
  simp only [Nat.lt_irrefl, ↓reduceDIte]

/-- **Telescoping hybrid**: `C(D_Y) - C(I) = ∑_t A_t (D_Y - I) B_t` with orthogonal `A_t, B_t`. -/
theorem abqcl_queryProd_telescope {D : Nat} :
    ∀ (T : Nat) (U : Fin T → Mat D D R) (DY U0 : Mat D D R),
      (∀ t, IsOrthogonalMat (U t)) → IsOrthogonalMat DY → IsOrthogonalMat U0 →
      ∃ A B : Fin T → Mat D D R, (∀ t, IsOrthogonalMat (A t)) ∧ (∀ t, IsOrthogonalMat (B t)) ∧
        matSub (abqcl_queryProd T U DY U0) (abqcl_queryProd T U (matId D) U0) =
          matFinSum (fun t => matMul (A t) (matMul (matSub DY (matId D)) (B t)))
  | 0, _, _, U0, _, _, _ => by
      refine ⟨fun t => t.elim0, fun t => t.elim0, fun t => t.elim0, fun t => t.elim0, ?_⟩
      funext i j
      exact sub_self (U0 i j)
  | T + 1, U, DY, U0, hU, hD, h0 => by
      obtain ⟨A, B, hA, hB, hIH⟩ :=
        abqcl_queryProd_telescope T (fun t => U t.castSucc) DY U0 (fun t => hU _) hD h0
      let V := U (Fin.last T)
      let PY := abqcl_queryProd T (fun t => U t.castSucc) DY U0
      let PN := abqcl_queryProd T (fun t => U t.castSucc) (matId D) U0
      let A' : Fin (T + 1) → Mat D D R := abqcl_finSnoc (fun t => matMul V (A t)) V
      let B' : Fin (T + 1) → Mat D D R := abqcl_finSnoc B PY
      refine ⟨A', B', fun t => ?_, fun t => ?_, ?_⟩
      · simp only [A', abqcl_finSnoc]
        split
        · exact isOrthogonalMat_mul (hU _) (hA _)
        · exact hU _
      · simp only [B', abqcl_finSnoc]
        split
        · exact hB _
        · exact abqcl_queryProd_orth T _ DY U0 (fun _ => hU _) hD h0
      · show matSub (matMul V (matMul DY PY)) (matMul V (matMul (matId D) PN)) = _
        have hsplit : matFinSum (fun t => matMul (A' t) (matMul (matSub DY (matId D)) (B' t))) =
            matAdd (matFinSum (fun t : Fin T => matMul (A' t.castSucc)
              (matMul (matSub DY (matId D)) (B' t.castSucc))))
              (matMul (A' (Fin.last T)) (matMul (matSub DY (matId D)) (B' (Fin.last T)))) := rfl
        rw [hsplit]
        simp only [A', B', abqcl_finSnoc_castSucc, abqcl_finSnoc_last]
        rw [matMul_id_left, ← matMul_sub_right]
        have hinner : matSub (matMul DY PY) PN =
            matAdd (matMul (matSub DY (matId D)) PY) (matSub PY PN) := by
          rw [matMul_sub_left, matMul_id_left]
          funext i j; simp only [matAdd, matSub]; poly_ring_r
        rw [hinner, hIH, matMul_add_right, matMul_matFinSum_right]
        have hcomm : ∀ (X Y : Mat D D R), matAdd X Y = matAdd Y X :=
          fun X Y => funext fun i => funext fun j => add_comm _ _
        rw [hcomm]
        congr 1
        congr 1
        funext t
        rw [matMul_assoc]

/-- Frobenius norm is invariant under orthogonal multiplication on either side. -/
theorem abqcl_frob_orth_left {D : Nat} {P : Mat D D R} (hP : IsOrthogonalMat P) (X : Mat D D R) :
    frobNormSq (matMul P X) = frobNormSq X := by
  rw [frobNormSq_eq_trace_transpose_mul, frobNormSq_eq_trace_transpose_mul, transpose_matMul,
    matMul_assoc, ← matMul_assoc (transpose P) P X, hP.1, matMul_id_left]

theorem abqcl_frob_orth_right {D : Nat} {Q : Mat D D R} (hQ : IsOrthogonalMat Q) (X : Mat D D R) :
    frobNormSq (matMul X Q) = frobNormSq X := by
  rw [frobNormSq_eq_trace_transpose_mul, frobNormSq_eq_trace_transpose_mul, transpose_matMul,
    matMul_assoc, matTrace_mul_comm, matMul_assoc, matMul_assoc, hQ.2, matMul_id_right]

/-- Single hybrid term: `(Tr(Δ P Pz Q))^2 ≤ ‖Δ‖_F^2 ‖Pz‖_F^2` for symmetric `Δ`, orthogonal `P, Q`. -/
theorem abqcl_trace_sandwich_sq_le {D : Nat} (Δ Pz P Q : Mat D D R) (hΔ : transpose Δ = Δ)
    (hP : IsOrthogonalMat P) (hQ : IsOrthogonalMat Q) :
    le (matTrace (matMul Δ (matMul P (matMul Pz Q))) * matTrace (matMul Δ (matMul P (matMul Pz Q))))
      (frobNormSq Δ * frobNormSq Pz) := by
  have h := matTrace_mul_sq_le_frob_of_symm Δ (matMul P (matMul Pz Q)) hΔ
  rwa [abqcl_frob_orth_left hP, abqcl_frob_orth_right hQ] at h

theorem abqcl_conj_diff {D : Nat} (P Q Pz : Mat D D R) :
    matSub (matMul P (matMul Pz (transpose P))) (matMul Q (matMul Pz (transpose Q))) =
      matAdd (matMul (matSub P Q) (matMul Pz (transpose P)))
        (matMul Q (matMul Pz (transpose (matSub P Q)))) := by
  rw [matMul_sub_left, show transpose (matSub P Q) = matSub (transpose P) (transpose Q) from rfl,
    matMul_sub_right, matMul_sub_right]
  funext i j; simp only [matAdd, matSub]; poly_ring_r

/-- `(∑_{t < T} a_t)^2 ≤ T · T · K` when every `a_t^2 ≤ K`. -/
theorem abqcl_sum_sq_le {T : Nat} (a : Fin T → R) (K : R) (h : ∀ t, le (a t * a t) K) :
    le (finSum a * finSum a) (natCast T * (natCast T * K)) := by
  have hcs := finSum_cauchy_schwarz (fun _ : Fin T => (1 : R)) a
  simp only [one_mul] at hcs
  rw [finSum_one] at hcs
  refine le_trans hcs (mul_le_mul_of_nonneg_left_bp (natCast_nonneg_bp T) ?_)
  have hle := finSum_le_bp (f := fun t => a t * a t) (g := fun _ => K) h
  rwa [finSum_const] at hle

theorem abqcl_add_sq_le (x y : R) :
    le ((x + y) * (x + y)) (natCast 2 * (x * x) + natCast 2 * (y * y)) := by
  rw [le_iff_sub_nonneg_bp]
  have h2 : (natCast 2 : R) = 1 + 1 := by
    show natCast (0 + 1 + 1) = (1 : R) + 1
    rw [natCast_succ, natCast_succ, natCast_zero, zero_add]
  rw [h2, show (1 + 1) * (x * x) + (1 + 1) * (y * y) - (x + y) * (x + y) = (x - y) * (x - y) by
    poly_ring_r]
  exact mul_self_nonneg _

theorem abqcl_natCast_four : (natCast 4 : R) = 1 + 1 + 1 + 1 := by
  show natCast (0 + 1 + 1 + 1 + 1) = (1 : R) + 1 + 1 + 1
  rw [natCast_succ, natCast_succ, natCast_succ, natCast_succ, natCast_zero, zero_add]

/-- Exact count `|S_M^⊥ \ 0| = 2^m - 1` on the indexed oracle register. -/
theorem abqcl_fYes_indexCount {m : Nat} (M : Fin m → Fin m → Bool) :
    finSum (fun a : Fin (2 ^ m * 2 ^ m) =>
      if abqcl_fYes M (basisBits (splitIdx a).1) (basisBits (splitIdx a).2) then (1 : R) else 0) =
      natCast (2 ^ m) - 1 := by
  rw [finSum_prod_encodePair]
  simp only [splitIdx_encodePair]
  rw [finSum_comm]
  have hinner : ∀ iv : Fin (2 ^ m),
      finSum (fun iu : Fin (2 ^ m) =>
        if abqcl_fYes M (basisBits iu) (basisBits iv) then (1 : R) else 0) =
        1 - (if iv = basisIndex (fun _ : Fin m => false) then 1 else 0) := by
    intro iv
    by_cases hv : iv = basisIndex (fun _ : Fin m => false)
    · have hz : abqcl_bitEqB (basisBits iv) (fun _ : Fin m => false) = true := by
        rw [abqcl_bitEqB_iff, hv, basisBits_basisIndex]
      rw [ite_eq_left hv, sub_self]
      refine finSum_eq_zero (fun iu => ?_)
      have hf : abqcl_fYes M (basisBits iu) (basisBits iv) = false := by
        unfold abqcl_fYes; rw [hz, Bool.not_true, Bool.and_false]
      rw [hf]; rfl
    · have hz : abqcl_bitEqB (basisBits iv) (fun _ : Fin m => false) = false := by
        cases h : abqcl_bitEqB (basisBits iv) (fun _ : Fin m => false)
        · rfl
        · exfalso; apply hv; rw [← basisIndex_basisBits iv, (abqcl_bitEqB_iff _ _).mp h]
      rw [ite_eq_right hv, sub_zero]
      have hf : ∀ iu : Fin (2 ^ m), abqcl_fYes M (basisBits iu) (basisBits iv) =
          abqcl_bitEqB (basisBits iu) (abqcl_graphMulT M (basisBits iv)) := by
        intro iu; unfold abqcl_fYes; rw [hz, Bool.not_false, Bool.and_true]
      rw [finSum_congr (fun iu => by rw [hf iu])]
      rw [finSum_eq_single (basisIndex (abqcl_graphMulT M (basisBits iv))) (fun iu hne => by
        have hb : abqcl_bitEqB (basisBits iu) (abqcl_graphMulT M (basisBits iv)) = false := by
          cases h : abqcl_bitEqB (basisBits iu) (abqcl_graphMulT M (basisBits iv))
          · rfl
          · exfalso; apply hne; rw [← basisIndex_basisBits iu, (abqcl_bitEqB_iff _ _).mp h]
        rw [hb]; rfl)]
      have hw : abqcl_bitEqB (basisBits (basisIndex (abqcl_graphMulT M (basisBits iv))))
          (abqcl_graphMulT M (basisBits iv)) = true := by
        rw [abqcl_bitEqB_iff, basisBits_basisIndex]
      rw [hw]; rfl
  rw [finSum_congr hinner, finSum_sub, finSum_one, finSum_single]

/-- Clean projector `Π_0 = |0^k⟩⟨0^k| ⊗ I`. -/
def abqcl_cleanProj (k m d : Nat) :
    Mat (2 ^ k * ((2 ^ m * 2 ^ m) * d)) (2 ^ k * ((2 ^ m * 2 ^ m) * d)) R :=
  matKron (abqcl_zeroProjK k) (matId ((2 ^ m * 2 ^ m) * d))

theorem abqcl_frob_cleanProj (k m d : Nat) :
    frobNormSq (abqcl_cleanProj (R := R) k m d) = natCast ((2 ^ m * 2 ^ m) * d) := by
  unfold abqcl_cleanProj
  rw [frobNormSq_matKron, frobNormSq_matId]
  have h1 : frobNormSq (abqcl_zeroProjK (R := R) k) = 1 := by
    unfold frobNormSq abqcl_zeroProjK
    rw [finSum_eq_single (basisIndex (fun _ : Fin k => false)) (fun i hi => finSum_eq_zero (fun j => by
      have hne : ¬ (i = j ∧ i = basisIndex (fun _ : Fin k => false)) := fun e => hi e.2
      rw [ite_eq_right hne, mul_zero]))]
    rw [finSum_eq_single (basisIndex (fun _ : Fin k => false)) (fun j hj => by
      have hne : ¬ (basisIndex (fun _ : Fin k => false) = j ∧
          basisIndex (fun _ : Fin k => false) = basisIndex (fun _ : Fin k => false)) :=
        fun e => hj e.1.symm
      rw [ite_eq_right hne, mul_zero])]
    rw [ite_eq_left ⟨rfl, rfl⟩, mul_one]
  rw [h1, one_mul]

/-- `Δ = D_YES - I` and its Frobenius norm `4 · 2^k (2^m - 1) d`. -/
theorem abqcl_frob_oracleDelta (k m d : Nat) (M : Fin m → Fin m → Bool) :
    frobNormSq (matSub (abqcl_liftPhaseOracle (R := R) k m d (abqcl_fYes M))
      (matId (2 ^ k * ((2 ^ m * 2 ^ m) * d)))) =
      natCast (2 ^ k) * ((natCast 4 * (natCast (2 ^ m) - 1)) * natCast d) := by
  rw [← abqcl_liftPhaseOracle_false k m d]
  unfold abqcl_liftPhaseOracle
  rw [abqcl_matSub_matKron_id_left, matSub_matKron_id, abqcl_diagMat_sub, frobNormSq_matKron,
    frobNormSq_matKron, frobNormSq_matId, frobNormSq_matId, abqcl_frobNormSq_diagMat]
  congr 2
  rw [← abqcl_fYes_indexCount (R := R) M, ← finSum_mul_left]
  refine finSum_congr (fun a => ?_)
  simp only [abqcl_oraclePhase, Bool.false_eq_true, ↓reduceIte]
  rw [abqcl_natCast_four]
  split <;> poly_ring_r

theorem abqcl_oracleDelta_symm (k m d : Nat) (M : Fin m → Fin m → Bool) :
    transpose (matSub (abqcl_liftPhaseOracle (R := R) k m d (abqcl_fYes M))
      (matId (2 ^ k * ((2 ^ m * 2 ^ m) * d)))) =
      matSub (abqcl_liftPhaseOracle k m d (abqcl_fYes M)) (matId (2 ^ k * ((2 ^ m * 2 ^ m) * d))) := by
  rw [abqcl_transpose_matSub, abqcl_liftPhaseOracle_symm, transpose_matId]

/-- An arbitrary `T`-query `DQC_k` circuit on `2^k * ((2^m * 2^m) * d)` dimensions. -/
structure AbqclDQCkOracleCircuit (R : Type) [LinearOrderedCommRing R] (k m d T : Nat) where
  U_init : Mat (2 ^ k * ((2 ^ m * 2 ^ m) * d)) (2 ^ k * ((2 ^ m * 2 ^ m) * d)) R
  U_step : Fin T → Mat (2 ^ k * ((2 ^ m * 2 ^ m) * d)) (2 ^ k * ((2 ^ m * 2 ^ m) * d)) R
  init_orth : IsOrthogonalMat U_init
  step_orth : ∀ t, IsOrthogonalMat (U_step t)

/-- `C(f) = U_{T-1} D_f ⋯ U_0 D_f U_init`. -/
def AbqclDQCkOracleCircuit.eval {k m d T : Nat} (C : AbqclDQCkOracleCircuit R k m d T)
    (f : (Fin m → Bool) → (Fin m → Bool) → Bool) :
    Mat (2 ^ k * ((2 ^ m * 2 ^ m) * d)) (2 ^ k * ((2 ^ m * 2 ^ m) * d)) R :=
  abqcl_queryProd T C.U_step (abqcl_liftPhaseOracle k m d f) C.U_init

/-- Unnormalized `DQC_k` expectation `Tr(O C(f) (|0^k⟩⟨0^k| ⊗ I) C(f)^T)`; dividing by
    `2^{2m} d` gives the expectation on `|0^k⟩⟨0^k| ⊗ I / (2^{2m} d)`. -/
def abqcl_dqckTraceUnnorm {k m d T : Nat} (C : AbqclDQCkOracleCircuit R k m d T)
    (O : Mat (2 ^ k * ((2 ^ m * 2 ^ m) * d)) (2 ^ k * ((2 ^ m * 2 ^ m) * d)) R)
    (f : (Fin m → Bool) → (Fin m → Bool) → Bool) : R :=
  matTrace (matMul O (matMul (C.eval f) (matMul (abqcl_cleanProj k m d) (transpose (C.eval f)))))

/-- **`T`-Query `DQC_k` Lower Bound (`abqcl_dual_subspace_dqck_T_query_lower_bound`)**: for every
    `k, m, d, T`, every `M`, every `T`-query circuit with orthogonal steps, and every orthogonal
    observable `O`,
    `2^m (E_YES - E_NO)^2 ≤ 16 · 2^k · T^2 · (2^{2m} d)^2`.
    Normalizing by `2^{2m} d`, the distinguishing bias `Δp` obeys `2^m Δp^2 ≤ 16 · 2^k T^2`, so
    `T = Ω(2^{(m - k)/2} Δp)` phase queries are needed, while `QNC^0` decides with acceptance
    `1 - 2^{-m}` versus `0` (`abqcl_dual_subspace_qnc0_exact`). -/
theorem abqcl_dual_subspace_dqck_T_query_lower_bound {k m d T : Nat}
    (M : Fin m → Fin m → Bool) (C : AbqclDQCkOracleCircuit R k m d T)
    (O : Mat (2 ^ k * ((2 ^ m * 2 ^ m) * d)) (2 ^ k * ((2 ^ m * 2 ^ m) * d)) R)
    (hO : IsOrthogonalMat O) :
    le (natCast (2 ^ m) * ((abqcl_dqckTraceUnnorm C O (abqcl_fYes M) -
          abqcl_dqckTraceUnnorm C O (fun _ _ => false)) *
        (abqcl_dqckTraceUnnorm C O (abqcl_fYes M) - abqcl_dqckTraceUnnorm C O (fun _ _ => false))))
      (natCast 16 * natCast (2 ^ k) * (natCast T * natCast T) *
        (natCast ((2 ^ m * 2 ^ m) * d) * natCast ((2 ^ m * 2 ^ m) * d))) := by
  let Dl := 2 ^ k * ((2 ^ m * 2 ^ m) * d)
  let DY := abqcl_liftPhaseOracle (R := R) k m d (abqcl_fYes M)
  let Δ := matSub DY (matId Dl)
  let Pz := abqcl_cleanProj (R := R) k m d
  have hDY : IsOrthogonalMat DY := abqcl_liftPhaseOracle_orth k m d _
  obtain ⟨A, B, hA, hB, htel⟩ :=
    abqcl_queryProd_telescope T C.U_step DY C.U_init C.step_orth hDY C.init_orth
  let CY := C.eval (abqcl_fYes M)
  let CN := C.eval (fun _ _ => false)
  have hCN : CN = abqcl_queryProd T C.U_step (matId Dl) C.U_init := by
    show abqcl_queryProd T C.U_step (abqcl_liftPhaseOracle k m d (fun _ _ => false)) C.U_init = _
    rw [abqcl_liftPhaseOracle_false]
  have hX : matSub CY CN = matFinSum (fun t => matMul (A t) (matMul Δ (B t))) := by
    rw [hCN]; exact htel
  have hCYo : IsOrthogonalMat CY :=
    abqcl_queryProd_orth T _ DY _ C.step_orth hDY C.init_orth
  have hCNo : IsOrthogonalMat CN := by
    rw [hCN]
    exact abqcl_queryProd_orth T _ _ _ C.step_orth (isOrthogonalMat_id _) C.init_orth
  have hΔs : transpose Δ = Δ := abqcl_oracleDelta_symm k m d M
  let a : Fin T → R := fun t =>
    matTrace (matMul O (matMul (matMul (A t) (matMul Δ (B t))) (matMul Pz (transpose CY))))
  let b : Fin T → R := fun t =>
    matTrace (matMul O (matMul CN (matMul Pz (transpose (matMul (A t) (matMul Δ (B t)))))))
  -- The trace difference splits into the `2T` hybrid terms.
  have hsplit : abqcl_dqckTraceUnnorm C O (abqcl_fYes M) -
      abqcl_dqckTraceUnnorm C O (fun _ _ => false) = finSum a + finSum b := by
    show matTrace (matMul O (matMul CY (matMul Pz (transpose CY)))) -
      matTrace (matMul O (matMul CN (matMul Pz (transpose CN)))) = _
    rw [← matTrace_sub_bp, ← matMul_sub_right, abqcl_conj_diff, hX, matMul_add_right,
      matTrace_add_bp, matMul_matFinSum_left, matMul_matFinSum_right, matTrace_matFinSum_bp]
    congr 1
    rw [show transpose (matFinSum (fun t => matMul (A t) (matMul Δ (B t)))) =
        matFinSum (fun t => transpose (matMul (A t) (matMul Δ (B t)))) from rfl,
      matMul_matFinSum_right, matMul_matFinSum_right, matMul_matFinSum_right,
      matTrace_matFinSum_bp]
  let K := frobNormSq Δ * frobNormSq Pz
  have ha : ∀ t, le (a t * a t) K := by
    intro t
    have heq : a t = matTrace (matMul Δ (matMul (B t)
        (matMul Pz (matMul (transpose CY) (matMul O (A t)))))) := by
      show matTrace (matMul O (matMul (matMul (A t) (matMul Δ (B t)))
        (matMul Pz (transpose CY)))) = _
      calc matTrace (matMul O (matMul (matMul (A t) (matMul Δ (B t))) (matMul Pz (transpose CY))))
          = matTrace (matMul (matMul (matMul (A t) (matMul Δ (B t))) (matMul Pz (transpose CY))) O) :=
            matTrace_mul_comm _ _
        _ = matTrace (matMul (A t) (matMul Δ (matMul (B t)
              (matMul Pz (matMul (transpose CY) O))))) := by simp only [matMul_assoc]
        _ = matTrace (matMul (matMul Δ (matMul (B t) (matMul Pz (matMul (transpose CY) O)))) (A t)) :=
            matTrace_mul_comm _ _
        _ = _ := by simp only [matMul_assoc]
    rw [heq]
    exact abqcl_trace_sandwich_sq_le Δ Pz (B t) _ hΔs (hB t)
      (isOrthogonalMat_mul (isOrthogonalMat_transpose hCYo) (isOrthogonalMat_mul hO (hA t)))
  have hb : ∀ t, le (b t * b t) K := by
    intro t
    have heq : b t = matTrace (matMul Δ (matMul (matMul (transpose (A t)) (matMul O CN))
        (matMul Pz (transpose (B t))))) := by
      show matTrace (matMul O (matMul CN (matMul Pz (transpose (matMul (A t) (matMul Δ (B t))))))) = _
      rw [transpose_matMul, transpose_matMul, hΔs]
      calc matTrace (matMul O (matMul CN (matMul Pz
            (matMul (matMul (transpose (B t)) Δ) (transpose (A t))))))
          = matTrace (matMul (matMul CN (matMul Pz
              (matMul (matMul (transpose (B t)) Δ) (transpose (A t))))) O) := matTrace_mul_comm _ _
        _ = matTrace (matMul (matMul CN (matMul Pz (transpose (B t))))
              (matMul Δ (matMul (transpose (A t)) O))) := by simp only [matMul_assoc]
        _ = matTrace (matMul (matMul Δ (matMul (transpose (A t)) O))
              (matMul CN (matMul Pz (transpose (B t))))) := matTrace_mul_comm _ _
        _ = _ := by simp only [matMul_assoc]
    rw [heq]
    exact abqcl_trace_sandwich_sq_le Δ Pz _ (transpose (B t)) hΔs
      (isOrthogonalMat_mul (isOrthogonalMat_transpose (hA t)) (isOrthogonalMat_mul hO hCNo))
      (isOrthogonalMat_transpose (hB t))
  -- `(∑a + ∑b)^2 ≤ 2 (∑a)^2 + 2 (∑b)^2 ≤ 4 T^2 K`.
  have hbound := le_trans (abqcl_add_sq_le (finSum a) (finSum b))
    (add_le_add_bp (mul_le_mul_of_nonneg_left_bp (natCast_nonneg_bp 2) (abqcl_sum_sq_le a K ha))
      (mul_le_mul_of_nonneg_left_bp (natCast_nonneg_bp 2) (abqcl_sum_sq_le b K hb)))
  rw [← hsplit] at hbound
  have hK : K = natCast (2 ^ k) * ((natCast 4 * (natCast (2 ^ m) - 1)) * natCast d) *
      natCast ((2 ^ m * 2 ^ m) * d) := by
    show frobNormSq Δ * frobNormSq Pz = _
    rw [abqcl_frob_oracleDelta, abqcl_frob_cleanProj]
  rw [hK] at hbound
  refine le_trans (mul_le_mul_of_nonneg_left_bp (natCast_nonneg_bp _) hbound) ?_
  have h16 : (natCast 16 : R) = natCast 4 * natCast 4 := by
    rw [← natCast_mul]
  have h2 : (natCast 2 : R) + natCast 2 = natCast 4 := by
    rw [← natCast_add]
  have hN : (natCast ((2 ^ m * 2 ^ m) * d) : R) = natCast (2 ^ m) * natCast (2 ^ m) * natCast d := by
    rw [natCast_mul, natCast_mul]
  refine abqcl_le_of_sub_eq (z := natCast 4 * natCast 4 * natCast (2 ^ k) * (natCast T * natCast T) *
      (natCast (2 ^ m) * natCast (2 ^ m) * natCast d) * (natCast (2 ^ m) * natCast d)) ?_ ?_
  · rw [h16, hN, ← h2]; poly_ring_r
  · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (natCast_nonneg_bp 4)
      (natCast_nonneg_bp 4)) (natCast_nonneg_bp _)) (mul_nonneg (natCast_nonneg_bp T)
      (natCast_nonneg_bp T))) (mul_nonneg (mul_nonneg (natCast_nonneg_bp _) (natCast_nonneg_bp _))
      (natCast_nonneg_bp d))) (mul_nonneg (natCast_nonneg_bp _) (natCast_nonneg_bp d))

end DQCkMultiQueryLowerBound

/-! #### Gate-Level `QNC^0` Coset Sampling for the Dual-Subspace Oracle

  Registers: `(x, y) ∈ Fin (2^m * 2^m)` (the `2m` query qubits) and `z ∈ Fin (2^m)`. The circuit is
  `(H^{⊗2m} ⊗ I) U_g (H^{⊗2m} ⊗ I) |0^{2m}⟩ |0^m⟩` with the coset oracle
  `U_g |x, y, z⟩ = |x, y, z ⊕ y ⊕ M x⟩` (`g` is constant exactly on cosets of `S_M`). -/

section DualSubspaceQNC0Circuit

open CommRingOps

variable {R : Type} [CommRingOps R]

theorem abqcl_finSum_basisBits_eq_cubeSum {n : Nat} (F : (Fin n → Bool) → R) :
    finSum (fun idx : Fin (2 ^ n) => F (basisBits idx)) = cubeSum F := by
  rw [cubeSum_eq_finSum]
  let π : Fin (2 ^ n) → Fin (2 ^ n) := fun l => encodeBits (basisBits l)
  let τ : Fin (2 ^ n) → Fin (2 ^ n) := fun k => basisIndex (decodeBits k)
  have hcongr : (fun idx : Fin (2 ^ n) => F (basisBits idx)) =
      (fun idx => F (decodeBits (π idx))) := by
    funext idx; dsimp only [π]; rw [decodeBits_encodeBits]
  rw [hcongr]
  exact finSum_bijection π τ
    (fun l => by dsimp only [π, τ]; rw [decodeBits_encodeBits, basisIndex_basisBits])
    (fun k => by dsimp only [π, τ]; rw [basisBits_basisIndex, encodeBits_decodeBits])
    (fun idx => F (decodeBits idx))

theorem abqcl_walshChar_zero_right {m : Nat} (x : Fin m → Bool) :
    walshChar x (fun _ : Fin m => false) = 1 := by
  rw [walshChar_symm, walshChar_zero_left]

theorem abqcl_walshChar_sq {m : Nat} (v z : Fin m → Bool) : walshChar v z * walshChar v z = 1 := by
  rw [walshChar_mul]
  rw [show (fun k => xor (v k) (v k)) = fun _ : Fin m => false from funext fun k => Bool.xor_self _]
  exact walshChar_zero_left z

/-- Hadamard transform on the `2m` query qubits, `2^{-m} (-1)^{x · x' ⊕ y · y'}`. -/
def abqcl_hadamard2m (inv2 : R) (m : Nat) : Mat (2 ^ m * 2 ^ m) (2 ^ m * 2 ^ m) R := fun a b =>
  abqcl_invPow inv2 m * intCast (walshChar (basisBits (splitIdx a).1) (basisBits (splitIdx b).1) *
    walshChar (basisBits (splitIdx a).2) (basisBits (splitIdx b).2))

/-- Character orthogonality on index sums: `∑_b (-1)^{a · b ⊕ c · b} = 2^m [a = c]`. -/
theorem abqcl_index_walsh_orth {m : Nat} (a c : Fin (2 ^ m)) :
    finSum (fun b : Fin (2 ^ m) =>
      (intCast (walshChar (basisBits a) (basisBits b) * walshChar (basisBits b) (basisBits c)) : R)) =
      if a = c then intCast ((2 : Int) ^ m) else 0 := by
  rw [abqcl_finSum_basisBits_eq_cubeSum (fun y =>
      (intCast (walshChar (basisBits a) y * walshChar y (basisBits c)) : R)),
    ← abqcl_intCast_cubeSum]
  rw [show (fun y => walshChar (basisBits a) y * walshChar y (basisBits c)) =
      fun y => walshChar (fun k => xor (basisBits a k) (basisBits c k)) y from
    funext fun y => by rw [walshChar_symm y, walshChar_mul]]
  by_cases hac : a = c
  · subst hac
    simp only [Bool.xor_self, ↓reduceIte]
    rw [show (fun y : Fin m → Bool => walshChar (fun _ : Fin m => false) y) = fun _ => (1 : Int)
      from funext fun y => walshChar_zero_left y, cubeSum_const_one]
  · simp only [hac, ↓reduceIte]
    rw [cubeSum_walshChar_eq_zero_of_ne_zero, intCast_zero]
    intro e; apply hac
    rw [← basisIndex_basisBits a, ← basisIndex_basisBits c]
    congr 1; funext k
    have hk := congrFun e k
    cases h1 : basisBits a k <;> cases h2 : basisBits c k <;> simp_all

/-- `H^{⊗2m}` is an orthogonal involution. -/
theorem abqcl_hadamard2m_sq (inv2 : R) (h2 : inv2 + inv2 = 1) (m : Nat) :
    matMul (abqcl_hadamard2m inv2 m) (abqcl_hadamard2m inv2 m) = matId (2 ^ m * 2 ^ m) := by
  apply mat_prod_ext; intro a1 a2 c1 c2
  simp only [matMul, abqcl_hadamard2m, matId, splitIdx_encodePair]
  rw [finSum_prod_encodePair]
  simp only [splitIdx_encodePair]
  have hfac : ∀ b1 b2 : Fin (2 ^ m),
      abqcl_invPow inv2 m * intCast (walshChar (basisBits a1) (basisBits b1) *
          walshChar (basisBits a2) (basisBits b2)) *
        (abqcl_invPow inv2 m * intCast (walshChar (basisBits b1) (basisBits c1) *
          walshChar (basisBits b2) (basisBits c2))) =
      abqcl_invPow inv2 m * abqcl_invPow inv2 m *
        ((intCast (walshChar (basisBits a1) (basisBits b1) * walshChar (basisBits b1) (basisBits c1)) : R) *
          intCast (walshChar (basisBits a2) (basisBits b2) * walshChar (basisBits b2) (basisBits c2))) := by
    intro b1 b2
    simp only [intCast_mul]; poly_ring_r
  simp only [hfac]
  rw [finSum_congr (fun b1 => finSum_mul_left _ _), finSum_mul_left]
  rw [finSum_congr (fun b1 => finSum_mul_left _ _), finSum_mul_right, abqcl_index_walsh_orth,
    abqcl_index_walsh_orth]
  have hinv := abqcl_invPow_mul_two_pow inv2 h2 m
  have hpair : (encodePair (a1, a2) = encodePair (c1, c2)) ↔ (a1 = c1 ∧ a2 = c2) := by
    constructor
    · intro e
      have := congrArg splitIdx e
      simp only [splitIdx_encodePair, Prod.mk.injEq] at this
      exact this
    · rintro ⟨rfl, rfl⟩; rfl
  by_cases h1 : a1 = c1 <;> by_cases h2' : a2 = c2
  · subst h1; subst h2'
    simp only [↓reduceIte]
    calc abqcl_invPow inv2 m * abqcl_invPow inv2 m *
          (intCast ((2 : Int) ^ m) * intCast ((2 : Int) ^ m))
        = (abqcl_invPow inv2 m * intCast ((2 : Int) ^ m)) *
            (abqcl_invPow inv2 m * intCast ((2 : Int) ^ m)) := by poly_ring_r
      _ = 1 := by rw [hinv, one_mul]
  · have hne : ¬ encodePair (a1, a2) = encodePair (c1, c2) := fun e => h2' (hpair.mp e).2
    simp only [h2', hne, ↓reduceIte, mul_zero]
  · have hne : ¬ encodePair (a1, a2) = encodePair (c1, c2) := fun e => h1 (hpair.mp e).1
    simp only [h1, hne, ↓reduceIte, zero_mul, mul_zero]
  · have hne : ¬ encodePair (a1, a2) = encodePair (c1, c2) := fun e => h1 (hpair.mp e).1
    simp only [h1, hne, ↓reduceIte, zero_mul, mul_zero]

/-- Coset oracle permutation `|x, y, z⟩ ↦ |x, y, z ⊕ y ⊕ M x⟩`. -/
def abqcl_cosetPerm {m : Nat} (M : Fin m → Fin m → Bool) (p : Fin ((2 ^ m * 2 ^ m) * 2 ^ m)) :
    Fin ((2 ^ m * 2 ^ m) * 2 ^ m) :=
  encodePair ((splitIdx p).1, basisIndex (xorVec (basisBits (splitIdx p).2)
    (xorVec (basisBits (splitIdx (splitIdx p).1).2)
      (abqcl_graphMul M (basisBits (splitIdx (splitIdx p).1).1)))))

theorem abqcl_cosetPerm_invol {m : Nat} (M : Fin m → Fin m → Bool) (p : Fin ((2 ^ m * 2 ^ m) * 2 ^ m)) :
    abqcl_cosetPerm M (abqcl_cosetPerm M p) = p := by
  unfold abqcl_cosetPerm
  simp only [splitIdx_encodePair, basisBits_basisIndex, xorVec_involutive, basisIndex_basisBits]
  exact encodePair_splitIdx p

/-- Permutation matrix of an involution is orthogonal. -/
theorem abqcl_permMat_orth {N : Nat} (π : Fin N → Fin N) (hπ : ∀ p, π (π p) = p) :
    IsOrthogonalMat (fun p q => if p = π q then (1 : R) else 0) := by
  have hiff : ∀ i l, i = π l ↔ l = π i := fun i l =>
    ⟨fun h => by rw [h, hπ], fun h => by rw [h, hπ]⟩
  refine ⟨?_, ?_⟩
  · funext i j
    simp only [matMul, transpose, matId]
    rw [finSum_eq_single (π i) (fun l hl => by
      have hne : ¬ l = π i := hl
      simp only [hne, ↓reduceIte, zero_mul])]
    by_cases h : i = j
    · subst h; simp only [↓reduceIte, one_mul]
    · have hne : ¬ π i = π j := fun e => h (by rw [← hπ i, e, hπ])
      simp only [hne, h, ↓reduceIte, mul_zero]
  · funext i j
    simp only [matMul, transpose, matId]
    rw [finSum_eq_single (π i) (fun l hl => by
      have hne : ¬ i = π l := fun e => hl ((hiff i l).mp e)
      simp only [hne, ↓reduceIte, zero_mul])]
    by_cases h : i = j
    · subst h; simp only [hπ, ↓reduceIte, one_mul]
    · have hne : ¬ j = i := fun e => h e.symm
      simp only [hπ, h, hne, ↓reduceIte, mul_zero]

def abqcl_cosetOracle {m : Nat} (M : Fin m → Fin m → Bool) :
    Mat ((2 ^ m * 2 ^ m) * 2 ^ m) ((2 ^ m * 2 ^ m) * 2 ^ m) R :=
  fun p q => if p = abqcl_cosetPerm M q then 1 else 0

theorem abqcl_cosetOracle_orth {m : Nat} (M : Fin m → Fin m → Bool) :
    IsOrthogonalMat (abqcl_cosetOracle (R := R) M) :=
  abqcl_permMat_orth _ (abqcl_cosetPerm_invol M)

/-- Output state `(H^{⊗2m} ⊗ I) U_g (H^{⊗2m} ⊗ I) |0^{2m}⟩ |0^m⟩`. -/
def abqcl_qnc0State (inv2 : R) {m : Nat} (M : Fin m → Fin m → Bool) :
    Fin ((2 ^ m * 2 ^ m) * 2 ^ m) → R :=
  matVec (matKron (abqcl_hadamard2m inv2 m) (matId (2 ^ m)))
    (matVec (abqcl_cosetOracle M)
      (matVec (matKron (abqcl_hadamard2m inv2 m) (matId (2 ^ m)))
        (stdKet (encodePair (encodePair (basisIndex (fun _ : Fin m => false),
          basisIndex (fun _ : Fin m => false)), basisIndex (fun _ : Fin m => false))))))

/-- **Output amplitude**: `ψ(u, v, z) = 2^{-2m} (-1)^{v · z} ∑_x (-1)^{u · x ⊕ v · M x}`, so the
    `(u, v)` marginal is supported on `S_M^⊥` (`abqcl_dual_subspace_fourier`). -/
theorem abqcl_qnc0State_amp (inv2 : R) {m : Nat} (M : Fin m → Fin m → Bool)
    (a : Fin (2 ^ m * 2 ^ m)) (z : Fin (2 ^ m)) :
    abqcl_qnc0State inv2 M (encodePair (a, z)) =
      abqcl_invPow inv2 m * abqcl_invPow inv2 m *
        intCast (walshChar (basisBits (splitIdx a).2) (basisBits z) *
          abqcl_graphFourier M (basisBits (splitIdx a).1) (basisBits (splitIdx a).2)) := by
  let i0 := basisIndex (fun _ : Fin m => false)
  have hb0 : basisBits i0 = fun _ => false := basisBits_basisIndex _
  -- First layer.
  have hφ1 : ∀ (b : Fin (2 ^ m * 2 ^ m)) (z' : Fin (2 ^ m)),
      matVec (matKron (abqcl_hadamard2m inv2 m) (matId (2 ^ m)))
        (stdKet (encodePair (encodePair (i0, i0), i0))) (encodePair (b, z')) =
        abqcl_invPow inv2 m * (if z' = i0 then 1 else 0) := by
    intro b z'
    rw [matVec_stdKet]
    simp only [matKron_encodePair, abqcl_hadamard2m, splitIdx_encodePair, hb0,
      abqcl_walshChar_zero_right, matId]
    rw [show (1 : Int) * 1 = 1 from rfl, intCast_one, mul_one]
  -- Oracle layer.
  have hφ2 : ∀ p, matVec (abqcl_cosetOracle M)
      (matVec (matKron (abqcl_hadamard2m inv2 m) (matId (2 ^ m)))
        (stdKet (encodePair (encodePair (i0, i0), i0)))) p =
      matVec (matKron (abqcl_hadamard2m inv2 m) (matId (2 ^ m)))
        (stdKet (encodePair (encodePair (i0, i0), i0))) (abqcl_cosetPerm M p) := by
    intro p
    simp only [matVec, abqcl_cosetOracle]
    rw [finSum_eq_single (abqcl_cosetPerm M p) (fun q hq => by
      have hne : ¬ p = abqcl_cosetPerm M q := fun e => hq (by rw [e, abqcl_cosetPerm_invol])
      simp only [hne, ↓reduceIte, zero_mul])]
    rw [abqcl_cosetPerm_invol]; simp only [↓reduceIte, one_mul]
  -- Last layer.
  show matVec (matKron (abqcl_hadamard2m inv2 m) (matId (2 ^ m)))
    (matVec (abqcl_cosetOracle M) (matVec (matKron (abqcl_hadamard2m inv2 m) (matId (2 ^ m)))
      (stdKet (encodePair (encodePair (i0, i0), i0))))) (encodePair (a, z)) = _
  have hlay : ∀ b : Fin (2 ^ m * 2 ^ m),
      matVec (abqcl_cosetOracle M) (matVec (matKron (abqcl_hadamard2m inv2 m) (matId (2 ^ m)))
        (stdKet (encodePair (encodePair (i0, i0), i0)))) (encodePair (b, z)) =
      abqcl_invPow inv2 m * (if basisIndex (xorVec (basisBits z)
        (xorVec (basisBits (splitIdx b).2) (abqcl_graphMul M (basisBits (splitIdx b).1)))) = i0
        then 1 else 0) := by
    intro b
    rw [hφ2]; unfold abqcl_cosetPerm; simp only [splitIdx_encodePair]; rw [hφ1]
  generalize matVec (abqcl_cosetOracle M) (matVec (matKron (abqcl_hadamard2m inv2 m) (matId (2 ^ m)))
    (stdKet (encodePair (encodePair (i0, i0), i0)))) = φ2 at hlay ⊢
  simp only [matVec]
  rw [finSum_prod_encodePair]
  simp only [matKron_encodePair, matId]
  rw [finSum_congr (fun b => finSum_eq_single z (fun z' hz' => by
    have hne : ¬ z = z' := fun e => hz' e.symm
    simp only [hne, ↓reduceIte, mul_zero, zero_mul]))]
  simp only [↓reduceIte, mul_one]
  simp only [hlay]
  rw [finSum_prod_encodePair]
  simp only [splitIdx_encodePair, abqcl_hadamard2m]
  have hinner : ∀ b1 : Fin (2 ^ m),
      finSum (fun b2 : Fin (2 ^ m) =>
        abqcl_invPow inv2 m * intCast (walshChar (basisBits (splitIdx a).1) (basisBits b1) *
          walshChar (basisBits (splitIdx a).2) (basisBits b2)) *
        (abqcl_invPow inv2 m * (if basisIndex (xorVec (basisBits z)
          (xorVec (basisBits b2) (abqcl_graphMul M (basisBits b1)))) = i0 then 1 else 0))) =
      abqcl_invPow inv2 m * abqcl_invPow inv2 m *
        (intCast (walshChar (basisBits (splitIdx a).2) (basisBits z)) *
          intCast (walshChar (basisBits (splitIdx a).1) (basisBits b1) *
            walshChar (basisBits (splitIdx a).2) (abqcl_graphMul M (basisBits b1)))) := by
    intro b1
    let w := xorVec (basisBits z) (abqcl_graphMul M (basisBits b1))
    rw [finSum_eq_single (basisIndex w) (fun b2 hb2 => by
      have hne : ¬ basisIndex (xorVec (basisBits z)
          (xorVec (basisBits b2) (abqcl_graphMul M (basisBits b1)))) = i0 := by
        intro e
        apply hb2
        have he := congrArg basisBits e
        rw [basisBits_basisIndex, hb0] at he
        rw [← basisIndex_basisBits b2]
        congr 1; funext k
        have hk := congrFun he k
        simp only [xorVec, w] at hk ⊢
        revert hk
        generalize basisBits z k = p
        generalize basisBits b2 k = q
        generalize abqcl_graphMul M (basisBits b1) k = r
        revert p q r
        decide
      simp only [hne, ↓reduceIte, mul_zero])]
    have hpos : basisIndex (xorVec (basisBits z)
        (xorVec (basisBits (basisIndex w)) (abqcl_graphMul M (basisBits b1)))) = i0 := by
      rw [basisBits_basisIndex]
      congr 1; funext k
      simp only [xorVec, w]
      cases basisBits z k <;> cases abqcl_graphMul M (basisBits b1) k <;> rfl
    rw [hpos, basisBits_basisIndex]
    simp only [↓reduceIte, mul_one]
    rw [walshChar_xor_right, intCast_mul, intCast_mul, intCast_mul]
    poly_ring_r
  rw [finSum_congr hinner, finSum_mul_left, finSum_mul_left,
    abqcl_finSum_basisBits_eq_cubeSum (fun x =>
      (intCast (walshChar (basisBits (splitIdx a).1) x *
        walshChar (basisBits (splitIdx a).2) (abqcl_graphMul M x)) : R)),
    ← abqcl_intCast_cubeSum, intCast_mul]
  rfl

/-- Acceptance probability of querying `f` on the `(u, v)` register of the output state. -/
def abqcl_qnc0Accept (inv2 : R) {m : Nat} (M : Fin m → Fin m → Bool)
    (f : (Fin m → Bool) → (Fin m → Bool) → Bool) : R :=
  finSum (fun p : Fin ((2 ^ m * 2 ^ m) * 2 ^ m) =>
    abqcl_qnc0State inv2 M p * abqcl_qnc0State inv2 M p *
      (if f (basisBits (splitIdx (splitIdx p).1).1) (basisBits (splitIdx (splitIdx p).1).2)
        then 1 else 0))

theorem abqcl_qnc0Accept_eq (inv2 : R) {m : Nat} (M : Fin m → Fin m → Bool)
    (f : (Fin m → Bool) → (Fin m → Bool) → Bool) :
    abqcl_qnc0Accept inv2 M f =
      abqcl_invPow inv2 m * abqcl_invPow inv2 m * (abqcl_invPow inv2 m * abqcl_invPow inv2 m) *
        intCast ((2 : Int) ^ m) * intCast (abqcl_qnc0AcceptNumer M f) := by
  unfold abqcl_qnc0Accept
  rw [finSum_prod_encodePair]
  simp only [splitIdx_encodePair, abqcl_qnc0State_amp]
  have hz : ∀ a : Fin (2 ^ m * 2 ^ m), finSum (fun z : Fin (2 ^ m) =>
      abqcl_invPow inv2 m * abqcl_invPow inv2 m *
          intCast (walshChar (basisBits (splitIdx a).2) (basisBits z) *
            abqcl_graphFourier M (basisBits (splitIdx a).1) (basisBits (splitIdx a).2)) *
        (abqcl_invPow inv2 m * abqcl_invPow inv2 m *
          intCast (walshChar (basisBits (splitIdx a).2) (basisBits z) *
            abqcl_graphFourier M (basisBits (splitIdx a).1) (basisBits (splitIdx a).2))) *
        (if f (basisBits (splitIdx a).1) (basisBits (splitIdx a).2) then (1 : R) else 0)) =
      abqcl_invPow inv2 m * abqcl_invPow inv2 m * (abqcl_invPow inv2 m * abqcl_invPow inv2 m) *
        intCast ((2 : Int) ^ m) *
        intCast (abqcl_graphFourier M (basisBits (splitIdx a).1) (basisBits (splitIdx a).2) *
          abqcl_graphFourier M (basisBits (splitIdx a).1) (basisBits (splitIdx a).2) *
          (if f (basisBits (splitIdx a).1) (basisBits (splitIdx a).2) then 1 else 0)) := by
    intro a
    have hpt : ∀ z : Fin (2 ^ m),
        abqcl_invPow inv2 m * abqcl_invPow inv2 m *
            intCast (walshChar (basisBits (splitIdx a).2) (basisBits z) *
              abqcl_graphFourier M (basisBits (splitIdx a).1) (basisBits (splitIdx a).2)) *
          (abqcl_invPow inv2 m * abqcl_invPow inv2 m *
            intCast (walshChar (basisBits (splitIdx a).2) (basisBits z) *
              abqcl_graphFourier M (basisBits (splitIdx a).1) (basisBits (splitIdx a).2))) *
          (if f (basisBits (splitIdx a).1) (basisBits (splitIdx a).2) then (1 : R) else 0) =
        abqcl_invPow inv2 m * abqcl_invPow inv2 m * (abqcl_invPow inv2 m * abqcl_invPow inv2 m) *
          intCast (abqcl_graphFourier M (basisBits (splitIdx a).1) (basisBits (splitIdx a).2) *
            abqcl_graphFourier M (basisBits (splitIdx a).1) (basisBits (splitIdx a).2) *
            (if f (basisBits (splitIdx a).1) (basisBits (splitIdx a).2) then 1 else 0)) := by
      intro z
      have hw := abqcl_walshChar_sq (basisBits (splitIdx a).2) (basisBits z)
      have hif : (if f (basisBits (splitIdx a).1) (basisBits (splitIdx a).2) then (1 : R) else 0) =
          intCast (if f (basisBits (splitIdx a).1) (basisBits (splitIdx a).2) then (1 : Int) else 0) := by
        split
        · exact intCast_one.symm
        · rfl
      have hWW : (intCast (walshChar (basisBits (splitIdx a).2) (basisBits z)) : R) *
          intCast (walshChar (basisBits (splitIdx a).2) (basisBits z)) = 1 := by
        rw [← intCast_mul, hw, intCast_one]
      rw [hif]
      simp only [intCast_mul]
      generalize (intCast (walshChar (basisBits (splitIdx a).2) (basisBits z)) : R) = W at hWW ⊢
      generalize abqcl_invPow inv2 m = P
      generalize (intCast (abqcl_graphFourier M (basisBits (splitIdx a).1)
        (basisBits (splitIdx a).2)) : R) = Fv
      generalize (intCast (if f (basisBits (splitIdx a).1) (basisBits (splitIdx a).2)
        then (1 : Int) else 0) : R) = Iv
      calc P * P * (W * Fv) * (P * P * (W * Fv)) * Iv = P * P * (P * P) * (W * W) * (Fv * Fv * Iv) := by
            poly_ring_r
        _ = P * P * (P * P) * (Fv * Fv * Iv) := by rw [hWW, mul_one]
    rw [finSum_congr hpt, finSum_const]
    have hc : ((2 ^ m : Nat) : Int) = (2 : Int) ^ m := by rw [Int.natCast_pow]; rfl
    rw [show (natCast (2 ^ m) : R) = intCast ((2 : Int) ^ m) by
      rw [← hc]; exact (intCast_ofNat _).symm]
    poly_ring_r
  rw [finSum_congr hz, finSum_mul_left, finSum_prod_encodePair]
  simp only [splitIdx_encodePair]
  rw [finSum_comm, abqcl_qnc0AcceptNumer]
  congr 1
  rw [abqcl_intCast_cubeSum, ← abqcl_finSum_basisBits_eq_cubeSum]
  refine finSum_congr (fun iv => ?_)
  rw [abqcl_intCast_cubeSum, ← abqcl_finSum_basisBits_eq_cubeSum]

/-- **Gate-Level `QNC^0` Coset Sampling (`abqcl_dual_subspace_qnc0_circuit_exact`)**: the circuit
    `(H^{⊗2m} ⊗ I) U_g (H^{⊗2m} ⊗ I)` on `|0^{2m}⟩ |0^m⟩` (with `H^{⊗2m}` an orthogonal involution
    and `U_g` an involutive permutation) followed by one query to `f` accepts with probability
    exactly `1 - 2^{-m}` for `f_YES` and `0` for `f_NO`, for every `M`. -/
theorem abqcl_dual_subspace_qnc0_circuit_exact (inv2 : R) (h2 : inv2 + inv2 = 1) {m : Nat}
    (M : Fin m → Fin m → Bool) :
    matMul (abqcl_hadamard2m inv2 m) (abqcl_hadamard2m inv2 m) = matId (2 ^ m * 2 ^ m) ∧
    IsOrthogonalMat (abqcl_cosetOracle (R := R) M) ∧
    abqcl_qnc0Accept inv2 M (abqcl_fYes M) * intCast ((2 : Int) ^ m) =
      intCast ((2 : Int) ^ m - 1) ∧
    abqcl_qnc0Accept inv2 M (fun _ _ => false) = 0 := by
  have hinv := abqcl_invPow_mul_two_pow inv2 h2 m
  refine ⟨abqcl_hadamard2m_sq inv2 h2 m, abqcl_cosetOracle_orth M, ?_, ?_⟩
  · rw [abqcl_qnc0Accept_eq, (abqcl_dual_subspace_qnc0_exact M).1, intCast_mul, intCast_mul]
    calc abqcl_invPow inv2 m * abqcl_invPow inv2 m * (abqcl_invPow inv2 m * abqcl_invPow inv2 m) *
          intCast ((2 : Int) ^ m) *
          (intCast ((2 : Int) ^ m) * intCast ((2 : Int) ^ m) * intCast ((2 : Int) ^ m - 1)) *
          intCast ((2 : Int) ^ m)
        = (abqcl_invPow inv2 m * intCast ((2 : Int) ^ m)) *
            ((abqcl_invPow inv2 m * intCast ((2 : Int) ^ m)) *
              ((abqcl_invPow inv2 m * intCast ((2 : Int) ^ m)) *
                ((abqcl_invPow inv2 m * intCast ((2 : Int) ^ m)) *
                  intCast ((2 : Int) ^ m - 1)))) := by poly_ring_r
      _ = intCast ((2 : Int) ^ m - 1) := by rw [hinv, one_mul, one_mul, one_mul, one_mul]
  · rw [abqcl_qnc0Accept_eq, (abqcl_dual_subspace_qnc0_exact M).2, intCast_zero, mul_zero]

end DualSubspaceQNC0Circuit

/-! #### Stinespring LCU Block Encoding, `DQC_k → DQC_1` Mask Extraction, and the Walk-Reduced
  Dual-Subspace Separation

  1. From any orthogonal Stinespring dilation `V`, the one-ancilla LCU circuit
     `(H ⊗ I) (|0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ (-V)) (H ⊗ I)` is orthogonal and block-encodes
     `inv2 · (I - S)` for the environment-`|e0⟩` block `S`.
  2. The `DQC_k` trace is the uniform average of `2^k` one-clean-qubit Hadamard tests, so a
     `DQC_k` gap `Δ` is realized by one Pauli mask; the mask is a cube maximizer.
  3. Composing the `QNC^0` coset circuit with the `T`-query `DQC_k` lower bound gives the
     separation from `DQC_k^O` and from every walk-reduced adaptive `BQCL_{EPR,ε}^O` machine,
     independent of the catalyst dimension `d`. -/

section StinespringLCUBlockEncoding

open CommRingOps

variable {R : Type} [CommRingOps R]

theorem abqcl_fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  match i with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr rfl

/-- Real Hadamard `H = s · [[1, 1], [1, -1]]`, where `s` plays the role of `1/√2`. -/
def abqcl_had2 (s : R) : Mat 2 2 R := fun i j => if i.val = 1 ∧ j.val = 1 then -s else s

theorem abqcl_had2_symm (s : R) : transpose (abqcl_had2 s) = abqcl_had2 s := by
  funext i j
  rcases abqcl_fin2_cases i with rfl | rfl <;> rcases abqcl_fin2_cases j with rfl | rfl <;> rfl

theorem abqcl_had2_sq (inv2 s : R) (h2 : inv2 + inv2 = 1) (hs : s * s = inv2) :
    matMul (abqcl_had2 s) (abqcl_had2 s) = matId 2 := by
  funext i j
  rcases abqcl_fin2_cases i with rfl | rfl <;> rcases abqcl_fin2_cases j with rfl | rfl <;>
    simp [matMul, finSum, abqcl_had2, matId]
  all_goals first | (rw [← h2, ← hs]; poly_ring_r) | poly_ring_r

theorem abqcl_had2_orth (inv2 s : R) (h2 : inv2 + inv2 = 1) (hs : s * s = inv2) :
    IsOrthogonalMat (abqcl_had2 s) := by
  refine ⟨?_, ?_⟩ <;> rw [abqcl_had2_symm, abqcl_had2_sq inv2 s h2 hs]

theorem abqcl_matKron_add_left {a b c d : Nat} (A B : Mat a b R) (C : Mat c d R) :
    matAdd (matKron A C) (matKron B C) = matKron (matAdd A B) C := by
  apply mat_prod_ext; intro i τ1 j τ2
  simp only [matAdd, matKron_encodePair]; exact (right_distrib _ _ _).symm

theorem abqcl_matKron_zero_left {a b c d : Nat} (C : Mat c d R) :
    matKron (fun _ _ => (0 : R) : Mat a b R) C = fun _ _ => 0 := by
  funext i j; simp only [matKron]; exact zero_mul _

theorem abqcl_matAdd_zero_right {a b : Nat} (A : Mat a b R) : matAdd A (fun _ _ => 0) = A := by
  funext i j; exact add_zero _

theorem abqcl_matAdd_zero_left {a b : Nat} (A : Mat a b R) : matAdd (fun _ _ => 0) A = A := by
  funext i j; exact zero_add _

theorem abqcl_P0_mul_P0 : matMul (abqcl_P0 (R := R)) abqcl_P0 = abqcl_P0 := by
  funext i j
  rcases abqcl_fin2_cases i with rfl | rfl <;> rcases abqcl_fin2_cases j with rfl | rfl <;>
    simp [matMul, finSum, abqcl_P0] <;> poly_ring_r

theorem abqcl_P1_mul_P1 : matMul (abqcl_P1 (R := R)) abqcl_P1 = abqcl_P1 := by
  funext i j
  rcases abqcl_fin2_cases i with rfl | rfl <;> rcases abqcl_fin2_cases j with rfl | rfl <;>
    simp [matMul, finSum, abqcl_P1] <;> poly_ring_r

theorem abqcl_P0_mul_P1 : matMul (abqcl_P0 (R := R)) abqcl_P1 = fun _ _ => 0 := by
  funext i j
  rcases abqcl_fin2_cases i with rfl | rfl <;> rcases abqcl_fin2_cases j with rfl | rfl <;>
    simp [matMul, finSum, abqcl_P0, abqcl_P1] <;> poly_ring_r

theorem abqcl_P1_mul_P0 : matMul (abqcl_P1 (R := R)) abqcl_P0 = fun _ _ => 0 := by
  funext i j
  rcases abqcl_fin2_cases i with rfl | rfl <;> rcases abqcl_fin2_cases j with rfl | rfl <;>
    simp [matMul, finSum, abqcl_P0, abqcl_P1] <;> poly_ring_r

theorem abqcl_P0_add_P1 : matAdd (abqcl_P0 (R := R)) abqcl_P1 = matId 2 := by
  funext i j
  rcases abqcl_fin2_cases i with rfl | rfl <;> rcases abqcl_fin2_cases j with rfl | rfl <;>
    simp [matAdd, abqcl_P0, abqcl_P1, matId] <;> poly_ring_r

theorem abqcl_ctrl_mul {N : Nat} (W X : Mat N N R) :
    matMul (abqcl_ctrl W) (abqcl_ctrl X) = abqcl_ctrl (matMul W X) := by
  unfold abqcl_ctrl
  rw [matMul_add_left, matMul_add_right, matMul_add_right, matKron_mul, matKron_mul, matKron_mul,
    matKron_mul, abqcl_P0_mul_P0, abqcl_P0_mul_P1, abqcl_P1_mul_P0, abqcl_P1_mul_P1,
    abqcl_matKron_zero_left, abqcl_matKron_zero_left, abqcl_matAdd_zero_right,
    abqcl_matAdd_zero_left, matMul_id_left]

theorem abqcl_transpose_ctrl {N : Nat} (W : Mat N N R) :
    transpose (abqcl_ctrl W) = abqcl_ctrl (transpose W) := by
  unfold abqcl_ctrl
  rw [abqcl_transpose_matAdd, transpose_matKron, transpose_matKron, transpose_matId]
  have h0 : transpose (abqcl_P0 (R := R)) = abqcl_P0 := by
    funext i j
    rcases abqcl_fin2_cases i with rfl | rfl <;> rcases abqcl_fin2_cases j with rfl | rfl <;> rfl
  have h1 : transpose (abqcl_P1 (R := R)) = abqcl_P1 := by
    funext i j
    rcases abqcl_fin2_cases i with rfl | rfl <;> rcases abqcl_fin2_cases j with rfl | rfl <;> rfl
  rw [h0, h1]

theorem abqcl_ctrl_id (N : Nat) : abqcl_ctrl (matId N : Mat N N R) = matId (2 * N) := by
  unfold abqcl_ctrl
  rw [abqcl_matKron_add_left, abqcl_P0_add_P1, matKron_id]

theorem abqcl_ctrl_orth {N : Nat} {W : Mat N N R} (hW : IsOrthogonalMat W) :
    IsOrthogonalMat (abqcl_ctrl W) := by
  refine ⟨?_, ?_⟩
  · rw [abqcl_transpose_ctrl, abqcl_ctrl_mul, hW.1, abqcl_ctrl_id]
  · rw [abqcl_transpose_ctrl, abqcl_ctrl_mul, hW.2, abqcl_ctrl_id]

theorem abqcl_matNeg_orth {N : Nat} {V : Mat N N R} (hV : IsOrthogonalMat V) :
    IsOrthogonalMat (matNeg V) := by
  have hT : transpose (matNeg V) = matNeg (transpose V) := rfl
  have key : ∀ A B : Mat N N R, matMul (matNeg A) (matNeg B) = matMul A B := by
    intro A B; funext i j; simp only [matMul, matNeg]
    exact finSum_congr (fun l => neg_mul_neg _ _)
  exact ⟨by rw [hT, key, hV.1], by rw [hT, key, hV.2]⟩

/-- One-ancilla LCU unitary `U_LCU = (H ⊗ I) (|0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ (-V)) (H ⊗ I)`. -/
def abqcl_lcu {N : Nat} (s : R) (V : Mat N N R) : Mat (2 * N) (2 * N) R :=
  matMul (matKron (abqcl_had2 s) (matId N))
    (matMul (abqcl_ctrl (matNeg V)) (matKron (abqcl_had2 s) (matId N)))

/-- Environment-`|e0⟩` block `S = (⟨e0| ⊗ I) V (|e0⟩ ⊗ I)` of a Stinespring dilation. -/
def abqcl_stinespringBlock {De Ds : Nat} (V : Mat (De * Ds) (De * Ds) R) (e0 : Fin De) :
    Mat Ds Ds R :=
  fun i j => V (encodePair (e0, i)) (encodePair (e0, j))

theorem abqcl_lcu_eq {N : Nat} (s : R) (V : Mat N N R) :
    abqcl_lcu s V =
      matAdd (matKron (matMul (abqcl_had2 s) (matMul abqcl_P0 (abqcl_had2 s))) (matId N))
        (matKron (matMul (abqcl_had2 s) (matMul abqcl_P1 (abqcl_had2 s))) (matNeg V)) := by
  unfold abqcl_lcu abqcl_ctrl
  rw [matMul_add_left, matMul_add_right, matKron_mul, matKron_mul, matKron_mul, matKron_mul,
    matMul_id_left, matMul_id_left, matMul_id_right, matMul_id_left]

/-- The `|0⟩_lcu` block of `U_LCU` is exactly `inv2 · (I - V)`. -/
theorem abqcl_lcu_block_zero (inv2 s : R) (hs : s * s = inv2) {N : Nat} (V : Mat N N R)
    (x y : Fin N) :
    abqcl_lcu s V (encodePair ((0 : Fin 2), x)) (encodePair ((0 : Fin 2), y)) =
      inv2 * (matId N x y - V x y) := by
  rw [abqcl_lcu_eq]
  simp only [matAdd, matKron_encodePair, matNeg]
  have e0 : matMul (abqcl_had2 s) (matMul abqcl_P0 (abqcl_had2 s)) (0 : Fin 2) (0 : Fin 2) = inv2 := by
    simp [matMul, finSum, abqcl_had2, abqcl_P0]; rw [← hs]; poly_ring_r
  have e1 : matMul (abqcl_had2 s) (matMul abqcl_P1 (abqcl_had2 s)) (0 : Fin 2) (0 : Fin 2) = inv2 := by
    simp [matMul, finSum, abqcl_had2, abqcl_P1]; rw [← hs]; poly_ring_r
  rw [e0, e1]; poly_ring_r

/-- **Stinespring LCU Block Encoding (`abqcl_stinespring_lcu_block_encoding_unitary_and_exact`)**:
    for every orthogonal Stinespring dilation `V` on `Fin (De * Ds)` and every environment start
    state `|e0⟩`, the one-ancilla LCU circuit
    `U_LCU = (H ⊗ I) (|0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ (-V)) (H ⊗ I)` (with `H = s [[1, 1], [1, -1]]`,
    `s^2 = inv2`, `inv2 + inv2 = 1`) is orthogonal, and its `(|0⟩_lcu ⊗ |e0⟩_env)` block equals
    `inv2 · (I_{Ds} - S)` with `S = (⟨e0| ⊗ I) V (|e0⟩ ⊗ I)`. -/
theorem abqcl_stinespring_lcu_block_encoding_unitary_and_exact (inv2 s : R)
    (h2 : inv2 + inv2 = 1) (hs : s * s = inv2) {De Ds : Nat} (V : Mat (De * Ds) (De * Ds) R)
    (hV : IsOrthogonalMat V) (e0 : Fin De) :
    IsOrthogonalMat (abqcl_lcu s V) ∧
    (fun i j : Fin Ds => abqcl_lcu s V (encodePair ((0 : Fin 2), encodePair (e0, i)))
        (encodePair ((0 : Fin 2), encodePair (e0, j)))) =
      matScale inv2 (matSub (matId Ds) (abqcl_stinespringBlock V e0)) := by
  refine ⟨?_, ?_⟩
  · exact isOrthogonalMat_mul (matKron_orthogonal (abqcl_had2_orth inv2 s h2 hs)
      (isOrthogonalMat_id _)) (isOrthogonalMat_mul (abqcl_ctrl_orth (abqcl_matNeg_orth hV))
        (matKron_orthogonal (abqcl_had2_orth inv2 s h2 hs) (isOrthogonalMat_id _)))
  · funext i j
    rw [abqcl_lcu_block_zero inv2 s hs]
    simp only [matScale, matSub, abqcl_stinespringBlock]
    rw [← matKron_id, matKron_encodePair]
    simp only [matId, ↓reduceIte, one_mul]

end StinespringLCUBlockEncoding

section DQCkToDQC1MaskExtraction

open CommRingOps LinearOrderedCommRing

variable {R : Type} [LinearOrderedCommRing R]

/-- One-clean-qubit Hadamard test on `V = (Z_mask ⊗ I) W`:
    `HTest(W, mask) = Tr((X ⊗ I) · C_V (|+⟩⟨+| ⊗ I) C_V^T)`. -/
def abqcl_htest (inv2 : R) {k c : Nat} (W : Mat (2 ^ k * 2 ^ c) (2 ^ k * 2 ^ c) R)
    (mask : Fin k → Bool) : R :=
  matTrace (matMul (matKron abqcl_X2 (matId (2 ^ k * 2 ^ c)))
    (matMul (matMul (abqcl_ctrl (matMul (matKron (abqcl_zMask k mask) (matId (2 ^ c))) W))
        (matKron (abqcl_plusProj inv2) (matId (2 ^ k * 2 ^ c))))
      (transpose (abqcl_ctrl (matMul (matKron (abqcl_zMask k mask) (matId (2 ^ c))) W)))))

/-- **`DQC_k` Trace as an Average of `DQC_1` Hadamard Tests
    (`abqcl_dqck_eq_average_dqc1_hadamard_tests`)**:
    `Tr((|0^k⟩⟨0^k| ⊗ I) W) = 2^{-k} ∑_{mask} HTest(W, mask)`. -/
theorem abqcl_dqck_eq_average_dqc1_hadamard_tests (inv2 : R) (h2 : inv2 + inv2 = 1) (k c : Nat)
    (W : Mat (2 ^ k * 2 ^ c) (2 ^ k * 2 ^ c) R) :
    matTrace (matMul (matKron (abqcl_zeroProjK k) (matId (2 ^ c))) W) =
      abqcl_invPow inv2 k * cubeSum (fun mask => abqcl_htest inv2 W mask) := by
  rw [abqcl_dqck_trace_eq_average_dqc1_pauli_traces inv2 h2 k c W]
  congr 1
  congr 1
  funext mask
  exact (abqcl_dqc1_hadamard_test_trace inv2 h2 _).symm

theorem abqcl_invPow_nonneg {inv2 : R} (h : le 0 inv2) : ∀ k : Nat, le 0 (abqcl_invPow inv2 k)
  | 0 => Or.inl zero_lt_one
  | k + 1 => mul_nonneg h (abqcl_invPow_nonneg h k)

/-- Every function on the cube attains its maximum (by recursion on the last coordinate, using
    only trichotomy inside a `Prop` goal). -/
theorem abqcl_cube_exists_max : ∀ {k : Nat} (f : (Fin k → Bool) → R),
    ∃ x, ∀ y, le (f y) (f x)
  | 0, f => ⟨fun i => i.elim0, fun y => by
      rw [show y = (fun i : Fin 0 => i.elim0) from funext fun i => i.elim0]; exact le_refl _⟩
  | k + 1, f => by
      obtain ⟨x0, h0⟩ := abqcl_cube_exists_max (fun x => f (bsnoc x false))
      obtain ⟨x1, h1⟩ := abqcl_cube_exists_max (fun x => f (bsnoc x true))
      have hy : ∀ y : Fin (k + 1) → Bool,
          le (f y) (f (bsnoc x0 false)) ∨ le (f y) (f (bsnoc x1 true)) := by
        intro y
        rw [← bsnoc_eta y]
        cases y (Fin.last k)
        · exact Or.inl (h0 _)
        · exact Or.inr (h1 _)
      rcases lt_trichotomy (f (bsnoc x0 false)) (f (bsnoc x1 true)) with hlt | heq | hgt
      · exact ⟨bsnoc x1 true, fun y => (hy y).elim (fun h => le_trans h (Or.inl hlt)) id⟩
      · exact ⟨bsnoc x1 true, fun y => (hy y).elim (fun h => le_trans h (Or.inr heq)) id⟩
      · exact ⟨bsnoc x0 false, fun y => (hy y).elim id (fun h => le_trans h (Or.inl hgt))⟩

/-- Computable maximizer over `{0,1}^k` for a decidable strict order. -/
def abqcl_argmaxCube [∀ a b : R, Decidable (a < b)] :
    {k : Nat} → ((Fin k → Bool) → R) → (Fin k → Bool)
  | 0, _ => fun i => i.elim0
  | _ + 1, f =>
      if f (bsnoc (abqcl_argmaxCube (fun x => f (bsnoc x false))) false) <
          f (bsnoc (abqcl_argmaxCube (fun x => f (bsnoc x true))) true)
        then bsnoc (abqcl_argmaxCube (fun x => f (bsnoc x true))) true
        else bsnoc (abqcl_argmaxCube (fun x => f (bsnoc x false))) false

theorem abqcl_argmaxCube_max [∀ a b : R, Decidable (a < b)] :
    ∀ {k : Nat} (f : (Fin k → Bool) → R) (y : Fin k → Bool), le (f y) (f (abqcl_argmaxCube f))
  | 0, f, y => by
      rw [show y = (fun i : Fin 0 => i.elim0) from funext fun i => i.elim0]; exact le_refl _
  | k + 1, f, y => by
      have h0 := abqcl_argmaxCube_max (fun x => f (bsnoc x false))
      have h1 := abqcl_argmaxCube_max (fun x => f (bsnoc x true))
      have hy : le (f y) (f (bsnoc (abqcl_argmaxCube (fun x => f (bsnoc x false))) false)) ∨
          le (f y) (f (bsnoc (abqcl_argmaxCube (fun x => f (bsnoc x true))) true)) := by
        rw [← bsnoc_eta y]
        cases y (Fin.last k)
        · exact Or.inl (h0 _)
        · exact Or.inr (h1 _)
      show le (f y) (f (if f (bsnoc (abqcl_argmaxCube (fun x => f (bsnoc x false))) false) <
          f (bsnoc (abqcl_argmaxCube (fun x => f (bsnoc x true))) true)
        then bsnoc (abqcl_argmaxCube (fun x => f (bsnoc x true))) true
        else bsnoc (abqcl_argmaxCube (fun x => f (bsnoc x false))) false))
      by_cases hlt : f (bsnoc (abqcl_argmaxCube (fun x => f (bsnoc x false))) false) <
          f (bsnoc (abqcl_argmaxCube (fun x => f (bsnoc x true))) true)
      · rw [ite_eq_left hlt]; exact hy.elim (fun h => le_trans h (Or.inl hlt)) id
      · rw [ite_eq_right hlt]
        refine hy.elim id (fun h => le_trans h ?_)
        rcases lt_trichotomy (f (bsnoc (abqcl_argmaxCube (fun x => f (bsnoc x false))) false))
          (f (bsnoc (abqcl_argmaxCube (fun x => f (bsnoc x true))) true)) with h' | h' | h'
        · exact absurd h' hlt
        · exact Or.inr h'.symm
        · exact Or.inl h'

/-- `∑_{x ∈ {0,1}^k} f x ≤ 2^k · B` when `f ≤ B` pointwise. -/
theorem abqcl_cubeSum_le_const : ∀ {k : Nat} (f : (Fin k → Bool) → R) (B : R),
    (∀ y, le (f y) B) → le (cubeSum f) (intCast ((2 : Int) ^ k) * B)
  | 0, f, B, h => by
      show le (f (fun k => k.elim0)) (intCast 1 * B)
      rw [intCast_one, one_mul]; exact h _
  | k + 1, f, B, h => by
      simp only [cubeSum]
      have hs := add_le_add_bp (abqcl_cubeSum_le_const (fun x => f (bsnoc x false)) B (fun _ => h _))
        (abqcl_cubeSum_le_const (fun x => f (bsnoc x true)) B (fun _ => h _))
      rw [Int.pow_succ, intCast_mul, abqcl_intCast_two]
      refine le_trans hs (Or.inr ?_)
      poly_ring_r

/-- Gap transfer: if `Δ ≤ 2^{-k} ∑_x g x` with `0 ≤ inv2` and `f ≤ g(x*)` pointwise, then
    `Δ ≤ g(x*)`. -/
theorem abqcl_avg_le_max (inv2 : R) (h2 : inv2 + inv2 = 1) (hinv : le 0 inv2) {k : Nat}
    (g : (Fin k → Bool) → R) (x : Fin k → Bool) (hx : ∀ y, le (g y) (g x)) (Δ : R)
    (hΔ : le Δ (abqcl_invPow inv2 k * cubeSum g)) : le Δ (g x) := by
  refine le_trans hΔ (le_trans (mul_le_mul_of_nonneg_left_bp (abqcl_invPow_nonneg hinv k)
    (abqcl_cubeSum_le_const g (g x) hx)) (Or.inr ?_))
  rw [← mul_assoc, abqcl_invPow_mul_two_pow inv2 h2 k, one_mul]

/-- **`DQC_k` Gap ⟹ Single `DQC_1` Hadamard-Test Separation
    (`abqcl_dqck_gap_implies_dqc1_hadamard_test_separation`)**: for any two walk operators
    `W_yes, W_no` on `k` clean and `c` maximally mixed qubits, the `DQC_k` trace equals the uniform
    average of the one-clean-qubit Hadamard tests, and a `k`-clean-qubit trace gap `Δ` is achieved
    by a single Pauli mask `mask*` whose `DQC_1` Hadamard test separates by at least `Δ`. -/
theorem abqcl_dqck_gap_implies_dqc1_hadamard_test_separation (inv2 : R) (h2 : inv2 + inv2 = 1)
    (hinv : 0 < inv2) (k c : Nat) (W_yes W_no : Mat (2 ^ k * 2 ^ c) (2 ^ k * 2 ^ c) R) (Δ : R)
    (hgap : le Δ (matTrace (matMul (matKron (abqcl_zeroProjK k) (matId (2 ^ c))) W_yes) -
      matTrace (matMul (matKron (abqcl_zeroProjK k) (matId (2 ^ c))) W_no))) :
    (matTrace (matMul (matKron (abqcl_zeroProjK k) (matId (2 ^ c))) W_yes) =
        abqcl_invPow inv2 k * cubeSum (fun mask => abqcl_htest inv2 W_yes mask) ∧
      matTrace (matMul (matKron (abqcl_zeroProjK k) (matId (2 ^ c))) W_no) =
        abqcl_invPow inv2 k * cubeSum (fun mask => abqcl_htest inv2 W_no mask)) ∧
    ∃ mask : Fin k → Bool, le Δ (abqcl_htest inv2 W_yes mask - abqcl_htest inv2 W_no mask) := by
  have hY := abqcl_dqck_eq_average_dqc1_hadamard_tests inv2 h2 k c W_yes
  have hN := abqcl_dqck_eq_average_dqc1_hadamard_tests inv2 h2 k c W_no
  refine ⟨⟨hY, hN⟩, ?_⟩
  let g : (Fin k → Bool) → R := fun mask => abqcl_htest inv2 W_yes mask - abqcl_htest inv2 W_no mask
  obtain ⟨x, hx⟩ := abqcl_cube_exists_max g
  refine ⟨x, abqcl_avg_le_max inv2 h2 (Or.inl hinv) g x hx Δ ?_⟩
  rw [hY, hN, ← mul_sub, ← cubeSum_sub] at hgap
  exact hgap

/-- Computable witness: for a decidable order the mask `abqcl_argmaxCube` of the Hadamard-test
    differences realizes the `DQC_1` separation. -/
theorem abqcl_dqck_gap_argmax_mask_dqc1_separation [∀ a b : R, Decidable (a < b)] (inv2 : R)
    (h2 : inv2 + inv2 = 1) (hinv : 0 < inv2) (k c : Nat)
    (W_yes W_no : Mat (2 ^ k * 2 ^ c) (2 ^ k * 2 ^ c) R) (Δ : R)
    (hgap : le Δ (matTrace (matMul (matKron (abqcl_zeroProjK k) (matId (2 ^ c))) W_yes) -
      matTrace (matMul (matKron (abqcl_zeroProjK k) (matId (2 ^ c))) W_no))) :
    le Δ (abqcl_htest inv2 W_yes (abqcl_argmaxCube (fun mask =>
        abqcl_htest inv2 W_yes mask - abqcl_htest inv2 W_no mask)) -
      abqcl_htest inv2 W_no (abqcl_argmaxCube (fun mask =>
        abqcl_htest inv2 W_yes mask - abqcl_htest inv2 W_no mask))) := by
  have hY := abqcl_dqck_eq_average_dqc1_hadamard_tests inv2 h2 k c W_yes
  have hN := abqcl_dqck_eq_average_dqc1_hadamard_tests inv2 h2 k c W_no
  let g : (Fin k → Bool) → R := fun mask => abqcl_htest inv2 W_yes mask - abqcl_htest inv2 W_no mask
  refine abqcl_avg_le_max inv2 h2 (Or.inl hinv) g _ (abqcl_argmaxCube_max g) Δ ?_
  rw [hY, hN, ← mul_sub, ← cubeSum_sub] at hgap
  exact hgap

end DQCkToDQC1MaskExtraction

section DualSubspaceWalkReducedSeparation

open CommRingOps LinearOrderedCommRing

variable {R : Type} [LinearOrderedCommRing R]

/-- Walk-reduction contract for an adaptive `BQCL_{EPR,ε}^O` machine: the machine with `T` oracle
    queries compiles (via the `L`-step Szegedy walk with `cWalk` queries per walk step per machine
    query) into a `DQC_k^O` circuit on `k` clean qubits, the `2m`-qubit oracle register, and the
    maximally mixed catalyst of dimension `d = D_c`, read out by an orthogonal observable. The
    compilation itself is the hypothesis carried by an instance of this structure. -/
structure AbqclWalkReducedBQCL (R : Type) [LinearOrderedCommRing R] (k m d L T cWalk : Nat) where
  walk : AbqclDQCkOracleCircuit R k m d (cWalk * L * T)
  obs : Mat (2 ^ k * ((2 ^ m * 2 ^ m) * d)) (2 ^ k * ((2 ^ m * 2 ^ m) * d)) R
  obs_orth : IsOrthogonalMat obs

/-- Unnormalized YES-minus-NO acceptance gap of the compiled walk circuit. -/
def AbqclWalkReducedBQCL.gap {k m d L T cWalk : Nat} (B : AbqclWalkReducedBQCL R k m d L T cWalk)
    (M : Fin m → Fin m → Bool) : R :=
  abqcl_dqckTraceUnnorm B.walk B.obs (abqcl_fYes M) - abqcl_dqckTraceUnnorm B.walk B.obs (fun _ _ => false)

theorem abqcl_sq_le_sq_of_le {a b : R} (ha : le 0 a) (hab : le a b) : le (a * a) (b * b) :=
  le_trans (mul_le_mul_of_nonneg_left_bp ha hab)
    (mul_le_mul_of_nonneg_right_bp hab (le_trans ha hab))

/-- A `T`-query `DQC_k^O` circuit cannot reach unnormalized gap `Δ · 2^{2m} d` once
    `16 · 2^k T^2 (2^{2m} d)^2 < 2^m (Δ · 2^{2m} d)^2`, for every catalyst dimension `d`. -/
theorem abqcl_dqck_gap_unreachable {k m d T : Nat} (M : Fin m → Fin m → Bool)
    (C : AbqclDQCkOracleCircuit R k m d T)
    (O : Mat (2 ^ k * ((2 ^ m * 2 ^ m) * d)) (2 ^ k * ((2 ^ m * 2 ^ m) * d)) R)
    (hO : IsOrthogonalMat O) (Δ : R) (hΔ : le 0 Δ)
    (hcount : natCast 16 * natCast (2 ^ k) * (natCast T * natCast T) *
        (natCast ((2 ^ m * 2 ^ m) * d) * natCast ((2 ^ m * 2 ^ m) * d)) <
      natCast (2 ^ m) * ((Δ * natCast ((2 ^ m * 2 ^ m) * d)) * (Δ * natCast ((2 ^ m * 2 ^ m) * d)))) :
    ¬ le (Δ * natCast ((2 ^ m * 2 ^ m) * d))
      (abqcl_dqckTraceUnnorm C O (abqcl_fYes M) - abqcl_dqckTraceUnnorm C O (fun _ _ => false)) := by
  intro h
  have hsq := abqcl_sq_le_sq_of_le (mul_nonneg hΔ (natCast_nonneg_bp _)) h
  have hlb := abqcl_dual_subspace_dqck_T_query_lower_bound M C O hO
  exact lt_irrefl _ (lt_of_lt_of_le hcount
    (le_trans (mul_le_mul_of_nonneg_left_bp (natCast_nonneg_bp _) hsq) hlb))

theorem abqcl_natCast_sq_mono {a b : Nat} (h : a ≤ b) :
    le ((natCast a : R) * natCast a) (natCast b * natCast b) := by
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (Nat.mul_le_mul h h)
  rw [← natCast_mul, ← natCast_mul, he, natCast_add, le_iff_sub_nonneg_bp,
    show natCast (a * a) + natCast e - natCast (a * a) = (natCast e : R) by poly_ring_r]
  exact natCast_nonneg_bp e

/-- **`QNC^{0,O} ⊈ DQC_k^O ∪ walk-reduced BQCL_{EPR,ε}^O` on Dual-Subspace
    (`abqcl_dual_subspace_qnc0_separates_from_dqck_and_walk_reduced_bqcl`)**: fix `k, m, d`, a
    machine query budget `T`, walk length `L`, and walk overhead `cWalk ≥ 1` with `L ≥ 1`, and a
    target gap `Δ ≥ 0` with `16 · 2^k (cWalk L T)^2 (2^{2m} d)^2 < 2^m (Δ · 2^{2m} d)^2`. Then for
    every `M`:
    1. the gate-level `QNC^{0,O}` circuit with one query accepts with probability exactly
       `1 - 2^{-m}` on `f_YES` and `0` on `f_NO`;
    2. no `T`-query `DQC_k^O` circuit (in particular `DQC_1^O` at `k = 1`) with orthogonal
       observable reaches normalized gap `Δ`;
    3. no walk-reduced adaptive `BQCL_{EPR,ε}^O` machine (`cWalk · L · T` walk queries) reaches
       normalized gap `Δ`, for every catalyst dimension `d`. -/
theorem abqcl_dual_subspace_qnc0_separates_from_dqck_and_walk_reduced_bqcl (inv2 : R)
    (h2 : inv2 + inv2 = 1) {k m d L T cWalk : Nat} (hcL : 1 ≤ cWalk * L) (M : Fin m → Fin m → Bool)
    (Δ : R) (hΔ : le 0 Δ)
    (hcount : natCast 16 * natCast (2 ^ k) * (natCast (cWalk * L * T) * natCast (cWalk * L * T)) *
        (natCast ((2 ^ m * 2 ^ m) * d) * natCast ((2 ^ m * 2 ^ m) * d)) <
      natCast (2 ^ m) * ((Δ * natCast ((2 ^ m * 2 ^ m) * d)) * (Δ * natCast ((2 ^ m * 2 ^ m) * d)))) :
    (IsOrthogonalMat (abqcl_cosetOracle (R := R) M) ∧
      abqcl_qnc0Accept inv2 M (abqcl_fYes M) * intCast ((2 : Int) ^ m) =
        intCast ((2 : Int) ^ m - 1) ∧
      abqcl_qnc0Accept inv2 M (fun _ _ => false) = 0) ∧
    (∀ (C : AbqclDQCkOracleCircuit R k m d T)
        (O : Mat (2 ^ k * ((2 ^ m * 2 ^ m) * d)) (2 ^ k * ((2 ^ m * 2 ^ m) * d)) R),
      IsOrthogonalMat O →
      ¬ le (Δ * natCast ((2 ^ m * 2 ^ m) * d))
        (abqcl_dqckTraceUnnorm C O (abqcl_fYes M) - abqcl_dqckTraceUnnorm C O (fun _ _ => false))) ∧
    (∀ B : AbqclWalkReducedBQCL R k m d L T cWalk,
      ¬ le (Δ * natCast ((2 ^ m * 2 ^ m) * d)) (B.gap M)) := by
  obtain ⟨_, hOr, hY, hN⟩ := abqcl_dual_subspace_qnc0_circuit_exact inv2 h2 M
  refine ⟨⟨hOr, hY, hN⟩, fun C O hO => ?_, fun B => ?_⟩
  · refine abqcl_dqck_gap_unreachable M C O hO Δ hΔ (lt_of_le_of_lt ?_ hcount)
    have hT : T ≤ cWalk * L * T := by
      calc T = 1 * T := (Nat.one_mul T).symm
        _ ≤ cWalk * L * T := Nat.mul_le_mul_right T hcL
    refine mul_le_mul_of_nonneg_right_bp
      (mul_le_mul_of_nonneg_left_bp (mul_nonneg (natCast_nonneg_bp _) (natCast_nonneg_bp _))
        (abqcl_natCast_sq_mono hT))
      (mul_nonneg (natCast_nonneg_bp _) (natCast_nonneg_bp _))
  · exact abqcl_dqck_gap_unreachable M B.walk B.obs B.obs_orth Δ hΔ hcount

end DualSubspaceWalkReducedSeparation

end PvPCore
