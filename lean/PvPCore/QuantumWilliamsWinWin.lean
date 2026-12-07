/-
  PvPCore/QuantumWilliamsWinWin.lean
  Non-relativizing Quantum Algorithms-to-Lower-Bounds & Quadratic Simulation Win-Win Architecture
  (100% constructive, `Classical.choice`-free, zero `sorryAx`):

  1. Exact Algebraic Grover / Brassard–Høyer–Mosca–Tapp Quadratic Amplitude Amplification:
     - 2D invariant subspace closure `grover_2d_subspace_closure` and exact Chebyshev recurrence
       `grover_step_recurrence` / `grover_iterate_chebyshev` for `G = (2|u⟩⟨u| - I)(I - 2 P_good)`
       over any `[CommRingOps R]`, preserving `p * a_t^2 + (1 - p) * b_t^2 = 1` and matching
       `ExactSpaceCollapse.chebyshev_T3_amp_coeff` / `chebyshev_T3_orth_coeff` at `t = 1`.
     - Exact 1-query certainty at `p = 1/4` (`grover_one_step_quarter_exact`) and concrete 2-qubit
       `{H, X, Z, CNOT}` `CircuitCode 2` realization over `DyadicQ` (`grover_2qubit_concrete_circuit_exact`).
     - Constructive ordered-ring quadratic amplification bounds (`grover_quadratic_slope_lower_bound`,
       `grover_quadratic_amplification_exists`) reaching acceptance weight `≥ 1/2` in `O(1/√p)`
       steps, juxtaposed against `SensitivityBounds.boolean_or_sensitivity_tradeoff` (`Ω(N)` vs. `O(√N)`
       at `N = 4^m`, `grover_vs_classical_or_quadratic_gap`).

  2. Padded `Gap-CAPP` / `CircuitSAT` Sub-Quadratic `PromiseBQP` Simulation vs. `NEXP ⊈ P/poly`
     Win-Win (Williams `JACM 2014`) & Tseitin Variable-Blowup Ceiling on `#k-SAT`:
     - Integer-exact exponent arithmetic (`exists_m0_poly_lt_two_pow`, `subquadratic_sim_beats_exhaustive_capp`,
       `exists_m0_subquadratic_capp_savings`): any deterministic simulation of `PromiseBQTIME(O(L))`
       with rational exponent `p / q < 2` (`T_D^q ≤ C * T_Q^p`) applied to `L = 2^m * s` yields
       `2^{n - Ω(n)}` deterministic savings (`T_D * 2^{m / (2q)} < 2^{2m}`) for every polynomial
       circuit size `s = A * (n + 1)^k`.
     - Unconditionally mechanized exponent transfer `bqp_subquadratic_or_fast_capp_winwin`,
       concrete Boolean function-family circuit model `williamsEasyWitnessLaw_padded_hardTable_model`
       (via `padded_hardTable_escapes_poly_circuits`), and conditional win-win
       `subquadratic_bqp_disallow_or_circuit_lower_bound` assuming `WilliamsEasyWitnessLaw` as a
       conditional structure premise (bridged to lazy exponential diagonalization in
       `PvPBridge.subquadratic_grover_sat_implies_hard_witness_expLazyDiagonal`).
     - Exact Tseitin blowup ceiling (`tseitin_savings_iff_linear_budget`,
       `tseitin_variable_blowup_stalls_at_superlinear`, `grover_vs_tseitin_poly_circuit_contrast`):
       reducing an `s`-gate circuit on `n` inputs to `V = n + s` variables beats `2^n` under a
       `2^{V / B}` `#3-SAT` solver iff `s < n * (B - 1)`, stalling at `s = n^2` (`n ≥ 5`) even for
       `B = ⌊log₂ V⌋` (and a fortiori `B = ⌊√log₂ V⌋`).

  3. Quantum PAC Learning Implies `BQE ⊈ C[n^k]` (Arunachalam–Grilo–Gur–Oliveira–Sundaram,
     `FOCS 2021`, `arXiv:2012.01920`):
     - Constructive `m = O(log n)` active-bit padded `PSPACE` diagonalizer using `QuantumMCSP.hardTable`
       (`learn_then_diagonalize_escapes_class`, `padded_hardTable_escapes_poly_circuits`, Lemma 3.3).
     - Constructive `Nat`/`Int` polynomial-MGF Chernoff–Hoeffding exponential tail bound with zero
       `Real.exp` (`cubeSum_rademacher_prod_eq_two_pow`, `boolean_hypothesis_approx_count_bound`,
       `dyadic_amgm_nat`, `quantum_hypothesis_approx_count_bound`) and union-bound density `≥ 1/2`
       for `AGG+21` Theorem 3.1 (`agg_theorem_3_1_union_bound_density`,
       `agg_theorem_3_1_quantum_circuit_density`).
     - Unconditionally mechanized PRG-encoded language `L_G` restriction break
       (`prg_language_circuit_restriction_breaks_natprop`, Lemma 3.5), `O(log n)`-active-bit
       circuit diagonalizer (`padded_hardTable_escapes_poly_circuits`, Lemma 3.3), and
       Chernoff–Hoeffding union-bound density (`agg_theorem_3_1_quantum_circuit_density`), composed
       with the conditional complexity-transfer structure premises `AGG21Framework`,
       `UniformQuantumPRGLaw`, and `QuantumLearnerFamily` in `agg_theorem_3_4_natprop_winwin` and
       `agg_theorem_1_learning_implies_bqe_not_subset_poly`.
-/

import PvPCore.MetaCAPP
import PvPCore.QuantumMCSP
import PvPCore.ExactSpaceCollapse

namespace PvPCore

open CommRingOps LinearOrderedCommRing

/-! ============================================================================================
    PART 1: EXACT ALGEBRAIC GROVER / CHEBYSHEV QUADRATIC AMPLITUDE AMPLIFICATION
    ============================================================================================ -/

section GroverAlgebra

variable {R : Type} [CommRingOps R]

/-- Euclidean inner product `∑_i u_i v_i` on `Fin N → R`. -/
def groverDot {N : Nat} (u v : Fin N → R) : R :=
  finSum (fun i : Fin N => u i * v i)

/-- Squared Euclidean norm `∑_i u_i^2` on `Fin N → R`. -/
def groverNormSq {N : Nat} (u : Fin N → R) : R :=
  groverDot u u

/-- Matrix-vector product `(M v)_i = ∑_j M_{i,j} v_j`. -/
def groverMatVec {m n : Nat} (M : Mat m n R) (v : Fin n → R) : Fin m → R :=
  fun i => finSum (fun j : Fin n => M i j * v j)

theorem groverMatVec_matId {N : Nat} (v : Fin N → R) :
    groverMatVec (matId N) v = v := by
  funext i
  simp only [groverMatVec, matId]
  rw [finSum_congr (g := fun j => if i = j then v i else 0)
    (fun j => by by_cases h : i = j <;> simp [h, one_mul, zero_mul])]
  exact finSum_single_right i (v i)

theorem groverMatVec_matMul {a b c : Nat} (A : Mat a b R) (B : Mat b c R) (v : Fin c → R) :
    groverMatVec (matMul A B) v = groverMatVec A (groverMatVec B v) := by
  funext i
  simp only [groverMatVec, matMul]
  calc finSum (fun k => finSum (fun j => A i j * B j k) * v k)
      = finSum (fun k => finSum (fun j => A i j * (B j k * v k))) :=
        finSum_congr (fun k => by rw [← finSum_mul_right]; exact finSum_congr (fun j => mul_assoc _ _ _))
    _ = finSum (fun j => finSum (fun k => A i j * (B j k * v k))) := finSum_comm _
    _ = finSum (fun j => A i j * finSum (fun k => B j k * v k)) :=
        finSum_congr (fun j => finSum_mul_left _ _)

theorem groverMatVec_matPow_succ {N : Nat} (A : Mat N N R) (t : Nat) (v : Fin N → R) :
    groverMatVec (matPow A (t + 1)) v = groverMatVec A (groverMatVec (matPow A t) v) := by
  rw [matPow_succ_left, groverMatVec_matMul]

/-- Diagonal projector `P_good` onto the marked subset `{i | good i = true}`. -/
def groverProjGood {N : Nat} (good : Fin N → Bool) : Mat N N R :=
  fun i j => if i = j ∧ good i then 1 else 0

/-- Grover phase oracle `O_good = I - 2 P_good` flipping the sign on marked basis states. -/
def groverOracle {N : Nat} (good : Fin N → Bool) : Mat N N R :=
  fun i j => if i = j then (if good i then -1 else 1) else 0

/-- Grover diffusion reflection `D_u = 2 |u⟩⟨u| - I` about the state `u`. -/
def groverDiffusion {N : Nat} (u : Fin N → R) : Mat N N R :=
  fun i j => natCast 2 * (u i * u j) - matId N i j

/-- Single Grover iterate `G = D_u O_good = (2 |u⟩⟨u| - I)(I - 2 P_good)`. -/
def groverIterate {N : Nat} (u : Fin N → R) (good : Fin N → Bool) : Mat N N R :=
  matMul (groverDiffusion u) (groverOracle good)

theorem groverProjGood_idempotent {N : Nat} (good : Fin N → Bool) :
    matMul (groverProjGood (R := R) good) (groverProjGood good) = groverProjGood good := by
  funext i j
  simp only [matMul, groverProjGood]
  rw [finSum_eq_single i (fun k hk => by simp [Ne.symm hk, zero_mul])]
  by_cases hij : i = j
  · subst hij
    cases good i <;> simp [mul_one, mul_zero]
  · simp [hij, mul_zero]

theorem groverOracle_symm {N : Nat} (good : Fin N → Bool) :
    transpose (groverOracle (R := R) good) = groverOracle good := by
  funext i j
  simp only [transpose, groverOracle]
  by_cases hij : j = i
  · subst hij; simp
  · simp [hij, Ne.symm hij]

theorem groverOracle_sq {N : Nat} (good : Fin N → Bool) :
    matMul (groverOracle (R := R) good) (groverOracle good) = matId N := by
  funext i j
  simp only [matMul, groverOracle, matId]
  rw [finSum_eq_single i (fun k hk => by simp [Ne.symm hk, zero_mul])]
  by_cases hij : i = j
  · subst hij
    cases h : good i
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact one_mul 1
    · simp only [↓reduceIte]; rw [neg_mul_neg, one_mul]
  · simp [hij, mul_zero]

theorem groverOracle_orthogonal {N : Nat} (good : Fin N → Bool) :
    IsOrthogonalMat (groverOracle (R := R) good) := by
  rw [IsOrthogonalMat, groverOracle_symm]
  exact ⟨groverOracle_sq good, groverOracle_sq good⟩

theorem groverDiffusion_symm {N : Nat} (u : Fin N → R) :
    transpose (groverDiffusion u) = groverDiffusion u := by
  funext i j
  simp only [transpose, groverDiffusion, matId]
  by_cases hij : j = i
  · subst hij; simp [mul_comm]
  · simp only [hij, Ne.symm hij, ↓reduceIte]
    rw [mul_comm (u j) (u i)]

theorem groverDiffusion_sq {N : Nat} (u : Fin N → R) (hunit : groverNormSq u = 1) :
    matMul (groverDiffusion u) (groverDiffusion u) = matId N := by
  funext i j
  simp only [matMul, groverDiffusion]
  have hexp : ∀ k : Fin N,
      (natCast 2 * (u i * u k) - matId N i k) * (natCast 2 * (u k * u j) - matId N k j) =
        natCast 4 * (u i * u j) * (u k * u k) -
        (if i = k then natCast 2 * (u k * u j) else 0) -
        (if k = j then natCast 2 * (u i * u k) else 0) +
        (if i = k then matId N k j else 0) := by
    intro k
    by_cases hik : i = k <;> by_cases hkj : k = j
    · subst hik; subst hkj
      simp only [matId, ↓reduceIte]; poly_ring_r
    · subst hik
      simp only [matId, hkj, ↓reduceIte]; poly_ring_r
    · subst hkj
      simp only [matId, hik, ↓reduceIte]; poly_ring_r
    · simp only [matId, hik, hkj, ↓reduceIte]; poly_ring_r
  rw [finSum_congr hexp, finSum_add, finSum_sub, finSum_sub, finSum_mul_left]
  have hnorm : finSum (fun k : Fin N => u k * u k) = 1 := hunit
  rw [hnorm, mul_one]
  have hs1 : finSum (fun k : Fin N => if i = k then natCast 2 * (u k * u j) else 0) =
      natCast 2 * (u i * u j) := by
    rw [finSum_eq_single i (fun k hk => by simp [Ne.symm hk])]; simp
  have hs2 : finSum (fun k : Fin N => if k = j then natCast 2 * (u i * u k) else 0) =
      natCast 2 * (u i * u j) := by
    rw [finSum_eq_single j (fun k hk => by simp [hk])]; simp
  have hs3 : finSum (fun k : Fin N => if i = k then matId N (R := R) k j else 0) = matId N i j := by
    refine (finSum_eq_single (f := fun k : Fin N => if i = k then matId N (R := R) k j else 0) i
      (fun k hk => by simp [Ne.symm hk])).trans ?_
    simp
  rw [hs1, hs2, hs3]
  poly_ring_r

theorem groverDiffusion_orthogonal {N : Nat} (u : Fin N → R) (hunit : groverNormSq u = 1) :
    IsOrthogonalMat (groverDiffusion u) := by
  rw [IsOrthogonalMat, groverDiffusion_symm]
  exact ⟨groverDiffusion_sq u hunit, groverDiffusion_sq u hunit⟩

theorem groverIterate_orthogonal {N : Nat} (u : Fin N → R) (good : Fin N → Bool)
    (hunit : groverNormSq u = 1) :
    IsOrthogonalMat (groverIterate u good) := by
  unfold groverIterate IsOrthogonalMat
  rw [transpose_matMul, groverDiffusion_symm, groverOracle_symm]
  refine ⟨?_, ?_⟩
  · rw [matMul_assoc, ← matMul_assoc (groverDiffusion u), groverDiffusion_sq u hunit,
        matMul_id_left, groverOracle_sq good]
  · rw [matMul_assoc, ← matMul_assoc (groverOracle good), groverOracle_sq good,
        matMul_id_left, groverDiffusion_sq u hunit]

/-- Marked acceptance weight `p = ‖P_good u‖² = ∑_{good i} u_i^2`. -/
def groverAcceptWeight {N : Nat} (u : Fin N → R) (good : Fin N → Bool) : R :=
  finSum (fun i : Fin N => if good i then u i * u i else 0)

/-- Unmarked weight `‖(I - P_good) u‖² = ∑_{¬good i} u_i^2`. -/
def groverBadWeight {N : Nat} (u : Fin N → R) (good : Fin N → Bool) : R :=
  finSum (fun i : Fin N => if good i then 0 else u i * u i)

theorem groverAcceptWeight_add_badWeight {N : Nat} (u : Fin N → R) (good : Fin N → Bool) :
    groverAcceptWeight u good + groverBadWeight u good = groverNormSq u := by
  unfold groverAcceptWeight groverBadWeight groverNormSq groverDot
  rw [← finSum_add]
  apply finSum_congr
  intro i
  cases good i
  · simp [zero_add]
  · simp [add_zero]

theorem groverBadWeight_eq_one_sub {N : Nat} (u : Fin N → R) (good : Fin N → Bool)
    (hunit : groverNormSq u = 1) :
    groverBadWeight u good = 1 - groverAcceptWeight u good := by
  have h := groverAcceptWeight_add_badWeight u good
  rw [hunit] at h
  rw [← h]; poly_ring_r

/-- Vector in the 2D Grover invariant subspace `span{|u_good⟩, |u_bad⟩}` with scalar coordinates
    `(a, b)`: equals `a * u_i` on marked indices and `b * u_i` on unmarked indices.
    This root-free parameterization works over any commutative ring `R`. -/
def groverSubVec {N : Nat} (u : Fin N → R) (good : Fin N → Bool) (a b : R) : Fin N → R :=
  fun i => if good i then a * u i else b * u i

theorem groverSubVec_init {N : Nat} (u : Fin N → R) (good : Fin N → Bool) :
    groverSubVec u good 1 1 = u := by
  funext i; unfold groverSubVec; cases good i <;> simp [one_mul]

/-- Exact marked squared norm of `groverSubVec u good a b` equals `(a * a) * p`. -/
theorem groverSubVec_goodNormSq {N : Nat} (u : Fin N → R) (good : Fin N → Bool) (a b : R) :
    groverAcceptWeight (groverSubVec u good a b) good = (a * a) * groverAcceptWeight u good := by
  unfold groverAcceptWeight groverSubVec
  rw [← finSum_mul_left]
  apply finSum_congr
  intro i
  cases good i
  · simp [mul_zero]
  · simp only [↓reduceIte]; poly_ring_r

/-- Exact unmarked squared norm of `groverSubVec u good a b` equals `(b * b) * (1 - p)`. -/
theorem groverSubVec_badNormSq {N : Nat} (u : Fin N → R) (good : Fin N → Bool)
    (hunit : groverNormSq u = 1) (a b : R) :
    groverBadWeight (groverSubVec u good a b) good = (b * b) * (1 - groverAcceptWeight u good) := by
  rw [← groverBadWeight_eq_one_sub u good hunit]
  unfold groverBadWeight groverSubVec
  rw [← finSum_mul_left]
  apply finSum_congr
  intro i
  cases good i
  · simp only [Bool.false_eq_true, ↓reduceIte]; poly_ring_r
  · simp [mul_zero]

theorem groverSubVec_normSq {N : Nat} (u : Fin N → R) (good : Fin N → Bool)
    (hunit : groverNormSq u = 1) (a b : R) :
    groverNormSq (groverSubVec u good a b) =
      groverAcceptWeight u good * (a * a) + (1 - groverAcceptWeight u good) * (b * b) := by
  rw [← groverAcceptWeight_add_badWeight, groverSubVec_goodNormSq, groverSubVec_badNormSq u good hunit]
  poly_ring_r

/-- Exact action of `O_good` on `groverSubVec u good a b`: negates the marked coordinate `a`. -/
theorem groverOracle_subVec {N : Nat} (u : Fin N → R) (good : Fin N → Bool) (a b : R) :
    groverMatVec (groverOracle good) (groverSubVec u good a b) =
      groverSubVec u good (-a) b := by
  funext i
  simp only [groverMatVec, groverOracle, groverSubVec]
  rw [finSum_eq_single i (fun j hj => by simp [Ne.symm hj, zero_mul])]
  cases good i
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact one_mul _
  · simp only [↓reduceIte]; poly_ring_r

/-- Exact inner product `⟨u, groverSubVec u good a b⟩ = a * p + b * (1 - p)`. -/
theorem groverDot_subVec {N : Nat} (u : Fin N → R) (good : Fin N → Bool)
    (hunit : groverNormSq u = 1) (a b : R) :
    groverDot u (groverSubVec u good a b) =
      a * groverAcceptWeight u good + b * (1 - groverAcceptWeight u good) := by
  rw [← groverBadWeight_eq_one_sub u good hunit]
  unfold groverDot groverSubVec groverAcceptWeight groverBadWeight
  rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_add]
  apply finSum_congr
  intro i
  cases good i
  · simp only [Bool.false_eq_true, ↓reduceIte]; poly_ring_r
  · simp only [↓reduceIte]; poly_ring_r

/-- Exact action of `D_u = 2|u⟩⟨u| - I` on any vector `v`: `(D_u v)_i = 2 ⟨u, v⟩ u_i - v_i`. -/
theorem groverDiffusion_matVec {N : Nat} (u v : Fin N → R) (i : Fin N) :
    groverMatVec (groverDiffusion u) v i = natCast 2 * groverDot u v * u i - v i := by
  simp only [groverMatVec, groverDiffusion, groverDot]
  have h1 : finSum (fun j : Fin N => (natCast 2 * (u i * u j) - matId N i j) * v j) =
      finSum (fun j : Fin N => natCast 2 * u i * (u j * v j)) -
      finSum (fun j : Fin N => matId N i j * v j) := by
    rw [← finSum_sub]
    apply finSum_congr
    intro j; poly_ring_r
  rw [h1, finSum_mul_left]
  have h2 : finSum (fun j : Fin N => matId N i j * v j) = v i := by
    rw [finSum_eq_single i (fun j hj => by simp [matId, Ne.symm hj, zero_mul])]
    simp [matId, one_mul]
  rw [h2]; poly_ring_r

/-- **`grover_2d_subspace_closure`**:
    For any normalized state `u` (`‖u‖² = 1`) and marked predicate `good` with acceptance weight
    `p = ‖P_good u‖²`, the Grover iterate `G = (2|u⟩⟨u| - I)(I - 2 P_good)` preserves the 2D
    subspace `span{|u_good⟩, |u_bad⟩}` via the exact unimodular matrix
    `[[1 - 2p, 2(1 - p)], [-2p, 1 - 2p]]`. -/
theorem grover_2d_subspace_closure {N : Nat} (u : Fin N → R) (good : Fin N → Bool)
    (hunit : groverNormSq u = 1) (a b : R) :
    let p := groverAcceptWeight u good
    groverMatVec (groverIterate u good) (groverSubVec u good a b) =
      groverSubVec u good
        ((1 - natCast 2 * p) * a + natCast 2 * (1 - p) * b)
        (-(natCast 2 * p) * a + (1 - natCast 2 * p) * b) := by
  dsimp only
  unfold groverIterate
  rw [groverMatVec_matMul, groverOracle_subVec]
  funext i
  rw [groverDiffusion_matVec, groverDot_subVec u good hunit (-a) b]
  unfold groverSubVec
  cases good i
  · simp only [Bool.false_eq_true, ↓reduceIte]; poly_ring_r
  · simp only [↓reduceIte]; poly_ring_r

/-- The exact `2 × 2` Grover step matrix `M(p) = [[1 - 2p, 2(1 - p)], [-2p, 1 - 2p]]`. -/
def groverStepMat (p : R) : Mat 2 2 R :=
  fun i j => match i.val, j.val with
    | 0, 0 => 1 - natCast 2 * p
    | 0, 1 => natCast 2 * (1 - p)
    | 1, 0 => -(natCast 2 * p)
    | 1, 1 => 1 - natCast 2 * p
    | _, _ => 0

theorem groverStepMat_det_one (p : R) :
    groverStepMat p 0 0 * groverStepMat p 1 1 - groverStepMat p 0 1 * groverStepMat p 1 0 = 1 := by
  simp only [groverStepMat, Fin.val_zero, Fin.val_one]; poly_ring_r

private theorem fin2_sum_gv {f : Fin 2 → R} : finSum f = f 0 + f 1 := by
  show (0 + f 0) + f 1 = f 0 + f 1; rw [zero_add]

/-- Cayley–Hamilton identity for the Grover rotation matrix:
    `M(p)^2 - 2(1 - 2p) M(p) + I_2 = 0`. -/
theorem groverStepMat_cayley_hamilton (p : R) :
    matAdd (matSub (matMul (groverStepMat p) (groverStepMat p))
      (matScale (natCast 2 * (1 - natCast 2 * p)) (groverStepMat p))) (matId 2) =
      matZero 2 2 := by
  funext ⟨i, hi⟩ ⟨j, hj⟩
  match i, j with
  | 0, 0 | 1, 1 =>
      simp only [matAdd, matSub, matMul, matScale, matId, matZero, fin2_sum_gv,
        groverStepMat, Fin.val_zero, Fin.val_one, ↓reduceIte]
      poly_ring_r
  | 0, 1 =>
      have hne : (⟨0, hi⟩ : Fin 2) ≠ ⟨1, hj⟩ := fun h => by cases h
      simp only [matAdd, matSub, matMul, matScale, matId, matZero, fin2_sum_gv,
        groverStepMat, Fin.val_zero, Fin.val_one, hne, ↓reduceIte]
      poly_ring_r
  | 1, 0 =>
      have hne : (⟨1, hi⟩ : Fin 2) ≠ ⟨0, hj⟩ := fun h => by cases h
      simp only [matAdd, matSub, matMul, matScale, matId, matZero, fin2_sum_gv,
        groverStepMat, Fin.val_zero, Fin.val_one, hne, ↓reduceIte]
      poly_ring_r
  | n + 2, _ => exact False.elim (Nat.not_lt_zero n (Nat.lt_of_add_lt_add_right hi))
  | _, n + 2 => exact False.elim (Nat.not_lt_zero n (Nat.lt_of_add_lt_add_right hj))

/-- Coupled exact Grover subspace coordinate pair `(a_t, b_t)` after `t` iterates of `G`. -/
def groverCoeffPair (p : R) : Nat → R × R
  | 0 => (1, 1)
  | t + 1 =>
      let (a, b) := groverCoeffPair p t
      ((1 - natCast 2 * p) * a + natCast 2 * (1 - p) * b,
       -(natCast 2 * p) * a + (1 - natCast 2 * p) * b)

/-- Marked-subspace amplification multiplier `a_t` after `t` Grover steps. -/
def groverCoeffA (p : R) (t : Nat) : R := (groverCoeffPair p t).1

/-- Unmarked-subspace residual multiplier `b_t` after `t` Grover steps. -/
def groverCoeffB (p : R) (t : Nat) : R := (groverCoeffPair p t).2

@[simp] theorem groverCoeffA_zero (p : R) : groverCoeffA p 0 = 1 := rfl
@[simp] theorem groverCoeffB_zero (p : R) : groverCoeffB p 0 = 1 := rfl

theorem groverCoeffA_succ (p : R) (t : Nat) :
    groverCoeffA p (t + 1) =
      (1 - natCast 2 * p) * groverCoeffA p t + natCast 2 * (1 - p) * groverCoeffB p t := rfl

theorem groverCoeffB_succ (p : R) (t : Nat) :
    groverCoeffB p (t + 1) =
      -(natCast 2 * p) * groverCoeffA p t + (1 - natCast 2 * p) * groverCoeffB p t := rfl

theorem groverCoeffA_one (p : R) : groverCoeffA p 1 = natCast 3 - natCast 4 * p := by
  rw [groverCoeffA_succ, groverCoeffA_zero, groverCoeffB_zero]; poly_ring_r

theorem groverCoeffB_one (p : R) : groverCoeffB p 1 = 1 - natCast 4 * p := by
  rw [groverCoeffB_succ, groverCoeffA_zero, groverCoeffB_zero]; poly_ring_r

/-- Fundamental telescoping identity: `a_{t+1} - b_{t+1} = a_t + b_t`, i.e., `a_{t+1} = a_t + b_t + b_{t+1}`. -/
theorem groverCoeff_diff_succ (p : R) (t : Nat) :
    groverCoeffA p (t + 1) - groverCoeffB p (t + 1) = groverCoeffA p t + groverCoeffB p t := by
  rw [groverCoeffA_succ, groverCoeffB_succ]; poly_ring_r

theorem groverCoeffA_eq_add_B (p : R) (t : Nat) :
    groverCoeffA p (t + 1) = groverCoeffA p t + groverCoeffB p t + groverCoeffB p (t + 1) := by
  have h := groverCoeff_diff_succ p t
  rw [← h]; poly_ring_r

/-- Exact 1-step quadratic form invariance: `p * a'^2 + (1 - p) * b'^2 = p * a^2 + (1 - p) * b^2`. -/
theorem grover_quad_invariant_step (p a b : R) :
    let a' := (1 - natCast 2 * p) * a + natCast 2 * (1 - p) * b
    let b' := -(natCast 2 * p) * a + (1 - natCast 2 * p) * b
    p * (a' * a') + (1 - p) * (b' * b') = p * (a * a) + (1 - p) * (b * b) := by
  dsimp only; poly_ring_r

/-- Exact conservation of total probability `p * a_t^2 + (1 - p) * b_t^2 = 1` for every `t`. -/
theorem grover_norm_invariant (p : R) (t : Nat) :
    p * (groverCoeffA p t * groverCoeffA p t) +
      (1 - p) * (groverCoeffB p t * groverCoeffB p t) = 1 := by
  induction t with
  | zero => simp only [groverCoeffA_zero, groverCoeffB_zero]; poly_ring_r
  | succ t ih =>
      rw [groverCoeffA_succ, groverCoeffB_succ, grover_quad_invariant_step, ih]

/-- Chebyshev polynomial of the second kind `U_k(x)`: `U_0 = 1`, `U_1 = 2x`, `U_{k+2} = 2x U_{k+1} - U_k`. -/
def chebyshevU (x : R) : Nat → R
  | 0 => 1
  | 1 => natCast 2 * x
  | k + 2 => natCast 2 * x * chebyshevU x (k + 1) - chebyshevU x k

/-- Exact 3-term Chebyshev recurrence for both Grover multipliers `(a_t, b_t)` and closed-form
    identification `a_t = U_t(1 - 2p) + U_{t-1}(1 - 2p)`, `b_t = U_t(1 - 2p) - U_{t-1}(1 - 2p)`. -/
theorem grover_iterate_chebyshev (p : R) (t : Nat) :
    (groverCoeffA p (t + 2) = natCast 2 * (1 - natCast 2 * p) * groverCoeffA p (t + 1) - groverCoeffA p t) ∧
    (groverCoeffB p (t + 2) = natCast 2 * (1 - natCast 2 * p) * groverCoeffB p (t + 1) - groverCoeffB p t) ∧
    (groverCoeffA p (t + 1) = chebyshevU (1 - natCast 2 * p) (t + 1) + chebyshevU (1 - natCast 2 * p) t) ∧
    (groverCoeffB p (t + 1) = chebyshevU (1 - natCast 2 * p) (t + 1) - chebyshevU (1 - natCast 2 * p) t) := by
  have hrecA : ∀ k : Nat, groverCoeffA p (k + 2) =
      natCast 2 * (1 - natCast 2 * p) * groverCoeffA p (k + 1) - groverCoeffA p k := fun k => by
    rw [groverCoeffA_succ, groverCoeffA_succ, groverCoeffB_succ]; poly_ring_r
  have hrecB : ∀ k : Nat, groverCoeffB p (k + 2) =
      natCast 2 * (1 - natCast 2 * p) * groverCoeffB p (k + 1) - groverCoeffB p k := fun k => by
    rw [groverCoeffB_succ, groverCoeffA_succ, groverCoeffB_succ]; poly_ring_r
  have hclosed : ∀ k : Nat,
      (groverCoeffA p (k + 1) = chebyshevU (1 - natCast 2 * p) (k + 1) + chebyshevU (1 - natCast 2 * p) k) ∧
      (groverCoeffB p (k + 1) = chebyshevU (1 - natCast 2 * p) (k + 1) - chebyshevU (1 - natCast 2 * p) k) ∧
      (groverCoeffA p (k + 2) = chebyshevU (1 - natCast 2 * p) (k + 2) + chebyshevU (1 - natCast 2 * p) (k + 1)) ∧
      (groverCoeffB p (k + 2) = chebyshevU (1 - natCast 2 * p) (k + 2) - chebyshevU (1 - natCast 2 * p) (k + 1)) := by
    intro k
    induction k with
    | zero =>
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [groverCoeffA_one]; simp only [chebyshevU]; poly_ring_r
        · rw [groverCoeffB_one]; simp only [chebyshevU]; poly_ring_r
        · rw [hrecA 0, groverCoeffA_one, groverCoeffA_zero]; simp only [chebyshevU]; poly_ring_r
        · rw [hrecB 0, groverCoeffB_one, groverCoeffB_zero]; simp only [chebyshevU]; poly_ring_r
    | succ k ih =>
        refine ⟨ih.2.2.1, ih.2.2.2, ?_, ?_⟩
        · rw [hrecA (k + 1), ih.2.2.1, ih.1]
          simp only [chebyshevU]; poly_ring_r
        · rw [hrecB (k + 1), ih.2.2.2, ih.2.1]
          simp only [chebyshevU]; poly_ring_r
  exact ⟨hrecA t, hrecB t, (hclosed t).1, (hclosed t).2.1⟩

/-- **`grover_step_recurrence`**:
    Iterating `G = (2|u⟩⟨u| - I)(I - 2 P_good)` `t` times on `u` stays inside the 2D subspace with
    exact coordinates `(groverCoeffA p t, groverCoeffB p t)`, preserves `p * a_t^2 + (1 - p) * b_t^2 = 1`,
    and has exact marked acceptance weight `p * a_t^2`. -/
theorem grover_step_recurrence {N : Nat} (u : Fin N → R) (good : Fin N → Bool)
    (hunit : groverNormSq u = 1) (t : Nat) :
    let p := groverAcceptWeight u good
    groverMatVec (matPow (groverIterate u good) t) u =
      groverSubVec u good (groverCoeffA p t) (groverCoeffB p t) ∧
    groverAcceptWeight (groverMatVec (matPow (groverIterate u good) t) u) good =
      p * (groverCoeffA p t * groverCoeffA p t) ∧
    p * (groverCoeffA p t * groverCoeffA p t) +
      (1 - p) * (groverCoeffB p t * groverCoeffB p t) = 1 := by
  dsimp only
  have hvec : groverMatVec (matPow (groverIterate u good) t) u =
      groverSubVec u good (groverCoeffA (groverAcceptWeight u good) t)
        (groverCoeffB (groverAcceptWeight u good) t) := by
    induction t with
    | zero =>
        change groverMatVec (matId N) u = groverSubVec u good 1 1
        rw [groverMatVec_matId, groverSubVec_init]
    | succ t ih =>
        rw [groverMatVec_matPow_succ, ih]
        exact grover_2d_subspace_closure u good hunit _ _
  refine ⟨hvec, ?_, grover_norm_invariant (groverAcceptWeight u good) t⟩
  rw [hvec, groverSubVec_goodNormSq, mul_comm]

/-- Direct algebraic link to `ExactSpaceCollapse`'s 3-round oblivious amplitude amplification
    (`chebyshev_T3_amp_coeff` and `chebyshev_T3_orth_coeff`) at `p = α^2`, `t = 1`. -/
theorem grover_step1_matches_chebyshev_T3 (α β : R) :
    groverCoeffA (α * α) 1 * α = chebyshev_T3_amp_coeff α ∧
    groverCoeffB (α * α) 1 * β = chebyshev_T3_orth_coeff α β := by
  rw [groverCoeffA_one, groverCoeffB_one]
  unfold chebyshev_T3_amp_coeff chebyshev_T3_orth_coeff
  refine ⟨by poly_ring_r, by poly_ring_r⟩

/-- **`grover_one_step_quarter_exact`**:
    At `p = 1/4` (`4 * p = 1`, e.g. `1` marked item out of `N = 4`), `1` Grover iterate boosts
    acceptance weight from `1/4` to **`1` (`100%` exact, `0` unmarked leakage)**. -/
theorem grover_one_step_quarter_exact {N : Nat} (u : Fin N → R) (good : Fin N → Bool)
    (hunit : groverNormSq u = 1)
    (hquarter : natCast 4 * groverAcceptWeight u good = 1) :
    let p := groverAcceptWeight u good
    groverCoeffA p 1 = natCast 2 ∧
    groverCoeffB p 1 = 0 ∧
    p * (groverCoeffA p 1 * groverCoeffA p 1) = 1 ∧
    groverMatVec (groverIterate u good) u = (fun i => if good i then natCast 2 * u i else 0) ∧
    groverAcceptWeight (groverMatVec (groverIterate u good) u) good = 1 := by
  dsimp only
  have hA : groverCoeffA (groverAcceptWeight u good) 1 = natCast 2 := by
    rw [groverCoeffA_one, hquarter]; poly_ring_r
  have hB : groverCoeffB (groverAcceptWeight u good) 1 = 0 := by
    rw [groverCoeffB_one, hquarter]; poly_ring_r
  have hprob : groverAcceptWeight u good *
      (groverCoeffA (groverAcceptWeight u good) 1 * groverCoeffA (groverAcceptWeight u good) 1) = 1 := by
    rw [hA]
    calc groverAcceptWeight u good * (natCast 2 * natCast 2)
        = natCast 4 * groverAcceptWeight u good := by poly_ring_r
      _ = 1 := hquarter
  have hstep := grover_step_recurrence u good hunit 1
  have hpow1 : matPow (groverIterate u good) 1 = groverIterate u good := by
    show matMul (matId N) (groverIterate u good) = groverIterate u good
    exact matMul_id_left _
  rw [hpow1] at hstep
  have hvec : groverMatVec (groverIterate u good) u =
      (fun i => if good i then natCast 2 * u i else 0) := by
    rw [hstep.1, hA, hB]
    funext i; unfold groverSubVec; cases good i <;> simp [zero_mul]
  refine ⟨hA, hB, hprob, hvec, ?_⟩
  rw [hstep.2.1, hprob]

end GroverAlgebra

/-! ### Part 1B: Concrete 2-Qubit `CircuitCode 2` Grover Realization over `DyadicQ` -/

section Concrete2QubitGrover

/-- Uniform 2-qubit state `|++⟩ = (1/2, 1/2, 1/2, 1/2)` in `DyadicQ`. -/
def grover2QubitUniform : Fin 4 → DyadicQ :=
  fun _ => DyadicQ.mk Dyadic.half

/-- Marked predicate identifying `|11⟩` (index `3 : Fin 4`). -/
def groverMark11 : Fin 4 → Bool :=
  fun i => decide (i.val = 3)

/-- 2-qubit uniform state preparation `H_0 · H_1`. -/
def grover2QubitInit : CircuitCode 2 :=
  [.hadamard 0, .hadamard 1]

/-- Exact `CZ_{0,1} = H_1 · CNOT_{0,1} · H_1` phase oracle flipping `|11⟩`. -/
def grover2QubitOracle : CircuitCode 2 :=
  [.hadamard 1, .cnot 0 1 (by decide), .hadamard 1]

/-- Exact 2-qubit `X_0 · X_1` bit-flip layer. -/
def grover2QubitXX : CircuitCode 2 :=
  [.pauliX 0, .pauliX 1]

/-- Exact 2-qubit diffusion `-(2|++⟩⟨++| - I_4) = (H_0 H_1)(X_0 X_1) CZ_{0,1} (X_0 X_1)(H_0 H_1)`. -/
def grover2QubitDiffusion : CircuitCode 2 :=
  grover2QubitInit ++ grover2QubitXX ++ grover2QubitOracle ++ grover2QubitXX ++ grover2QubitInit

/-- Full 1-iteration 2-qubit Grover circuit preparing `|++⟩`, querying `CZ_{0,1}` once, and
    applying diffusion. -/
def grover2QubitCircuit : CircuitCode 2 :=
  grover2QubitInit ++ grover2QubitOracle ++ grover2QubitDiffusion

/-- Explicit `4 × 4` `H ⊗ H` matrix in `DyadicQ` for fast compositional verification. -/
private def h2MatDyadic : Mat 4 4 DyadicQ :=
  fun i j =>
    let s : Int :=
      (if (i.val / 2 == 1) && (j.val / 2 == 1) then -1 else 1) *
      (if (i.val % 2 == 1) && (j.val % 2 == 1) then -1 else 1)
    DyadicQ.mk ⟨s, 0, 1⟩

/-- Explicit `4 × 4` `X ⊗ X` permutation matrix in `DyadicQ`. -/
private def xxMatDyadic : Mat 4 4 DyadicQ :=
  fun i j => if i.val + j.val = 3 then 1 else 0

private theorem eval_grover2QubitInit :
    evalCircuitMat grover2QubitInit = h2MatDyadic := by
  funext i j; revert i j; decide

private theorem eval_grover2QubitXX :
    evalCircuitMat grover2QubitXX = xxMatDyadic := by
  funext i j; revert i j; decide

private theorem eval_grover2QubitOracle :
    evalCircuitMat grover2QubitOracle = groverOracle groverMark11 := by
  funext i j; revert i j; decide

private theorem eval_grover2QubitDiffusion :
    evalCircuitMat grover2QubitDiffusion = matNeg (groverDiffusion grover2QubitUniform) := by
  unfold grover2QubitDiffusion
  simp only [evalCircuitMat_append, eval_grover2QubitInit, eval_grover2QubitXX, eval_grover2QubitOracle]
  funext i j; revert i j; decide

/-- **`grover_2qubit_concrete_circuit_exact`**:
    On 2 qubits (`N = 4`) over `DyadicQ`, the explicit `{H, X, CNOT}` circuit `grover2QubitCircuit`
    is orthogonal, its single iterate `grover2QubitOracle ++ grover2QubitDiffusion` equals
    `-groverIterate grover2QubitUniform groverMark11`, and starting from `|00⟩` it lands on `|11⟩`
    with amplitude `-1` and exact Born probability `1` (`0` error) in a single oracle query. -/
theorem grover_2qubit_concrete_circuit_exact :
    groverNormSq grover2QubitUniform = 1 ∧
    natCast 4 * groverAcceptWeight grover2QubitUniform groverMark11 = 1 ∧
    IsOrthogonalMat (evalCircuitMat grover2QubitCircuit) ∧
    evalCircuitMat (grover2QubitOracle ++ grover2QubitDiffusion) =
      matNeg (groverIterate grover2QubitUniform groverMark11) ∧
    (∀ i : Fin 4, evalCircuitMat grover2QubitCircuit i ⟨0, by decide⟩ =
      if i.val = 3 then (-1 : DyadicQ) else 0) ∧
    groverAcceptWeight (fun i => evalCircuitMat grover2QubitCircuit i ⟨0, by decide⟩) groverMark11 = 1 := by
  have hnorm : groverNormSq grover2QubitUniform = 1 := by decide
  have hqtr : natCast 4 * groverAcceptWeight grover2QubitUniform groverMark11 = 1 := by decide
  have hiter : evalCircuitMat (grover2QubitOracle ++ grover2QubitDiffusion) =
      matNeg (groverIterate grover2QubitUniform groverMark11) := by
    rw [evalCircuitMat_append, eval_grover2QubitOracle, eval_grover2QubitDiffusion]
    unfold groverIterate
    funext i j
    simp only [matMul, matNeg]
    rw [← finSum_neg]
    exact finSum_congr (fun k => neg_mul _ _)
  have hcol0 : ∀ i : Fin 4, evalCircuitMat grover2QubitCircuit i ⟨0, by decide⟩ =
      if i.val = 3 then (-1 : DyadicQ) else 0 := by
    have hcirc : evalCircuitMat grover2QubitCircuit =
        matMul (matNeg (groverIterate grover2QubitUniform groverMark11)) h2MatDyadic := by
      unfold grover2QubitCircuit
      rw [List.append_assoc, evalCircuitMat_append, eval_grover2QubitInit, hiter]
    have hinit0 : (fun k : Fin 4 => h2MatDyadic k ⟨0, by decide⟩) = grover2QubitUniform := by
      funext k; revert k; decide
    have hexact := (grover_one_step_quarter_exact grover2QubitUniform groverMark11 hnorm hqtr).2.2.2.1
    intro i
    rw [hcirc]
    show finSum (fun k : Fin 4 => matNeg (groverIterate grover2QubitUniform groverMark11) i k *
      h2MatDyadic k ⟨0, by decide⟩) = _
    have hneg : finSum (fun k : Fin 4 => matNeg (groverIterate grover2QubitUniform groverMark11) i k *
        h2MatDyadic k ⟨0, by decide⟩) =
        -(groverMatVec (groverIterate grover2QubitUniform groverMark11) grover2QubitUniform i) := by
      rw [← hinit0]
      unfold groverMatVec matNeg
      rw [← finSum_neg]
      exact finSum_congr (fun k => neg_mul _ _)
    rw [hneg, hexact]
    revert i; decide
  refine ⟨hnorm, hqtr, evalCircuitMat_orthogonal grover2QubitCircuit, hiter, hcol0, ?_⟩
  unfold groverAcceptWeight
  rw [finSum_congr (g := fun i : Fin 4 =>
      if groverMark11 i then (if i.val = 3 then (-1 : DyadicQ) else 0) *
        (if i.val = 3 then (-1 : DyadicQ) else 0) else 0) (fun i => by dsimp only; rw [hcol0 i])]
  decide

end Concrete2QubitGrover

/-! ### Part 1C: Ordered-Ring Quadratic Slope & `O(1/√p)` Constant-Weight Amplification Bounds -/

section GroverOrderedBounds

variable {R : Type} [LinearOrderedCommRing R]

private theorem le_of_sub_nonneg_gv {a b : R} (h : le 0 (b - a)) : le a b :=
  (le_iff_sub_nonneg a b).mpr h

private theorem le_of_sq_le_sq_nonneg {a b : R} (ha : le 0 a) (hb : le 0 b)
    (hsq : le (a * a) (b * b)) : le a b := by
  rcases lt_trichotomy a b with hlt | heq | hgt
  · exact Or.inl hlt
  · exact Or.inr heq
  · exfalso
    have hpos1 : 0 < a - b := (sub_pos_iff a b).mpr hgt
    have hpos2 : 0 < a + b := add_pos_of_nonneg_of_pos ha (lt_of_le_of_lt hb hgt) |> fun h => by
      rw [add_comm]; exact add_pos_of_nonneg_of_pos hb (lt_of_le_of_lt hb hgt)
    have hdiff : 0 < a * a - b * b := by
      rw [show a * a - b * b = (a - b) * (a + b) by poly_ring_r]
      exact mul_pos hpos1 hpos2
    exact not_lt_of_le_ord hsq ((sub_pos_iff _ _).mp hdiff)

private theorem lt_of_sq_lt_sq_nonneg {a b : R} (hb : le 0 b) (hsq : a * a < b * b) : a < b := by
  rcases lt_trichotomy a b with hlt | heq | hgt
  · exact hlt
  · subst heq; exact absurd hsq (lt_irrefl _)
  · exfalso
    have hpos1 : 0 < a - b := (sub_pos_iff a b).mpr hgt
    have hpos2 : 0 < a + b := by
      rw [add_comm]; exact add_pos_of_nonneg_of_pos hb (lt_of_le_of_lt hb hgt)
    have hdiff : 0 < a * a - b * b := by
      rw [show a * a - b * b = (a - b) * (a + b) by poly_ring_r]
      exact mul_pos hpos1 hpos2
    exact lt_asymm hsq ((sub_pos_iff _ _).mp hdiff)

private theorem natCast_le_natCast {m n : Nat} (h : m ≤ n) : le (natCast m : R) (natCast n) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [natCast_add, le_iff_sub_nonneg, show (natCast m + natCast d : R) - natCast m = natCast d by poly_ring_r]
  exact natCast_nonneg d

/-- **`grover_quadratic_slope_lower_bound`**:
    Over any `[LinearOrderedCommRing R]` with `0 ≤ p`, throughout the monotone window
    `2 * t * (t + 1) * p ≤ 1`:
    1. `1 - 2 t (t + 1) p ≤ b_t ≤ 1`,
    2. `(2 t + 1) (1 - 2 t (t + 1) p) ≤ a_t ≤ 2 t + 1` and `0 ≤ a_t`,
    3. Hence whenever `4 * t * (t + 1) * p ≤ 1`, `2 * a_t ≥ 2 t + 1` (linear amplitude slope
       `Ω(2t + 1)`, yielding quadratic probability growth `4 * p * a_t^2 ≥ (2t + 1)^2 * p`). -/
theorem grover_quadratic_slope_lower_bound {p : R} (hp : le 0 p) :
    ∀ t : Nat, le (natCast (2 * t * (t + 1)) * p) 1 →
      le 0 (groverCoeffB p t) ∧
      le (groverCoeffB p t) 1 ∧
      le (1 - natCast (2 * t * (t + 1)) * p) (groverCoeffB p t) ∧
      le 0 (groverCoeffA p t) ∧
      le (groverCoeffA p t) (natCast (2 * t + 1)) ∧
      le (natCast (2 * t + 1) * (1 - natCast (2 * t * (t + 1)) * p)) (groverCoeffA p t)
  | 0, _ => by
      simp only [groverCoeffA_zero, groverCoeffB_zero, Nat.mul_zero, Nat.zero_mul,
        natCast_zero, zero_mul, sub_zero, Nat.zero_add, natCast_one, one_mul]
      exact ⟨Or.inl zero_lt_one, le_refl 1, le_refl 1, Or.inl zero_lt_one, le_refl 1, le_refl 1⟩
  | t + 1, hwin => by
      have hnat_step : 2 * (t + 1) * (t + 2) = 2 * t * (t + 1) + 4 * (t + 1) := by
        have h1 : (t + 1) * (t + 2) = t * (t + 1) + 2 * (t + 1) := by
          rw [Nat.mul_add, Nat.mul_comm t (t + 1)]; omega
        calc 2 * (t + 1) * (t + 2) = 2 * ((t + 1) * (t + 2)) := Nat.mul_assoc 2 (t + 1) (t + 2)
          _ = 2 * (t * (t + 1) + 2 * (t + 1)) := by rw [h1]
          _ = 2 * t * (t + 1) + 4 * (t + 1) := by
              rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc]
      have hmono_nat : 2 * t * (t + 1) ≤ 2 * (t + 1) * (t + 2) := by omega
      have hwin_t : le (natCast (2 * t * (t + 1)) * p) 1 :=
        le_trans (mul_le_mul_of_nonneg_right_ord (natCast_le_natCast hmono_nat) hp) hwin
      obtain ⟨hb0, hb1, hblo, ha0, ha1, halo⟩ := grover_quadratic_slope_lower_bound hp t hwin_t
      have hab_nonneg : le 0 (groverCoeffA p t + groverCoeffB p t) := add_nonneg ha0 hb0
      have hab_le : le (groverCoeffA p t + groverCoeffB p t) (natCast (2 * (t + 1))) := by
        have hsum := add_le_add_ord ha1 hb1
        rwa [show (natCast (2 * t + 1) : R) + 1 = natCast (2 * (t + 1)) by
          rw [show 2 * (t + 1) = (2 * t + 1) + 1 by omega]; rfl] at hsum
      have hb_step_eq : groverCoeffB p (t + 1) =
          groverCoeffB p t - natCast 2 * p * (groverCoeffA p t + groverCoeffB p t) := by
        rw [groverCoeffB_succ]; poly_ring_r
      have hsub_nonneg : le 0 (natCast 2 * p * (groverCoeffA p t + groverCoeffB p t)) :=
        mul_nonneg (mul_nonneg (natCast_nonneg 2) hp) hab_nonneg
      have hb1' : le (groverCoeffB p (t + 1)) 1 := by
        rw [hb_step_eq]
        refine le_trans (le_of_sub_nonneg_gv ?_) hb1
        rw [show groverCoeffB p t - (groverCoeffB p t - natCast 2 * p * (groverCoeffA p t + groverCoeffB p t)) =
            natCast 2 * p * (groverCoeffA p t + groverCoeffB p t) by poly_ring_r]
        exact hsub_nonneg
      have hdrop_le : le (natCast 2 * p * (groverCoeffA p t + groverCoeffB p t))
          (natCast (4 * (t + 1)) * p) := by
        have h1 := mul_le_mul_of_nonneg_left_ord (mul_nonneg (natCast_nonneg 2) hp) hab_le
        have hcast4 : natCast 2 * p * (natCast (2 * (t + 1)) : R) = natCast (4 * (t + 1)) * p := by
          calc natCast 2 * p * (natCast (2 * (t + 1)) : R)
              = (natCast 2 * natCast (2 * (t + 1))) * p := by poly_ring_r
            _ = natCast (2 * (2 * (t + 1))) * p := by rw [← natCast_mul]
            _ = natCast (4 * (t + 1)) * p := by congr 2; omega
        rwa [hcast4] at h1
      have hblo' : le (1 - natCast (2 * (t + 1) * (t + 2)) * p) (groverCoeffB p (t + 1)) := by
        rw [hb_step_eq, le_iff_sub_nonneg]
        rw [hnat_step, natCast_add]
        rw [show (groverCoeffB p t - natCast 2 * p * (groverCoeffA p t + groverCoeffB p t)) -
              (1 - (natCast (2 * t * (t + 1)) + natCast (4 * (t + 1))) * p) =
            (groverCoeffB p t - (1 - natCast (2 * t * (t + 1)) * p)) +
            (natCast (4 * (t + 1)) * p - natCast 2 * p * (groverCoeffA p t + groverCoeffB p t)) by poly_ring_r]
        exact add_nonneg (sub_nonneg_of_le hblo) (sub_nonneg_of_le hdrop_le)
      have hb0' : le 0 (groverCoeffB p (t + 1)) :=
        le_trans (sub_nonneg_of_le hwin) hblo'
      have ha_eq : groverCoeffA p (t + 1) = groverCoeffA p t + groverCoeffB p t + groverCoeffB p (t + 1) :=
        groverCoeffA_eq_add_B p t
      have ha0' : le 0 (groverCoeffA p (t + 1)) := by
        rw [ha_eq]; exact add_nonneg (add_nonneg ha0 hb0) hb0'
      have h2t3 : (natCast (2 * t + 1) : R) + 1 + 1 = natCast (2 * (t + 1) + 1) := by
        rw [show 2 * (t + 1) + 1 = (2 * t + 1) + 1 + 1 by omega]; rfl
      have ha1' : le (groverCoeffA p (t + 1)) (natCast (2 * (t + 1) + 1)) := by
        rw [ha_eq]
        have h1 := add_le_add_ord (add_le_add_ord ha1 hb1) hb1'
        rwa [h2t3] at h1
      have hfactor_le : le (1 - natCast (2 * (t + 1) * (t + 2)) * p)
          (1 - natCast (2 * t * (t + 1)) * p) := by
        rw [le_iff_sub_nonneg, show (1 - natCast (2 * t * (t + 1)) * p) -
            (1 - natCast (2 * (t + 1) * (t + 2)) * p) =
            (natCast (2 * (t + 1) * (t + 2)) - natCast (2 * t * (t + 1))) * p by poly_ring_r]
        exact mul_nonneg (sub_nonneg_of_le (natCast_le_natCast hmono_nat)) hp
      have halo' : le (natCast (2 * (t + 1) + 1) * (1 - natCast (2 * (t + 1) * (t + 2)) * p))
          (groverCoeffA p (t + 1)) := by
        rw [ha_eq]
        have hA_lo : le (natCast (2 * t + 1) * (1 - natCast (2 * (t + 1) * (t + 2)) * p))
            (groverCoeffA p t) :=
          le_trans (mul_le_mul_of_nonneg_left_ord (natCast_nonneg (2 * t + 1)) hfactor_le) halo
        have hB_lo : le (1 - natCast (2 * (t + 1) * (t + 2)) * p) (groverCoeffB p t) :=
          le_trans hfactor_le hblo
        have hsum := add_le_add_ord (add_le_add_ord hA_lo hB_lo) hblo'
        rwa [show natCast (2 * t + 1) * (1 - natCast (2 * (t + 1) * (t + 2)) * p) +
              (1 - natCast (2 * (t + 1) * (t + 2)) * p) +
              (1 - natCast (2 * (t + 1) * (t + 2)) * p) =
            natCast (2 * (t + 1) + 1) * (1 - natCast (2 * (t + 1) * (t + 2)) * p) by
          rw [← h2t3]; poly_ring_r] at hsum
      exact ⟨hb0', hb1', hblo', ha0', ha1', halo'⟩

/-- Half-window corollary: whenever `4 * t * (t + 1) * p ≤ 1`, `2 * a_t ≥ 2 * t + 1` and
    `4 * (p * a_t^2) ≥ (2 * t + 1)^2 * p`. -/
theorem grover_half_window_linear_amplitude {p : R} (hp : le 0 p) (t : Nat)
    (hwin : le (natCast (4 * t * (t + 1)) * p) 1) :
    le (natCast (2 * t + 1)) (natCast 2 * groverCoeffA p t) ∧
    le (natCast ((2 * t + 1) * (2 * t + 1)) * p)
      (natCast 4 * (p * (groverCoeffA p t * groverCoeffA p t))) := by
  have hwin2 : le (natCast (2 * t * (t + 1)) * p) 1 := by
    refine le_trans (mul_le_mul_of_nonneg_right_ord (natCast_le_natCast ?_) hp) hwin
    exact Nat.mul_le_mul_right (t + 1) (by omega)
  have hslope := (grover_quadratic_slope_lower_bound hp t hwin2).2.2.2.2.2
  have h1 : le (1 : R) (natCast 2 * (1 - natCast (2 * t * (t + 1)) * p)) := by
    rw [le_iff_sub_nonneg]
    have h4 : (natCast (4 * t * (t + 1)) : R) = natCast 2 * natCast (2 * t * (t + 1)) := by
      rw [← natCast_mul, ← Nat.mul_assoc]; congr 1; congr 1; omega
    rw [show natCast 2 * (1 - natCast (2 * t * (t + 1)) * p) - 1 =
        1 - natCast (4 * t * (t + 1)) * p by rw [h4]; poly_ring_r]
    exact sub_nonneg_of_le hwin
  have hlin' : le (natCast (2 * t + 1)) (natCast 2 * groverCoeffA p t) := by
    have hmul1 := mul_le_mul_of_nonneg_left_ord (natCast_nonneg (2 * t + 1)) h1
    rw [mul_one, show natCast (2 * t + 1) * (natCast 2 * (1 - natCast (2 * t * (t + 1)) * p)) =
        natCast 2 * (natCast (2 * t + 1) * (1 - natCast (2 * t * (t + 1)) * p)) by poly_ring_r] at hmul1
    exact le_trans hmul1 (mul_le_mul_of_nonneg_left_ord (natCast_nonneg 2) hslope)
  have hsq : le (natCast ((2 * t + 1) * (2 * t + 1)))
      ((natCast 2 * groverCoeffA p t) * (natCast 2 * groverCoeffA p t)) := by
    rw [natCast_mul]
    have hposA : le 0 (natCast 2 * groverCoeffA p t) :=
      le_trans (natCast_nonneg (2 * t + 1)) hlin'
    exact le_trans (mul_le_mul_of_nonneg_left_ord (natCast_nonneg (2 * t + 1)) hlin')
      (mul_le_mul_of_nonneg_right_ord hlin' hposA)
  refine ⟨hlin', ?_⟩
  have hmul := mul_le_mul_of_nonneg_right_ord hsq hp
  rwa [show (natCast 2 * groverCoeffA p t) * (natCast 2 * groverCoeffA p t) * p =
      natCast 4 * (p * (groverCoeffA p t * groverCoeffA p t)) by poly_ring_r] at hmul

/-- Helper: as long as `2 * b_k ≥ 1` for all `k ≤ m`, `a_k ≥ k + 1` and
    `b_m ≤ 1 - m * (m + 1) * p`. -/
private theorem grover_stays_above_half_drop {p : R} (hp : le 0 p) :
    ∀ m : Nat, (∀ k : Nat, k ≤ m → le (1 : R) (natCast 2 * groverCoeffB p k)) →
      le (natCast (m + 1)) (groverCoeffA p m) ∧
      le (groverCoeffB p m) (1 - natCast (m * (m + 1)) * p)
  | 0, _ => by
      simp only [groverCoeffA_zero, groverCoeffB_zero, Nat.zero_add, natCast_one, Nat.zero_mul,
        natCast_zero, zero_mul, sub_zero]
      exact ⟨le_refl 1, le_refl 1⟩
  | m + 1, hge => by
      have ih := grover_stays_above_half_drop hp m (fun k hk => hge k (Nat.le_succ_of_le hk))
      have hb_m : le 1 (natCast 2 * groverCoeffB p m) := hge m (Nat.le_succ m)
      have hb_m1 : le 1 (natCast 2 * groverCoeffB p (m + 1)) := hge (m + 1) (Nat.le_refl _)
      have hA_step : le (natCast (m + 2)) (groverCoeffA p (m + 1)) := by
        apply le_of_mul_le_mul_left_pos (natCast_pos (n := 2) (by decide))
        rw [groverCoeffA_eq_add_B]
        have hsum := add_le_add_ord (add_le_add_ord
          (mul_le_mul_of_nonneg_left_ord (natCast_nonneg 2) ih.1) hb_m) hb_m1
        rwa [show natCast 2 * (natCast (m + 1) : R) + 1 + 1 = natCast 2 * natCast (m + 2) by
            rw [show (natCast (m + 2) : R) = natCast (m + 1) + 1 from rfl]; poly_ring_r,
          show natCast 2 * groverCoeffA p m + natCast 2 * groverCoeffB p m +
              natCast 2 * groverCoeffB p (m + 1) =
            natCast 2 * (groverCoeffA p m + groverCoeffB p m + groverCoeffB p (m + 1)) by poly_ring_r] at hsum
      have hb_nonneg : le 0 (groverCoeffB p m) := by
        apply le_of_mul_le_mul_left_pos (natCast_pos (n := 2) (by decide))
        rw [mul_zero]
        exact le_trans (Or.inl zero_lt_one) hb_m
      have hab_ge : le (natCast (m + 1)) (groverCoeffA p m + groverCoeffB p m) := by
        have h := add_le_add_ord ih.1 hb_nonneg
        rwa [add_zero] at h
      have hB_step : le (groverCoeffB p (m + 1)) (1 - natCast ((m + 1) * (m + 2)) * p) := by
        rw [groverCoeffB_succ]
        have hdrop : le (natCast (2 * (m + 1)) * p)
            (natCast 2 * p * (groverCoeffA p m + groverCoeffB p m)) := by
          have h := mul_le_mul_of_nonneg_left_ord (mul_nonneg (natCast_nonneg 2) hp) hab_ge
          rwa [show natCast 2 * p * (natCast (m + 1) : R) = natCast (2 * (m + 1)) * p by
            rw [natCast_mul]; poly_ring_r] at h
        have hnat : (m + 1) * (m + 2) = m * (m + 1) + 2 * (m + 1) := by
          rw [Nat.mul_add, Nat.mul_comm m (m + 1)]; omega
        rw [hnat, natCast_add, le_iff_sub_nonneg]
        rw [show (1 - (natCast (m * (m + 1)) + natCast (2 * (m + 1))) * p) -
              (-(natCast 2 * p) * groverCoeffA p m + (1 - natCast 2 * p) * groverCoeffB p m) =
            ((1 - natCast (m * (m + 1)) * p) - groverCoeffB p m) +
            (natCast 2 * p * (groverCoeffA p m + groverCoeffB p m) - natCast (2 * (m + 1)) * p) by poly_ring_r]
        exact add_nonneg (sub_nonneg_of_le ih.2) (sub_nonneg_of_le hdrop)
      exact ⟨hA_step, hB_step⟩

/-- Constructive first-crossing finder (zero `Classical.choice`, using only `lt_trichotomy`):
    if `∃ k ≤ T` with `2 * b_k < 1`, returns the FIRST index `t ≤ T` with `2 * b_t < 1`. -/
private theorem grover_first_crossing_below_half (p : R) :
    ∀ T : Nat, (∃ k : Nat, k ≤ T ∧ natCast 2 * groverCoeffB p k < 1) →
      ∃ t : Nat, t ≤ T ∧
        natCast 2 * groverCoeffB p t < 1 ∧
        (∀ j : Nat, j < t → le (1 : R) (natCast 2 * groverCoeffB p j))
  | 0, ⟨k, hk, hlt⟩ => by
      have hk0 : k = 0 := Nat.le_zero.mp hk
      subst hk0
      exact ⟨0, Nat.le_refl 0, hlt, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | T + 1, hex => by
      -- Check by induction if a crossing already occurred at `≤ T`
      -- Use trichotomy on `2 * b_k` for each `k ≤ T` constructively:
      have hdec : ∀ m : Nat,
          (∃ k : Nat, k ≤ m ∧ natCast 2 * groverCoeffB p k < 1) ∨
          (∀ k : Nat, k ≤ m → le (1 : R) (natCast 2 * groverCoeffB p k)) := by
        intro m
        induction m with
        | zero =>
            rcases lt_trichotomy (natCast 2 * groverCoeffB p 0) 1 with hlt | heq | hgt
            · exact Or.inl ⟨0, Nat.le_refl 0, hlt⟩
            · exact Or.inr (fun k hk => by rw [Nat.le_zero.mp hk]; exact Or.inr heq.symm)
            · exact Or.inr (fun k hk => by rw [Nat.le_zero.mp hk]; exact Or.inl hgt)
        | succ m ihm =>
            rcases ihm with hpre | hall
            · obtain ⟨k, hk, hlt⟩ := hpre
              exact Or.inl ⟨k, Nat.le_succ_of_le hk, hlt⟩
            · rcases lt_trichotomy (natCast 2 * groverCoeffB p (m + 1)) 1 with hlt | heq | hgt
              · exact Or.inl ⟨m + 1, Nat.le_refl _, hlt⟩
              · refine Or.inr (fun k hk => ?_)
                rcases Nat.lt_or_eq_of_le hk with hlt' | rfl
                · exact hall k (Nat.lt_succ_iff.mp hlt')
                · exact Or.inr heq.symm
              · refine Or.inr (fun k hk => ?_)
                rcases Nat.lt_or_eq_of_le hk with hlt' | rfl
                · exact hall k (Nat.lt_succ_iff.mp hlt')
                · exact Or.inl hgt
      rcases hdec T with hpre | hall
      · obtain ⟨t, ht, hlt, hmin⟩ := grover_first_crossing_below_half p T hpre
        exact ⟨t, Nat.le_succ_of_le ht, hlt, hmin⟩
      · obtain ⟨k, hk, hlt⟩ := hex
        rcases Nat.lt_or_eq_of_le hk with hklt | rfl
        · exact absurd hlt (not_lt_of_le_ord (hall k (Nat.lt_succ_iff.mp hklt)))
        · exact ⟨T + 1, Nat.le_refl _, hlt, fun j hj => hall j (Nat.lt_succ_iff.mp hj)⟩

/-- **`grover_quadratic_amplification_exists`**:
    Over any `[LinearOrderedCommRing R]` and any `0 < p ≤ 1` with step horizon `T` satisfying
    `1 < 2 * T * (T + 1) * p`, there constructively exists (zero `Classical.choice`) an iteration
    count `t ≤ T` such that:
    1. **`2 * (t - 1) * t * p ≤ 1`** (so `t = O(1 / √p)` — exact quadratic speedup), and
    2. **`1 ≤ 2 * (p * a_t^2)`** (acceptance probability reaches `≥ 1/2`, and in fact `> 3/4`
       whenever `12 * p ≤ 1`). -/
theorem grover_quadratic_amplification_exists {p : R} (hp_pos : 0 < p) (hp_le : le p 1)
    (T : Nat) (hT : 1 < natCast (2 * T * (T + 1)) * p) :
    ∃ t : Nat, t ≤ T ∧
      le (natCast (2 * (t - 1) * t) * p) 1 ∧
      le (1 : R) (natCast 2 * (p * (groverCoeffA p t * groverCoeffA p t))) := by
  -- Case 1: `p ≥ 1/2` (`1 ≤ 2 * p`) -> `t = 0` suffices.
  rcases lt_trichotomy (natCast 2 * p) 1 with hp_lt_half | hp_eq_half | hp_gt_half
  · -- Now `2 * p < 1`. Subcase 1b: `12 * p ≥ 1` (`1/12 ≤ p < 1/2`) -> `t = 1` suffices.
    rcases lt_trichotomy (natCast 12 * p) 1 with hp_small | hp_eq_12 | hp_gt_12
    · -- Main small-`p` regime: `12 * p < 1`.
      -- Step 1: `2 * b_k < 1` must hold for some `k ≤ T`, otherwise `b_T ≤ 1 - T(T+1)p < 1/2`.
      have hex : ∃ k : Nat, k ≤ T ∧ natCast 2 * groverCoeffB p k < 1 := by
        have hdec : (∃ k : Nat, k ≤ T ∧ natCast 2 * groverCoeffB p k < 1) ∨
            (∀ k : Nat, k ≤ T → le (1 : R) (natCast 2 * groverCoeffB p k)) := by
          clear hT
          induction T with
          | zero =>
              rcases lt_trichotomy (natCast 2 * groverCoeffB p 0) 1 with hlt | heq | hgt
              · exact Or.inl ⟨0, Nat.le_refl 0, hlt⟩
              · exact Or.inr (fun k hk => by rw [Nat.le_zero.mp hk]; exact Or.inr heq.symm)
              · exact Or.inr (fun k hk => by rw [Nat.le_zero.mp hk]; exact Or.inl hgt)
          | succ m ihm =>
              rcases ihm with ⟨k, hk, hlt⟩ | hall
              · exact Or.inl ⟨k, Nat.le_succ_of_le hk, hlt⟩
              · rcases lt_trichotomy (natCast 2 * groverCoeffB p (m + 1)) 1 with hlt | heq | hgt
                · exact Or.inl ⟨m + 1, Nat.le_refl _, hlt⟩
                · exact Or.inr (fun k hk => (Nat.lt_or_eq_of_le hk).elim
                    (fun h => hall k (Nat.lt_succ_iff.mp h)) (fun h => h ▸ Or.inr heq.symm))
                · exact Or.inr (fun k hk => (Nat.lt_or_eq_of_le hk).elim
                    (fun h => hall k (Nat.lt_succ_iff.mp h)) (fun h => h ▸ Or.inl hgt))
        rcases hdec with h | hall
        · exact h
        · exfalso
          have hdrop := (grover_stays_above_half_drop (Or.inl hp_pos) T hall).2
          have hbT := hall T (Nat.le_refl T)
          have hmul := mul_le_mul_of_nonneg_left_ord (natCast_nonneg 2) hdrop
          have hle1 : le (1 : R) (natCast 2 * (1 - natCast (T * (T + 1)) * p)) :=
            le_trans hbT hmul
          have h2T : (natCast (2 * T * (T + 1)) : R) = natCast 2 * natCast (T * (T + 1)) := by
            rw [← natCast_mul, Nat.mul_assoc]
          have hlt1 : natCast 2 * (1 - natCast (T * (T + 1)) * p) < 1 := by
            rw [← sub_pos_iff, show (1 : R) - natCast 2 * (1 - natCast (T * (T + 1)) * p) =
                natCast (2 * T * (T + 1)) * p - 1 by rw [h2T]; poly_ring_r]
            exact (sub_pos_iff _ _).mpr hT
          exact not_lt_of_le_ord hle1 hlt1
      obtain ⟨t, htT, hbt_lt, hmin⟩ := grover_first_crossing_below_half p T hex
      -- `t` must be `≥ 1` because `2 * b_0 = 2 > 1`
      cases t with
      | zero =>
          exfalso
          simp only [groverCoeffB_zero, mul_one] at hbt_lt
          have h12 : (1 : R) < natCast 2 := by
            rw [← sub_pos_iff, show (natCast 2 : R) - 1 = 1 by poly_ring_r]; exact zero_lt_one
          exact lt_asymm h12 hbt_lt
      | succ m =>
          have hall_m : ∀ k : Nat, k ≤ m → le (1 : R) (natCast 2 * groverCoeffB p k) :=
            fun k hk => hmin k (Nat.lt_succ_of_le hk)
          have hprev := grover_stays_above_half_drop (Or.inl hp_pos) m hall_m
          have hbm_ge : le (1 : R) (natCast 2 * groverCoeffB p m) := hall_m m (Nat.le_refl m)
          -- Query bound: `2 * m * (m + 1) * p ≤ 1`
          have hqbound : le (natCast (2 * m * (m + 1)) * p) 1 := by
            have hmul := mul_le_mul_of_nonneg_left_ord (natCast_nonneg 2) hprev.2
            have hle1 := le_trans hbm_ge hmul
            have h2m : (natCast (2 * m * (m + 1)) : R) = natCast 2 * natCast (m * (m + 1)) := by
              rw [← natCast_mul, Nat.mul_assoc]
            rw [le_iff_sub_nonneg] at hle1 ⊢
            rwa [show natCast 2 * (1 - natCast (m * (m + 1)) * p) - 1 =
                1 - natCast (2 * m * (m + 1)) * p by rw [h2m]; poly_ring_r] at hle1
          -- Lower bound on `b_{m+1}`: prove `-1 < 2 * b_{m+1}` (in fact `-1/6 < b_{m+1}`).
          -- First: `(2 * p * a_m)^2 = 4 * p * (p * a_m^2) ≤ 4 * p < 1/3 < (7/12)^2`, so `12 * (2 * p * a_m) < 7`.
          have hinv_m := grover_norm_invariant p m
          have hpa2_le1 : le (p * (groverCoeffA p m * groverCoeffA p m)) 1 := by
            rw [le_iff_sub_nonneg, ← hinv_m,
              show p * (groverCoeffA p m * groverCoeffA p m) +
                  (1 - p) * (groverCoeffB p m * groverCoeffB p m) -
                  p * (groverCoeffA p m * groverCoeffA p m) =
                (1 - p) * (groverCoeffB p m * groverCoeffB p m) by poly_ring_r]
            exact mul_nonneg (sub_nonneg_of_le hp_le) (mul_self_nonneg _)
          have h2pa_sq_lt : (natCast 12 * (natCast 2 * p * groverCoeffA p m)) *
              (natCast 12 * (natCast 2 * p * groverCoeffA p m)) < natCast 7 * natCast 7 := by
            have hstep1 : le ((natCast 12 * (natCast 2 * p * groverCoeffA p m)) *
                (natCast 12 * (natCast 2 * p * groverCoeffA p m))) (natCast 48 * (natCast 12 * p)) := by
              rw [show (natCast 12 * (natCast 2 * p * groverCoeffA p m)) *
                    (natCast 12 * (natCast 2 * p * groverCoeffA p m)) =
                  natCast 48 * (natCast 12 * p) * (p * (groverCoeffA p m * groverCoeffA p m)) by poly_ring_r]
              have h := mul_le_mul_of_nonneg_left_ord
                (mul_nonneg (natCast_nonneg 48) (mul_nonneg (natCast_nonneg 12) (Or.inl hp_pos))) hpa2_le1
              rwa [mul_one] at h
            have hstep2 : natCast 48 * (natCast 12 * p) < natCast 48 := by
              have h := mul_lt_mul_of_pos_left_ord (natCast_pos (n := 48) (by decide)) hp_small
              rwa [mul_one] at h
            have hstep3 : (natCast 48 : R) < natCast 7 * natCast 7 := by
              rw [← sub_pos_iff, show (natCast 7 * natCast 7 : R) - natCast 48 = 1 by poly_ring_r]
              exact zero_lt_one
            exact lt_of_le_of_lt hstep1 (lt_trans hstep2 hstep3)
          have h2pa_lt : natCast 12 * (natCast 2 * p * groverCoeffA p m) < natCast 7 :=
            lt_of_sq_lt_sq_nonneg (natCast_nonneg 7) h2pa_sq_lt
          -- Also `12 * (1 - 2p) * b_m ≥ 5`: since `12 * p < 1`, `5 ≤ 6 * (1 - 2p)` and `1 ≤ 2 * b_m`.
          have h12_1m2p : le (natCast 5) (natCast 6 * (1 - natCast 2 * p)) := by
            rw [le_iff_sub_nonneg, show natCast 6 * (1 - natCast 2 * p) - natCast 5 =
                1 - natCast 12 * p by poly_ring_r]
            exact Or.inl ((sub_pos_iff _ _).mpr hp_small)
          have hbm_pos : le 0 (groverCoeffB p m) := by
            apply le_of_mul_le_mul_left_pos (natCast_pos (n := 2) (by decide))
            rw [mul_zero]; exact le_trans (Or.inl zero_lt_one) hbm_ge
          have hterm1 : le (natCast 5) (natCast 12 * ((1 - natCast 2 * p) * groverCoeffB p m)) := by
            have h1 := mul_le_mul_of_nonneg_left_ord (natCast_nonneg 5) hbm_ge
            have h2 := mul_le_mul_of_nonneg_right_ord h12_1m2p (mul_nonneg (natCast_nonneg 2) hbm_pos)
            rw [mul_one] at h1
            have h3 := le_trans h1 h2
            rwa [show natCast 6 * (1 - natCast 2 * p) * (natCast 2 * groverCoeffB p m) =
                natCast 12 * ((1 - natCast 2 * p) * groverCoeffB p m) by poly_ring_r] at h3
          -- Therefore `12 * b_{m+1} > 5 - 7 = -2 > -6`, so `-1 < 2 * b_{m+1}`.
          have hb_lower : (-1 : R) < natCast 2 * groverCoeffB p (m + 1) := by
            apply lt_of_mul_lt_mul_left_pos (natCast_pos (n := 6) (by decide))
            rw [groverCoeffB_succ, ← sub_pos_iff]
            rw [show natCast 6 * (natCast 2 * (-(natCast 2 * p) * groverCoeffA p m +
                  (1 - natCast 2 * p) * groverCoeffB p m)) - natCast 6 * (-1 : R) =
                (natCast 12 * ((1 - natCast 2 * p) * groverCoeffB p m) - natCast 5) +
                (natCast 7 - natCast 12 * (natCast 2 * p * groverCoeffA p m)) + natCast 4 by poly_ring_r]
            exact add_pos (add_pos_of_nonneg_of_pos (sub_nonneg_of_le hterm1)
              ((sub_pos_iff _ _).mpr h2pa_lt)) (natCast_pos (by decide))
          -- Combine `-1 < 2 * b_{m+1} < 1` -> `4 * b_{m+1}^2 < 1` -> `2 * p * a_{m+1}^2 > 1`.
          have h4b2_lt1 : natCast 4 * (groverCoeffB p (m + 1) * groverCoeffB p (m + 1)) < 1 := by
            have hsq := sq_le_sq_of_absLe (x := natCast 2 * groverCoeffB p (m + 1)) (b := (1 : R))
              ⟨Or.inl hb_lower, Or.inl hbt_lt⟩
            -- In fact strictly `< 1` since `1 - (2b)^2 = (1 - 2b)(2b - (-1)) > 0`
            rw [← sub_pos_iff, show (1 : R) - natCast 4 * (groverCoeffB p (m + 1) * groverCoeffB p (m + 1)) =
                (1 - natCast 2 * groverCoeffB p (m + 1)) * (natCast 2 * groverCoeffB p (m + 1) - (-1)) by poly_ring_r]
            exact mul_pos ((sub_pos_iff _ _).mpr hbt_lt) ((sub_pos_iff _ _).mpr hb_lower)
          have hprob_ge : le (1 : R) (natCast 2 * (p * (groverCoeffA p (m + 1) * groverCoeffA p (m + 1)))) := by
            have hinv := grover_norm_invariant p (m + 1)
            have h1mp_le1 : le (1 - p) 1 := by
              rw [le_iff_sub_nonneg, show (1 : R) - (1 - p) = p by poly_ring_r]; exact Or.inl hp_pos
            have hprod_le : le (natCast 2 * ((1 - p) * (groverCoeffB p (m + 1) * groverCoeffB p (m + 1)))) 1 := by
              have h1 := mul_le_mul_of_nonneg_right_ord h1mp_le1 (mul_self_nonneg (groverCoeffB p (m + 1)))
              rw [one_mul] at h1
              have h2 := mul_le_mul_of_nonneg_left_ord (natCast_nonneg 2) h1
              have h3 : le (natCast 2 * (groverCoeffB p (m + 1) * groverCoeffB p (m + 1))) 1 := by
                apply le_of_mul_le_mul_left_pos (natCast_pos (n := 2) (by decide))
                rw [show natCast 2 * (natCast 2 * (groverCoeffB p (m + 1) * groverCoeffB p (m + 1))) =
                    natCast 4 * (groverCoeffB p (m + 1) * groverCoeffB p (m + 1)) by poly_ring_r, mul_one]
                exact le_trans (Or.inl h4b2_lt1) (by
                  rw [le_iff_sub_nonneg, show (natCast 2 : R) - 1 = 1 by poly_ring_r]; exact Or.inl zero_lt_one)
              exact le_trans h2 h3
            rw [le_iff_sub_nonneg]
            rw [show natCast 2 * (p * (groverCoeffA p (m + 1) * groverCoeffA p (m + 1))) - 1 =
                natCast 2 * (p * (groverCoeffA p (m + 1) * groverCoeffA p (m + 1)) +
                  (1 - p) * (groverCoeffB p (m + 1) * groverCoeffB p (m + 1))) - 1 -
                natCast 2 * ((1 - p) * (groverCoeffB p (m + 1) * groverCoeffB p (m + 1))) by poly_ring_r,
              hinv, show natCast 2 * (1 : R) - 1 = 1 by poly_ring_r]
            exact sub_nonneg_of_le hprod_le
          refine ⟨m + 1, htT, ?_, hprob_ge⟩
          simpa only [Nat.add_sub_cancel] using hqbound
    · -- `12 * p = 1` -> `t = 1` works (`1 ≤ T` since `2 * 0 * 1 * p = 0 < 1`)
      have hT1 : 1 ≤ T := by
        cases T with
        | zero => simp only [Nat.mul_zero, Nat.zero_mul, natCast_zero, zero_mul] at hT
                  exact absurd hT (lt_asymm zero_lt_one)
        | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
      refine ⟨1, hT1, (by simp only [Nat.sub_self, Nat.mul_zero, Nat.zero_mul, natCast_zero, zero_mul]; exact Or.inl zero_lt_one), ?_⟩
      rw [groverCoeffA_one, le_iff_sub_nonneg]
      apply le_of_mul_le_mul_left_pos (natCast_pos (n := 1728) (by decide))
      rw [mul_zero]
      rw [show natCast 1728 * (natCast 2 * (p * ((natCast 3 - natCast 4 * p) * (natCast 3 - natCast 4 * p))) - 1) =
          natCast 2 * (natCast 12 * p) * (natCast 36 - natCast 4 * (natCast 12 * p)) *
            (natCast 36 - natCast 4 * (natCast 12 * p)) - natCast 1728 by poly_ring_r, hp_eq_12]
      rw [show natCast 2 * (1 : R) * (natCast 36 - natCast 4 * 1) * (natCast 36 - natCast 4 * 1) - natCast 1728 =
          natCast 320 by poly_ring_r]
      exact natCast_nonneg 320
    · -- `1/12 < p < 1/2` -> `t = 1` works since `2p(3 - 4p)^2 - 1 = (1 - 2p)(16p(1 - p) - 1) > 0`.
      have hT1 : 1 ≤ T := by
        cases T with
        | zero => simp only [Nat.mul_zero, Nat.zero_mul, natCast_zero, zero_mul] at hT
                  exact absurd hT (lt_asymm zero_lt_one)
        | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
      refine ⟨1, hT1, (by simp only [Nat.sub_self, Nat.mul_zero, Nat.zero_mul, natCast_zero, zero_mul]; exact Or.inl zero_lt_one), ?_⟩
      rw [groverCoeffA_one, le_iff_sub_nonneg]
      rw [show natCast 2 * (p * ((natCast 3 - natCast 4 * p) * (natCast 3 - natCast 4 * p))) - 1 =
          (1 - natCast 2 * p) * (natCast 16 * p * (1 - p) - 1) by poly_ring_r]
      have hf1 : le 0 (1 - natCast 2 * p) := Or.inl ((sub_pos_iff _ _).mpr hp_lt_half)
      -- Since `(12p - 1)(11 - 12p) = 9 * (16p(1 - p)) - 11`, we have
      -- `9 * (16p(1 - p) - 1) = (12p - 1)(11 - 12p) + 2 > 0` for `1/12 < p < 1/2`.
      have hf2 : le 0 (natCast 16 * p * (1 - p) - 1) := by
        apply le_of_mul_le_mul_left_pos (natCast_pos (n := 9) (by decide))
        rw [mul_zero, show natCast 9 * (natCast 16 * p * (1 - p) - 1) =
            (natCast 12 * p - 1) * (natCast 11 - natCast 12 * p) + natCast 2 by poly_ring_r]
        have h12lt11 : natCast 12 * p < natCast 11 := by
          have h6 := mul_lt_mul_of_pos_left_ord (natCast_pos (n := 6) (by decide)) hp_lt_half
          rw [mul_one, show natCast 6 * (natCast 2 * p) = natCast 12 * p by poly_ring_r] at h6
          exact lt_trans h6 (by
            rw [← sub_pos_iff, show (natCast 11 : R) - natCast 6 = natCast 5 by poly_ring_r]
            exact natCast_pos (by decide))
        exact Or.inl (add_pos (mul_pos ((sub_pos_iff _ _).mpr hp_gt_12)
          ((sub_pos_iff _ _).mpr h12lt11)) (natCast_pos (by decide)))
      exact mul_nonneg hf1 hf2
  · -- `2 * p = 1` -> `t = 0` suffices.
    refine ⟨0, Nat.zero_le T, (by simp only [Nat.zero_sub, Nat.mul_zero, natCast_zero, zero_mul]; exact Or.inl zero_lt_one), ?_⟩
    simp only [groverCoeffA_zero, mul_one, hp_eq_half]; exact le_refl 1
  · -- `1 < 2 * p` -> `t = 0` suffices.
    refine ⟨0, Nat.zero_le T, (by simp only [Nat.zero_sub, Nat.mul_zero, natCast_zero, zero_mul]; exact Or.inl zero_lt_one), ?_⟩
    simp only [groverCoeffA_zero, mul_one]; exact Or.inl hp_gt_half

/-- **`grover_quadratic_amplification_pos_steps`** (Non-Truncated `1 ≤ t` Companion):
    Whenever `0 < p` and `2 * p < 1` (`p < 1/2`, the nontrivial amplification regime where `t = 0`
    cannot already reach acceptance weight `≥ 1/2`), the constructively witnessed Grover step count
    `t` from `grover_quadratic_amplification_exists` satisfies `1 ≤ t` alongside
    `2 * (t - 1) * t * p ≤ 1`, ensuring `t - 1` is non-truncated in `Nat`. -/
theorem grover_quadratic_amplification_pos_steps {p : R}
    (hp_pos : 0 < p) (hp_lt_half : natCast 2 * p < 1) (hp_le : le p 1)
    (T : Nat) (hT : 1 < natCast (2 * T * (T + 1)) * p) :
    ∃ t : Nat, 1 ≤ t ∧ t ≤ T ∧
      le (natCast (2 * (t - 1) * t) * p) 1 ∧
      le (1 : R) (natCast 2 * (p * (groverCoeffA p t * groverCoeffA p t))) := by
  obtain ⟨t, htT, hq, hprob⟩ := grover_quadratic_amplification_exists hp_pos hp_le T hT
  have ht_pos : 1 ≤ t := by
    cases t with
    | zero =>
        simp only [groverCoeffA_zero, mul_one] at hprob
        exact False.elim (not_lt_of_le_ord hprob hp_lt_half)
    | succ m => exact Nat.succ_pos m
  exact ⟨t, ht_pos, htT, hq, hprob⟩

end GroverOrderedBounds

/-! ### Part 1D: Grover `O(√N)` vs. Classical Linear Sensitivity `Ω(N)` at `N = 4^m` -/

section GroverVsSensitivity

/-- Exact dyadic inverse power of 4: `invPow4 m = (1/√2)^(4m) = 1 / 4^m` in `DyadicQ`. -/
def dyadicInvPow4 (m : Nat) : DyadicQ := DyadicQ.invSqrt2 ^ (4 * m)

theorem dyadicInvPow4_mul_pow4 (m : Nat) :
    (natCast (4 ^ m) : DyadicQ) * dyadicInvPow4 m = 1 := by
  unfold dyadicInvPow4
  have h1 : (natCast (4 ^ m) : DyadicQ) = DyadicQ.sqrt2 ^ (4 * m) := by
    induction m with
    | zero => rfl
    | succ m ih =>
        rw [Nat.pow_succ, natCast_mul, ih, show 4 * (m + 1) = 4 * m + 4 by omega]
        change (DyadicQ.sqrt2 ^ (4 * m)) * natCast 4 = npow DyadicQ.sqrt2 (4 * m + 4)
        rw [npow_add]
        have h4 : (natCast 4 : DyadicQ) = npow DyadicQ.sqrt2 4 := by decide
        rw [← h4]; rfl
  rw [h1]
  exact DyadicQ.sqrt2_pow_mul_invSqrt2_pow (4 * m)

theorem dyadicInvPow4_pos (m : Nat) : (0 : DyadicQ) < dyadicInvPow4 m := by
  have h4pos : (0 : DyadicQ) < natCast (4 ^ m) := natCast_pos (Nat.pow_pos (by decide))
  apply lt_of_mul_lt_mul_left_pos h4pos
  rw [mul_zero, dyadicInvPow4_mul_pow4]
  exact zero_lt_one

theorem dyadicInvPow4_le_one (m : Nat) : le (dyadicInvPow4 m) 1 := by
  have h4pos : (0 : DyadicQ) < natCast (4 ^ m) := natCast_pos (Nat.pow_pos (by decide))
  apply le_of_mul_le_mul_left_pos h4pos
  rw [dyadicInvPow4_mul_pow4, mul_one]
  have hge1 : 1 ≤ 4 ^ m := Nat.pow_pos (by decide)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hge1
  rw [hd, natCast_add, natCast_one, le_iff_sub_nonneg,
      show (1 + natCast d : DyadicQ) - 1 = natCast d by poly_ring_r]
  exact natCast_nonneg d

/-- **`grover_vs_classical_or_quadratic_gap`**:
    At search space size `N = 4^m = 2^{2m}` (`p = 1 / 4^m` in `DyadicQ`):
    1. **Quantum Grover upper bound**: there constructively exists `t ≤ 2^m` with `2 * (t - 1) * t ≤ 4^m`
       such that `t` Grover iterates boost acceptance probability from `1 / 4^m` to **`≥ 1/2`**.
    2. **Classical / 0-clean-qubit sensitivity lower bound** (via `SensitivityBounds.boolean_or_sensitivity_tradeoff`):
       any query algorithm on `OR_{4^m}` with edge sensitivity `≤ 4 T / N` requires **`4^m ≤ 12 * T`**
       (`Ω(2^{2m})` queries vs. Grover's `O(2^m)`). -/
theorem grover_vs_classical_or_quadratic_gap (m : Nat) :
    (∃ t : Nat, t ≤ 2 ^ m ∧ 2 * (t - 1) * t ≤ 4 ^ m ∧
      le (1 : DyadicQ) (natCast 2 * (dyadicInvPow4 m *
        (groverCoeffA (dyadicInvPow4 m) t * groverCoeffA (dyadicInvPow4 m) t)))) ∧
    (∀ (T : Nat) (D : Int) (f : BoolCubeFn (4 ^ m)),
      0 < D →
      3 * f (fun _ => false) ≤ D →
      (∀ i : Fin (4 ^ m), 2 * D ≤ 3 * f (singleMask i)) →
      (∀ (x : Fin (4 ^ m) → Bool) (i : Fin (4 ^ m)),
        ((4 ^ m : Nat) : Int) * ((f (flipBit x i) - f x).natAbs : Int) ≤ 4 * T * 2 ^ 0 * D) →
      4 ^ m ≤ 12 * T) := by
  refine ⟨?_, ?_⟩
  · have h4pos : (0 : DyadicQ) < natCast (4 ^ m) := natCast_pos (Nat.pow_pos (by decide))
    have hT : (1 : DyadicQ) < natCast (2 * 2 ^ m * (2 ^ m + 1)) * dyadicInvPow4 m := by
      apply lt_of_mul_lt_mul_left_pos h4pos
      rw [mul_one, show natCast (4 ^ m) * (natCast (2 * 2 ^ m * (2 ^ m + 1)) * dyadicInvPow4 m) =
          natCast (2 * 2 ^ m * (2 ^ m + 1)) * (natCast (4 ^ m) * dyadicInvPow4 m) by poly_ring_r,
        dyadicInvPow4_mul_pow4, mul_one]
      have hlt_nat : 4 ^ m < 2 * 2 ^ m * (2 ^ m + 1) := by
        have h4 : 4 ^ m = 2 ^ m * 2 ^ m := by
          rw [show (4 : Nat) = 2 * 2 by rfl, Nat.mul_pow]
        have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
        have hle1 : 2 ^ m * 2 ^ m ≤ 2 * 2 ^ m * 2 ^ m := Nat.mul_le_mul_right _ (by omega)
        have hlt2 : 2 * 2 ^ m * 2 ^ m < 2 * 2 ^ m * (2 ^ m + 1) :=
          Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (by omega)
        rw [h4]; exact Nat.lt_of_le_of_lt hle1 hlt2
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt_nat)
      rw [hd, natCast_add, natCast_succ, ← sub_pos_iff,
          show (natCast (4 ^ m) + 1 + natCast d : DyadicQ) - natCast (4 ^ m) = 1 + natCast d by poly_ring_r]
      rw [add_comm]; exact add_pos_of_nonneg_of_pos (natCast_nonneg d) zero_lt_one
    obtain ⟨t, ht_le, hq_dyad, hprob⟩ :=
      grover_quadratic_amplification_exists (dyadicInvPow4_pos m) (dyadicInvPow4_le_one m) (2 ^ m) hT
    have hq_nat : 2 * (t - 1) * t ≤ 4 ^ m := by
      have hmul := mul_le_mul_of_nonneg_left_ord (Or.inl h4pos) hq_dyad
      rw [mul_one, show natCast (4 ^ m) * (natCast (2 * (t - 1) * t) * dyadicInvPow4 m) =
          natCast (2 * (t - 1) * t) * (natCast (4 ^ m) * dyadicInvPow4 m) by poly_ring_r,
        dyadicInvPow4_mul_pow4, mul_one] at hmul
      rcases Nat.lt_or_ge (4 ^ m) (2 * (t - 1) * t) with hgt | hle
      · exfalso
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hgt)
        have hlt : (natCast (4 ^ m) : DyadicQ) < natCast (2 * (t - 1) * t) := by
          rw [hd, natCast_add, natCast_succ, ← sub_pos_iff,
              show (natCast (4 ^ m) + 1 + natCast d : DyadicQ) - natCast (4 ^ m) = 1 + natCast d by poly_ring_r]
          rw [add_comm]; exact add_pos_of_nonneg_of_pos (natCast_nonneg d) zero_lt_one
        exact not_lt_of_le_ord hmul hlt
      · exact hle
    exact ⟨t, ht_le, hq_nat, hprob⟩
  · intro T D f hD h0 h1 hedge
    have h := boolean_or_sensitivity_tradeoff (N := 4 ^ m) (T := T) (s := 0) f
      (Nat.pow_pos (by decide)) hD h0 h1 hedge
    simpa only [Nat.pow_zero, Nat.mul_one] using h

/-- **`grover_vs_classical_or_quadratic_gap_pos_steps`**:
    Non-truncated `1 ≤ t` companion to `grover_vs_classical_or_quadratic_gap`: for every `1 ≤ m`
    (`N = 4^m ≥ 4`, `p = 1 / 4^m ≤ 1/4 < 1/2`), the constructively witnessed Grover step count `t`
    satisfies `1 ≤ t` alongside `t ≤ 2^m` and `2 * (t - 1) * t ≤ 4^m`, ensuring `t - 1` is never
    truncated at `0` in `Nat`. -/
theorem grover_vs_classical_or_quadratic_gap_pos_steps (m : Nat) (hm : 1 ≤ m) :
    (∃ t : Nat, 1 ≤ t ∧ t ≤ 2 ^ m ∧ 2 * (t - 1) * t ≤ 4 ^ m ∧
      le (1 : DyadicQ) (natCast 2 * (dyadicInvPow4 m *
        (groverCoeffA (dyadicInvPow4 m) t * groverCoeffA (dyadicInvPow4 m) t)))) ∧
    (∀ (T : Nat) (D : Int) (f : BoolCubeFn (4 ^ m)),
      0 < D →
      3 * f (fun _ => false) ≤ D →
      (∀ i : Fin (4 ^ m), 2 * D ≤ 3 * f (singleMask i)) →
      (∀ (x : Fin (4 ^ m) → Bool) (i : Fin (4 ^ m)),
        ((4 ^ m : Nat) : Int) * ((f (flipBit x i) - f x).natAbs : Int) ≤ 4 * T * 2 ^ 0 * D) →
      4 ^ m ≤ 12 * T) := by
  obtain ⟨⟨t, ht_le, hq_nat, hprob⟩, hclass⟩ := grover_vs_classical_or_quadratic_gap m
  have h2p_lt1 : natCast 2 * dyadicInvPow4 m < (1 : DyadicQ) := by
    have h4pos : (0 : DyadicQ) < natCast (4 ^ m) := natCast_pos (Nat.pow_pos (by decide))
    apply lt_of_mul_lt_mul_left_pos h4pos
    rw [mul_one,
        show natCast (4 ^ m) * (natCast 2 * dyadicInvPow4 m) =
          natCast 2 * (natCast (4 ^ m) * dyadicInvPow4 m) by poly_ring_r,
        dyadicInvPow4_mul_pow4, mul_one]
    have h4ge : 4 ≤ 4 ^ m := by
      calc 4 = 4 ^ 1 := rfl
        _ ≤ 4 ^ m := Nat.pow_le_pow_right (by decide) hm
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show 3 ≤ 4 ^ m by omega)
    rw [hd, natCast_add, ← sub_pos_iff,
        show (natCast 3 + natCast d : DyadicQ) - natCast 2 = 1 + natCast d by poly_ring_r]
    rw [add_comm]
    exact add_pos_of_nonneg_of_pos (natCast_nonneg d) zero_lt_one
  have ht_pos : 1 ≤ t := by
    cases t with
    | zero =>
        simp only [groverCoeffA_zero, mul_one] at hprob
        exact False.elim (not_lt_of_le_ord hprob h2p_lt1)
    | succ k => exact Nat.succ_pos k
  exact ⟨⟨t, ht_pos, ht_le, hq_nat, hprob⟩, hclass⟩

end GroverVsSensitivity

/-! ============================================================================================
    PART 2: PADDED GAP-CAPP SUB-QUADRATIC SIMULATION VS. NEXP ⊈ P/POLY WIN-WIN & TSEITIN CEILING
    ============================================================================================ -/

section WilliamsWinWinAndTseitin

private theorem nat_eq_of_int {a b : Nat} (h : (a : Int) = (b : Int)) : a = b :=
  Int.ofNat.inj h

/-- Elementary quadratic-vs-exponential domination: `b * b ≤ 2 ^ b` for every `b ≥ 4`. -/
theorem nat_sq_le_two_pow : ∀ b : Nat, 4 ≤ b → b * b ≤ 2 ^ b
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, _ => by decide
  | b + 1, h => by
      by_cases hb4 : 4 ≤ b
      · have ih := nat_sq_le_two_pow b hb4
        have hstep : (b + 1) * (b + 1) ≤ 2 * (b * b) := by
          have : (b + 1) * (b + 1) = b * b + 2 * b + 1 := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
          have h2b : 2 * b + 1 ≤ b * b := by
            have : 3 * b ≤ b * b := Nat.mul_le_mul_right b (by omega)
            omega
          omega
        calc (b + 1) * (b + 1) ≤ 2 * (b * b) := hstep
          _ ≤ 2 * 2 ^ b := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ (b + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      · have hb : b = 3 := by omega
        subst hb; decide

/-- Constructive exponential beats every polynomial: for all `C, k : Nat`, there exists an explicit
    threshold `m0` such that `C * (m + 1) ^ k < 2 ^ m` for every `m ≥ m0`. -/
theorem exists_m0_poly_lt_two_pow (C k : Nat) :
    ∃ m0 : Nat, ∀ m : Nat, m0 ≤ m → C * (m + 1) ^ k < 2 ^ m := by
  let A := 2 * (k + 1) + C + 1
  let b0 := max 4 (A + 1)
  refine ⟨(k + 1) * b0, fun m hm => ?_⟩
  have hk1 : 0 < k + 1 := Nat.succ_pos k
  let b := m / (k + 1)
  have hb_ge : b0 ≤ b := (Nat.le_div_iff_mul_le hk1).mpr (by rw [Nat.mul_comm]; exact hm)
  have hb4 : 4 ≤ b := Nat.le_trans (Nat.le_max_left _ _) hb_ge
  have hbA : A + 1 ≤ b := Nat.le_trans (Nat.le_max_right _ _) hb_ge
  have hb2 : b * b ≤ 2 ^ b := nat_sq_le_two_pow b hb4
  have hm_lt : m < (k + 1) * (b + 1) := by
    have := (Nat.div_lt_iff_lt_mul hk1).mp (Nat.lt_succ_self b)
    rw [Nat.mul_comm] at this; exact this
  have hbase : m + 1 ≤ 2 ^ b := by
    have h1 : m + 1 ≤ (k + 1) * (b + 1) := hm_lt
    have h2 : (k + 1) * (b + 1) ≤ 2 * (k + 1) * b := by
      have : b + 1 ≤ 2 * b := by omega
      calc (k + 1) * (b + 1) ≤ (k + 1) * (2 * b) := Nat.mul_le_mul_left (k + 1) this
        _ = 2 * (k + 1) * b := by rw [Nat.mul_left_comm (k + 1) 2 b, ← Nat.mul_assoc]
    have h3 : 2 * (k + 1) * b ≤ A * b := Nat.mul_le_mul_right b (by omega)
    have h4 : A * b ≤ b * b := Nat.mul_le_mul_right b (by omega)
    exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_trans h3 (Nat.le_trans h4 hb2)))
  have hC : C < 2 ^ b := by
    have h1 : C < b := by omega
    have h2 : b ≤ b * b := Nat.le_mul_of_pos_left b (by omega)
    exact Nat.lt_of_lt_of_le h1 (Nat.le_trans h2 hb2)
  have hpow : (m + 1) ^ k ≤ (2 ^ b) ^ k := Nat.pow_le_pow_left hbase k
  have hmul : C * (m + 1) ^ k < 2 ^ b * (2 ^ b) ^ k :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left C hpow)
      (Nat.mul_lt_mul_of_pos_right hC (Nat.pow_pos (Nat.two_pow_pos b)))
  have hcombine : 2 ^ b * (2 ^ b) ^ k = 2 ^ (b * (k + 1)) := by
    rw [Nat.mul_comm, ← Nat.pow_succ, ← Nat.pow_mul]
  have hdiv : b * (k + 1) ≤ m := by
    rw [Nat.mul_comm]; exact Nat.mul_div_le m (k + 1)
  exact Nat.lt_of_lt_of_le (hcombine ▸ hmul) (Nat.pow_le_pow_right (by decide) hdiv)

/-- **`subquadratic_sim_beats_exhaustive_capp`**:
    Exact integer-exponent arithmetic for Williams's padded `Gap-CAPP` / `CircuitSAT` reduction
    (`n = 2 * m`, padded quantum runtime `T_Q ≤ c_Q * 2^m * s`):
    Whenever a deterministic simulator achieves sub-quadratic exponent `p / q < 2`
    (`T_D ^ q ≤ C * T_Q ^ p` with `0 < q`, `p < 2 * q`, `gap := 2 * q - p ≥ 1`), for every
    polynomial circuit size bound `s ≤ A * (2 * m + 1) ^ k` there exists `m0` such that for all
    `m ≥ m0`:
    1. `T_D ^ (2 * q) * 2 ^ (gap * m) < (2 ^ (2 * m)) ^ (2 * q)` (strict `2^{(1 - gap/(4q)) n}` bound),
    2. `T_D * 2 ^ ((gap * m) / (2 * q)) < 2 ^ (2 * m)` (explicit `Nat` multiplicative savings), and
    3. `T_D * 2 ^ (m / (2 * q)) < 2 ^ (2 * m)` (`2^{n - Ω(n)}` exponential savings over `2^n`). -/
theorem subquadratic_sim_beats_exhaustive_capp (p q C cQ A k : Nat)
    (hq : 0 < q) (hsub : p < 2 * q) :
    let gap := 2 * q - p
    ∃ m0 : Nat, ∀ (m s T_D : Nat), m0 ≤ m →
      s ≤ A * (2 * m + 1) ^ k →
      T_D ^ q ≤ C * (cQ * 2 ^ m * s) ^ p →
      T_D ^ (2 * q) * 2 ^ (gap * m) < (2 ^ (2 * m)) ^ (2 * q) ∧
      T_D * 2 ^ ((gap * m) / (2 * q)) < 2 ^ (2 * m) ∧
      T_D * 2 ^ (m / (2 * q)) < 2 ^ (2 * m) := by
  dsimp only
  let gap := 2 * q - p
  have hgap : 1 ≤ gap := by dsimp [gap]; omega
  -- Bound the polynomial prefactor `(C * (cQ * A * 2^k)^p)^2 * (m + 1)^(2 * k * p) < 2^m`.
  let baseConst := C * (cQ * (A * 2 ^ k)) ^ p
  let prefConst := baseConst * baseConst + 1
  obtain ⟨m0, hm0⟩ := exists_m0_poly_lt_two_pow prefConst (2 * k * p)
  refine ⟨m0, fun m s T_D hm hs hsim => ?_⟩
  have h2m1 : 2 * m + 1 ≤ 2 * (m + 1) := by omega
  have hs_le : s ≤ (A * 2 ^ k) * (m + 1) ^ k := by
    calc s ≤ A * (2 * m + 1) ^ k := hs
      _ ≤ A * (2 * (m + 1)) ^ k := Nat.mul_le_mul_left A (Nat.pow_le_pow_left h2m1 k)
      _ = A * (2 ^ k * (m + 1) ^ k) := by rw [Nat.mul_pow]
      _ = (A * 2 ^ k) * (m + 1) ^ k := by rw [Nat.mul_assoc]
  have hTDq : T_D ^ q ≤ baseConst * (m + 1) ^ (k * p) * 2 ^ (p * m) := by
    calc T_D ^ q ≤ C * (cQ * 2 ^ m * s) ^ p := hsim
      _ ≤ C * (cQ * 2 ^ m * ((A * 2 ^ k) * (m + 1) ^ k)) ^ p :=
          Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hs_le) p)
      _ = C * (((cQ * (A * 2 ^ k)) * (m + 1) ^ k) * 2 ^ m) ^ p := by
          congr 2; rw [Nat.mul_assoc, Nat.mul_left_comm (2 ^ m), ← Nat.mul_assoc, Nat.mul_comm (2 ^ m)]
          simp only [Nat.mul_assoc]
      _ = C * (((cQ * (A * 2 ^ k)) ^ p * ((m + 1) ^ k) ^ p) * (2 ^ m) ^ p) := by
          rw [Nat.mul_pow, Nat.mul_pow]
      _ = (C * (cQ * (A * 2 ^ k)) ^ p) * (m + 1) ^ (k * p) * 2 ^ (p * m) := by
          rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm m p]
          simp only [Nat.mul_assoc]
  have hTD2q : T_D ^ (2 * q) ≤ (baseConst * baseConst) * (m + 1) ^ (2 * k * p) * 2 ^ (2 * p * m) := by
    have hsq : (T_D ^ q) * (T_D ^ q) ≤
        (baseConst * (m + 1) ^ (k * p) * 2 ^ (p * m)) *
        (baseConst * (m + 1) ^ (k * p) * 2 ^ (p * m)) :=
      Nat.mul_le_mul hTDq hTDq
    have hL : T_D ^ (2 * q) = (T_D ^ q) * (T_D ^ q) := by
      rw [Nat.mul_comm 2 q, Nat.pow_mul, Nat.pow_two]
    have hR : (baseConst * (m + 1) ^ (k * p) * 2 ^ (p * m)) *
        (baseConst * (m + 1) ^ (k * p) * 2 ^ (p * m)) =
        (baseConst * baseConst) * (m + 1) ^ (2 * k * p) * 2 ^ (2 * p * m) := by
      have h1 : (m + 1) ^ (k * p) * (m + 1) ^ (k * p) = (m + 1) ^ (2 * k * p) := by
        rw [← Nat.pow_add, show k * p + k * p = 2 * k * p by
          rw [Nat.mul_assoc, Nat.two_mul]]
      have h2 : 2 ^ (p * m) * 2 ^ (p * m) = 2 ^ (2 * p * m) := by
        rw [← Nat.pow_add, show p * m + p * m = 2 * p * m by
          rw [Nat.mul_assoc, Nat.two_mul]]
      calc (baseConst * (m + 1) ^ (k * p) * 2 ^ (p * m)) *
              (baseConst * (m + 1) ^ (k * p) * 2 ^ (p * m))
          = (baseConst * baseConst) * ((m + 1) ^ (k * p) * (m + 1) ^ (k * p)) *
              (2 ^ (p * m) * 2 ^ (p * m)) := nat_eq_of_int (by simp only [Int.natCast_mul]; poly_ring_r)
        _ = (baseConst * baseConst) * (m + 1) ^ (2 * k * p) * 2 ^ (2 * p * m) := by rw [h1, h2]
    rwa [← hL, hR] at hsq
  have hpoly_lt : (baseConst * baseConst) * (m + 1) ^ (2 * k * p) < 2 ^ (gap * m) := by
    have h1 : (baseConst * baseConst) * (m + 1) ^ (2 * k * p) < 2 ^ m :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_succ _)) (hm0 m hm)
    have h2 : 2 ^ m ≤ 2 ^ (gap * m) :=
      Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left m hgap)
    exact Nat.lt_of_lt_of_le h1 h2
  have hexp_eq : 2 * p * m + gap * m + gap * m = 2 * m * (2 * q) := by
    have : 2 * p + gap + gap = 4 * q := by dsimp [gap]; omega
    calc 2 * p * m + gap * m + gap * m = (2 * p + gap + gap) * m := by
          rw [Nat.add_mul, Nat.add_mul]
      _ = 4 * q * m := by rw [this]
      _ = 2 * m * (2 * q) := by
          rw [show 4 * q = 2 * (2 * q) by omega, Nat.mul_assoc, Nat.mul_comm (2 * q) m, ← Nat.mul_assoc]
  have hmain : T_D ^ (2 * q) * 2 ^ (gap * m) < (2 ^ (2 * m)) ^ (2 * q) := by
    have hpos : 0 < 2 ^ (2 * p * m + gap * m) := Nat.two_pow_pos _
    calc T_D ^ (2 * q) * 2 ^ (gap * m)
        ≤ ((baseConst * baseConst) * (m + 1) ^ (2 * k * p) * 2 ^ (2 * p * m)) * 2 ^ (gap * m) :=
          Nat.mul_le_mul_right _ hTD2q
      _ = (baseConst * baseConst) * (m + 1) ^ (2 * k * p) * 2 ^ (2 * p * m + gap * m) := by
          rw [Nat.mul_assoc, ← Nat.pow_add]
      _ < 2 ^ (gap * m) * 2 ^ (2 * p * m + gap * m) :=
          Nat.mul_lt_mul_of_pos_right hpoly_lt hpos
      _ = 2 ^ (2 * p * m + gap * m + gap * m) := by
          rw [← Nat.pow_add, Nat.add_comm]
      _ = 2 ^ (2 * m * (2 * q)) := by rw [hexp_eq]
      _ = (2 ^ (2 * m)) ^ (2 * q) := by rw [Nat.pow_mul]
  have hlin_gap : T_D * 2 ^ ((gap * m) / (2 * q)) < 2 ^ (2 * m) := by
    have h2q : 0 < 2 * q := by omega
    have hdiv_le : (gap * m) / (2 * q) * (2 * q) ≤ gap * m := by
      rw [Nat.mul_comm]; exact Nat.mul_div_le (gap * m) (2 * q)
    have hpow_lt : (T_D * 2 ^ ((gap * m) / (2 * q))) ^ (2 * q) < (2 ^ (2 * m)) ^ (2 * q) := by
      calc (T_D * 2 ^ ((gap * m) / (2 * q))) ^ (2 * q)
          = T_D ^ (2 * q) * 2 ^ ((gap * m) / (2 * q) * (2 * q)) := by
            rw [Nat.mul_pow, ← Nat.pow_mul]
        _ ≤ T_D ^ (2 * q) * 2 ^ (gap * m) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hdiv_le)
        _ < (2 ^ (2 * m)) ^ (2 * q) := hmain
    rcases Nat.lt_or_ge (T_D * 2 ^ ((gap * m) / (2 * q))) (2 ^ (2 * m)) with hlt | hge
    · exact hlt
    · exfalso
      have := Nat.pow_le_pow_left hge (2 * q)
      omega
  have hlin_one : T_D * 2 ^ (m / (2 * q)) < 2 ^ (2 * m) := by
    have hm_le : m ≤ gap * m := Nat.le_mul_of_pos_left m hgap
    have hdiv_mono : m / (2 * q) ≤ (gap * m) / (2 * q) := Nat.div_le_div_right hm_le
    exact Nat.lt_of_le_of_lt
      (Nat.mul_le_mul_left T_D (Nat.pow_le_pow_right (by decide) hdiv_mono)) hlin_gap
  exact ⟨hmain, hlin_gap, hlin_one⟩

/-- Named wrapper exposing the explicit `m0` savings witness for padded `Gap-CAPP` / `CircuitSAT`. -/
theorem exists_m0_subquadratic_capp_savings (p q C cQ A k : Nat)
    (hq : 0 < q) (hsub : p < 2 * q) :
    ∃ m0 : Nat, ∀ (m s T_D : Nat), m0 ≤ m →
      s ≤ A * (2 * m + 1) ^ k →
      T_D ^ q ≤ C * (cQ * 2 ^ m * s) ^ p →
      T_D * 2 ^ (m / (2 * q)) < 2 ^ (2 * m) := by
  obtain ⟨m0, hm0⟩ := subquadratic_sim_beats_exhaustive_capp p q C cQ A k hq hsub
  exact ⟨m0, fun m s T_D hm hs hsim => (hm0 m s T_D hm hs hsim).2.2⟩

/-- Abstract deterministic simulation profile for `PromiseBQTIME(T_Q)` parameterized by a task
    family `DetTime (n s : Nat) : Nat` giving the deterministic runtime on `n`-input circuits of
    size `s` solved quantumly via padded Grover `Gap-CAPP` / `CircuitSAT` in `cQ * 2^(n/2) * s`
    gates. -/
def HasSubquadraticBQPSim (DetTime : Nat → Nat → Nat) (cQ : Nat) : Prop :=
  ∃ p q C : Nat, 0 < q ∧ p < 2 * q ∧
    ∀ m s : Nat, (DetTime (2 * m) s) ^ q ≤ C * (cQ * 2 ^ m * s) ^ p

/-- Nontrivial deterministic `2^{n - Ω(n)} * poly(s)` `Gap-CAPP` / `CircuitSAT` algorithm profile:
    there is a fixed linear savings denominator `d > 0` such that for every polynomial circuit-size
    bound `A * (n + 1)^k`, `DetTime (2 * m) s * 2^(m / d) < 2^(2 * m)` for all sufficiently large `m`. -/
def HasNontrivialDetCAPP (DetTime : Nat → Nat → Nat) : Prop :=
  ∃ d : Nat, 0 < d ∧
    ∀ A k : Nat, ∃ m0 : Nat, ∀ m s : Nat, m0 ≤ m → s ≤ A * (2 * m + 1) ^ k →
      DetTime (2 * m) s * 2 ^ (m / d) < 2 ^ (2 * m)

/-- **`bqp_subquadratic_or_fast_capp_winwin`** (Algorithmic Transfer):
    Any sub-quadratic deterministic simulation of padded Grover `Gap-CAPP` / `CircuitSAT`
    (`HasSubquadraticBQPSim DetTime cQ`) unconditionally yields a `2^{n - Ω(n)}` deterministic
    `Gap-CAPP` algorithm (`HasNontrivialDetCAPP DetTime`). -/
theorem bqp_subquadratic_or_fast_capp_winwin {DetTime : Nat → Nat → Nat} {cQ : Nat}
    (hsim : HasSubquadraticBQPSim DetTime cQ) :
    HasNontrivialDetCAPP DetTime := by
  obtain ⟨p, q, C, hq, hsub, hbound⟩ := hsim
  refine ⟨2 * q, by omega, fun A k => ?_⟩
  obtain ⟨m0, hm0⟩ := exists_m0_subquadratic_capp_savings p q C cQ A k hq hsub
  exact ⟨m0, fun m s hm hs => hm0 m s (DetTime (2 * m) s) hm hs (hbound m s)⟩

/-- **`WilliamsEasyWitnessLaw`** (Conditional Complexity-Transfer Premise):
    Assumed conditional structure premise packaging the Williams (`JACM 2014`) easy-witness transfer
    from `HasNontrivialDetCAPP DetTime` to `∃ L, NEXP L ∧ ¬ PPoly L` (not proved unconditionally
    for Turing-machine `NEXP` here; the unconditional exponent reduction is
    `bqp_subquadratic_or_fast_capp_winwin`, a concrete Boolean function-family model via
    `padded_hardTable_escapes_poly_circuits` is proved in
    `williamsEasyWitnessLaw_padded_hardTable_model`, and the lazy-diagonalization bridge is
    mechanized in `PvPBridge.subquadratic_grover_sat_implies_hard_witness_expLazyDiagonal`). -/
structure WilliamsEasyWitnessLaw (Lang : Type) (NEXP PPoly : Lang → Prop)
    (DetTime : Nat → Nat → Nat) : Prop where
  capp_to_nexp_lower_bound :
    HasNontrivialDetCAPP DetTime → ∃ L : Lang, NEXP L ∧ ¬ PPoly L

/-- Minimal two-element `Bool` logical-consistency check confirming that the conditional
    `WilliamsEasyWitnessLaw` structure premise is non-contradictory (whereas
    `bqp_subquadratic_or_fast_capp_winwin` and `padded_hardTable_escapes_poly_circuits` are
    unconditionally mechanized; this two-point witness is not a complexity-theoretic model — see
    `williamsEasyWitnessLaw_padded_hardTable_model` below for an actual Boolean function-family
    model separating `O(log n)`-table juntas from polynomial-size quantum circuits). -/
theorem williamsEasyWitnessLaw_nonvacuous :
    ∃ (Lang : Type) (NEXP PPoly : Lang → Prop) (DetTime : Nat → Nat → Nat),
      WilliamsEasyWitnessLaw Lang NEXP PPoly DetTime ∧
      (∃ L : Lang, NEXP L ∧ PPoly L) ∧
      (∃ L : Lang, NEXP L ∧ ¬ PPoly L) := by
  refine ⟨Bool, fun _ => True, fun b => b = true, fun _ _ => 0,
    ⟨fun _ => ⟨false, trivial, Bool.noConfusion⟩⟩,
    ⟨true, trivial, rfl⟩,
    ⟨false, trivial, Bool.noConfusion⟩⟩

/-- **`subquadratic_bqp_disallow_or_circuit_lower_bound`** (Conditional on `WilliamsEasyWitnessLaw`):
    Assumes `WilliamsEasyWitnessLaw Lang NEXP PPoly DetTime` as a conditional structure premise and
    composes it with the unconditionally mechanized exponent reduction
    `bqp_subquadratic_or_fast_capp_winwin` (see `williamsEasyWitnessLaw_padded_hardTable_model` and
    `PvPBridge.subquadratic_grover_sat_implies_hard_witness_expLazyDiagonal` for concrete
    diagonalization models):
    1. Under `WilliamsEasyWitnessLaw`, `HasSubquadraticBQPSim` yields `∃ L, NEXP L ∧ ¬ PPoly L`.
    2. Contrapositively, under `WilliamsEasyWitnessLaw`, `NEXP ⊆ PPoly` refutes
       `HasSubquadraticBQPSim`.
    3. Whenever `HasSubquadraticBQPSim` is decidable, the dichotomy
       `¬ HasSubquadraticBQPSim ∨ ∃ L, NEXP L ∧ ¬ PPoly L` holds constructively. -/
theorem subquadratic_bqp_disallow_or_circuit_lower_bound
    {Lang : Type} {NEXP PPoly : Lang → Prop} {DetTime : Nat → Nat → Nat} {cQ : Nat}
    (hW : WilliamsEasyWitnessLaw Lang NEXP PPoly DetTime) :
    (HasSubquadraticBQPSim DetTime cQ → ∃ L : Lang, NEXP L ∧ ¬ PPoly L) ∧
    ((∀ L : Lang, NEXP L → PPoly L) → ¬ HasSubquadraticBQPSim DetTime cQ) ∧
    (∀ [Decidable (HasSubquadraticBQPSim DetTime cQ)],
      ¬ HasSubquadraticBQPSim DetTime cQ ∨ ∃ L : Lang, NEXP L ∧ ¬ PPoly L) := by
  have hfwd : HasSubquadraticBQPSim DetTime cQ → ∃ L : Lang, NEXP L ∧ ¬ PPoly L :=
    fun hsim => hW.capp_to_nexp_lower_bound (bqp_subquadratic_or_fast_capp_winwin hsim)
  refine ⟨hfwd, fun hsub hsim => ?_, ?_⟩
  · obtain ⟨L, hN, hNP⟩ := hfwd hsim
    exact hNP (hsub L hN)
  · intro _
    by_cases h : HasSubquadraticBQPSim DetTime cQ
    · exact Or.inr (hfwd h)
    · exact Or.inl h

/-- Direct link to `MetaCAPP.CAPPOracle`: if a `2^{n - Ω(n)}` deterministic `CAPPOracle` with
    error `ε < 1/6` decides `Gap-CAPP` on all size-`s` circuits (via `MetaCAPP.capp_derandomizes_bpp`),
    then `HasSubquadraticBQPSim` transfers both derandomization and `NEXP ⊈ P/poly`. -/
theorem subquadratic_capp_oracle_derandomizes_and_separates
    {Circuit : Type} {R : Type} [LinearOrderedCommRing R] {μ : Circuit → R} {ε : R}
    (O : CAPPOracle Circuit μ ε) (hε : natCast 6 * ε < 1)
    {Lang : Type} {NEXP PPoly : Lang → Prop} {DetTime : Nat → Nat → Nat} {cQ : Nat}
    (hW : WilliamsEasyWitnessLaw Lang NEXP PPoly DetTime)
    (hsim : HasSubquadraticBQPSim DetTime cQ) :
    (∀ C : Circuit, le (natCast 2) (natCast 3 * μ C) → 1 < natCast 2 * O.estimate C) ∧
    (∀ C : Circuit, le (natCast 3 * μ C) 1 → natCast 2 * O.estimate C < 1) ∧
    (∃ L : Lang, NEXP L ∧ ¬ PPoly L) :=
  let hderand := capp_derandomizes_bpp O hε
  ⟨hderand.1, hderand.2.1, (subquadratic_bqp_disallow_or_circuit_lower_bound hW).1 hsim⟩

/-! ### Part 2B: Tseitin Variable-Blowup Ceiling on `#k-SAT` -/

/-- Constructive zero-axiom strict monotonicity of `2 ^ ·`. -/
private theorem two_pow_lt_two_pow {a b : Nat} (h : a < b) : 2 ^ a < 2 ^ b := by
  have h1 : 2 ^ (a + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt h)
  have h2 : 2 ^ a < 2 ^ (a + 1) := by
    rw [Nat.pow_succ]; have := Nat.two_pow_pos a; omega
  exact Nat.lt_of_lt_of_le h2 h1

/-- Constructive integer floor square root `⌊√k⌋` (`Classical.choice`-free):
    returns the largest `r ≤ k` with `r * r ≤ k`. -/
def tseitinFloorSqrt (k : Nat) : Nat :=
  let rec aux : Nat → Nat
    | 0 => 0
    | r + 1 => if (r + 1) * (r + 1) ≤ k then r + 1 else aux r
  aux k

/-- Exact specification of `tseitinFloorSqrt`: `r^2 ≤ k < (r + 1)^2` (100% constructive). -/
theorem tseitinFloorSqrt_spec (k : Nat) :
    tseitinFloorSqrt k * tseitinFloorSqrt k ≤ k ∧
    k < (tseitinFloorSqrt k + 1) * (tseitinFloorSqrt k + 1) := by
  have haux : ∀ r : Nat, k < (r + 1) * (r + 1) →
      tseitinFloorSqrt.aux k r * tseitinFloorSqrt.aux k r ≤ k ∧
      k < (tseitinFloorSqrt.aux k r + 1) * (tseitinFloorSqrt.aux k r + 1) := by
    intro r
    induction r with
    | zero =>
        intro hlt
        exact ⟨Nat.zero_le k, hlt⟩
    | succ r ih =>
        intro hlt
        show (if (r + 1) * (r + 1) ≤ k then r + 1 else tseitinFloorSqrt.aux k r) *
              (if (r + 1) * (r + 1) ≤ k then r + 1 else tseitinFloorSqrt.aux k r) ≤ k ∧
             k < ((if (r + 1) * (r + 1) ≤ k then r + 1 else tseitinFloorSqrt.aux k r) + 1) *
                 ((if (r + 1) * (r + 1) ≤ k then r + 1 else tseitinFloorSqrt.aux k r) + 1)
        if hle : (r + 1) * (r + 1) ≤ k then
          rw [ite_eq_left hle]
          exact ⟨hle, hlt⟩
        else
          rw [ite_eq_right hle]
          exact ih (Nat.lt_of_not_ge hle)
  have hk_lt : k < (k + 1) * (k + 1) := by
    have : k ≤ k * k := by cases k with | zero => omega | succ m => exact Nat.le_mul_of_pos_left _ (Nat.succ_pos m)
    rw [Nat.succ_mul, Nat.mul_succ]; omega
  exact haux k hk_lt

/-- Exact characterization of when a `2^{(n + s) / B}` `#3-SAT` solver on the `(n + s)`-variable
    Tseitin encoding of an `s`-gate, `n`-input circuit beats exhaustive `2^n` search:
    `(n + s) / B < n` holds **if and only if** `s < n * (B - 1)`. -/
theorem tseitin_savings_iff_linear_budget (n s B : Nat) (hB : 1 ≤ B) :
    (n + s) / B < n ↔ s < n * (B - 1) := by
  have hBpos : 0 < B := by omega
  rw [Nat.div_lt_iff_lt_mul hBpos]
  have hmul : n * B = n + n * (B - 1) := by
    cases B with
    | zero => omega
    | succ B' => simp only [Nat.add_sub_cancel, Nat.mul_succ]; omega
  constructor
  · intro h; omega
  · intro h; omega

/-- `n + n^2 < 2^n` for every `n ≥ 5`. -/
theorem two_pow_gt_n_add_sq : ∀ n : Nat, 5 ≤ n → n + n ^ 2 < 2 ^ n
  | 0, h | 1, h | 2, h | 3, h | 4, h => by omega
  | 5, _ => by decide
  | n + 1, h => by
      by_cases hn5 : 5 ≤ n
      · have ih := two_pow_gt_n_add_sq n hn5
        have hstep : (n + 1) + (n + 1) ^ 2 ≤ 2 * (n + n ^ 2) := by
          rw [Nat.pow_two, Nat.pow_two]
          have : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
          have hnn : 2 * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
          omega
        calc (n + 1) + (n + 1) ^ 2 ≤ 2 * (n + n ^ 2) := hstep
          _ < 2 * 2 ^ n := Nat.mul_lt_mul_of_pos_left ih (by decide)
          _ = 2 ^ (n + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      · have hn : n = 4 := by omega
        subst hn; decide

/-- Hence `Nat.log2 (n + n^2) < n` for every `n ≥ 5`. -/
theorem log2_n_add_sq_lt (n : Nat) (hn : 5 ≤ n) : Nat.log2 (n + n ^ 2) < n := by
  have hlt := two_pow_gt_n_add_sq n hn
  exact Nat.log2_lt (by omega) |>.mpr hlt

/-- **`tseitin_variable_blowup_stalls_at_superlinear`**:
    For quadratic circuits `s = n^2` and every `n ≥ 5` (in particular `n ≥ 16`), the Tseitin
    3-CNF variable count `V = n + n^2` satisfies ALL of:
    1. `0 < Nat.log2 V` and `0 < tseitinFloorSqrt (Nat.log2 V)`,
    2. For any `1 ≤ B ≤ Nat.log2 V`, `n < V / B` (and hence for any `1 ≤ B` with `B * B ≤ Nat.log2 V`,
       including `B = ⌊√log₂ V⌋`),
    3. `n < V / Nat.log2 V` (zero savings over `2^n` even with speedup divisor `B = ⌊log₂ V⌋`), and
    4. `n < V / tseitinFloorSqrt (Nat.log2 V)` (a fortiori zero savings for `B = ⌊√log₂ V⌋`).
    Thus subexponential `#3-SAT` in `2^{V / √log V}` yields superlinear `s = O(n √log n)` bounds
    (`tseitin_savings_iff_linear_budget`) but cannot reach `s = n^2` (let alone `P/poly`). -/
theorem tseitin_variable_blowup_stalls_at_superlinear (n : Nat) (hn : 5 ≤ n) :
    let V := n + n ^ 2
    0 < Nat.log2 V ∧
    0 < tseitinFloorSqrt (Nat.log2 V) ∧
    (∀ B : Nat, 1 ≤ B → B ≤ Nat.log2 V → n < V / B) ∧
    n < V / Nat.log2 V ∧
    n < V / tseitinFloorSqrt (Nat.log2 V) := by
  dsimp only
  let V := n + n ^ 2
  have hV_ge : 30 ≤ V := by
    have : 25 ≤ n * n := Nat.mul_le_mul hn hn
    dsimp [V]; rw [Nat.pow_two]; omega
  have hlog_pos : 0 < Nat.log2 V := by
    have h2 : 2 ≤ V := by omega
    exact (Nat.le_log2 (by omega)).mpr (Nat.le_trans (by decide : 2 ^ 1 ≤ 2) h2)
  have hsq_spec := tseitinFloorSqrt_spec (Nat.log2 V)
  have hsqrt_pos : 0 < tseitinFloorSqrt (Nat.log2 V) := by
    cases hsq : tseitinFloorSqrt (Nat.log2 V) with
    | zero =>
        have hlt := hsq_spec.2
        rw [hsq] at hlt; omega
    | succ _ => exact Nat.succ_pos _
  have hlog_lt : Nat.log2 V < n := log2_n_add_sq_lt n hn
  have hsqrt_le : tseitinFloorSqrt (Nat.log2 V) ≤ Nat.log2 V := by
    have hsq := hsq_spec.1
    have hle : tseitinFloorSqrt (Nat.log2 V) ≤
        tseitinFloorSqrt (Nat.log2 V) * tseitinFloorSqrt (Nat.log2 V) :=
      Nat.le_mul_of_pos_left _ hsqrt_pos
    exact Nat.le_trans hle hsq
  have hall : ∀ B : Nat, 1 ≤ B → B ≤ Nat.log2 V → n < V / B := by
    intro B hB1 hBlog
    have hBpos : 0 < B := by omega
    change n + 1 ≤ V / B
    rw [Nat.le_div_iff_mul_le hBpos]
    have hBn : B + 1 ≤ n := by omega
    have hmul : (n + 1) * B ≤ n * n := by
      have h1 : n * B + B ≤ n * (B + 1) := by rw [Nat.mul_succ]; omega
      have h2 : n * (B + 1) ≤ n * n := Nat.mul_le_mul_left n hBn
      rw [Nat.succ_mul]; exact Nat.le_trans h1 h2
    calc (n + 1) * B ≤ n * n := hmul
      _ ≤ V := by dsimp [V]; rw [Nat.pow_two]; omega
  refine ⟨hlog_pos, hsqrt_pos, hall,
    hall (Nat.log2 V) hlog_pos (Nat.le_refl _),
    hall (tseitinFloorSqrt (Nat.log2 V)) hsqrt_pos hsqrt_le⟩

/-- Side-by-side structural contrast: for `s = n^2` (and in fact any polynomial `s = A * (n + 1)^k`),
    Tseitin `#3-SAT` stalls at `V / B > n` for all `B ≤ log₂ V`, whereas Grover's `2^{n/2} * s`
    complexity keeps `s` multiplicative so any sub-quadratic `BQP` simulation beats `2^n` by `2^{Ω(n)}`. -/
theorem grover_vs_tseitin_poly_circuit_contrast (p q C cQ : Nat)
    (hq : 0 < q) (hsub : p < 2 * q) :
    (∀ n : Nat, 5 ≤ n → n < (n + n ^ 2) / Nat.log2 (n + n ^ 2)) ∧
    (∃ m0 : Nat, ∀ (m T_D : Nat), m0 ≤ m →
      T_D ^ q ≤ C * (cQ * 2 ^ m * (2 * m) ^ 2) ^ p →
      T_D * 2 ^ (m / (2 * q)) < 2 ^ (2 * m)) := by
  refine ⟨fun n hn => (tseitin_variable_blowup_stalls_at_superlinear n hn).2.2.2.1, ?_⟩
  obtain ⟨m0, hm0⟩ := exists_m0_subquadratic_capp_savings p q C cQ 1 2 hq hsub
  refine ⟨m0, fun m T_D hm hsim => hm0 m ((2 * m) ^ 2) T_D hm ?_ hsim⟩
  rw [Nat.one_mul]
  exact Nat.pow_le_pow_left (by omega) 2

end WilliamsWinWinAndTseitin

/-! ============================================================================================
    PART 3: QUANTUM LEARNING IMPLIES `BQE ⊈ C[n^k]` (AGG+21, FOCS 2021, arXiv:2012.01920)
    ============================================================================================ -/

section AGG21Diagonalization

/-- Embed a Boolean function on `m ≤ n` active prefix bits into an `n`-bit function by ignoring
    the trailing `n - m` bits. -/
def padPrefix (n m : Nat) (hm : m ≤ n) (f : (Fin m → Bool) → Bool) : (Fin n → Bool) → Bool :=
  fun x => f (fun i : Fin m => x ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩)

/-- Restrict an `n`-bit Boolean function to its first `m ≤ n` coordinates by fixing the trailing
    `n - m` coordinates to `false`. -/
def restrictPrefix (n m : Nat) (_hm : m ≤ n) (g : (Fin n → Bool) → Bool) : (Fin m → Bool) → Bool :=
  fun y => g (fun j : Fin n => if hj : j.val < m then y ⟨j.val, hj⟩ else false)

theorem restrictPrefix_padPrefix (n m : Nat) (hm : m ≤ n) (f : (Fin m → Bool) → Bool) :
    restrictPrefix n m hm (padPrefix n m hm f) = f := by
  funext y
  unfold restrictPrefix padPrefix
  congr 1
  funext i
  simp only [i.isLt, ↓reduceDIte]

/-- **`learn_then_diagonalize_escapes_class`**:
    Constructive (`Classical.choice`-free) escape from any finite concept class `C` on `m` bits of
    size `C.length < 2 ^ (2 ^ m)` using `QuantumMCSP.hardTable`, together with its `n`-bit padded
    lift `padPrefix n m hm (hardTable C id)`. -/
theorem learn_then_diagonalize_escapes_class {n m : Nat} (hm : m ≤ n)
    (C : List ((Fin m → Bool) → Bool)) (hC : C.length < 2 ^ (2 ^ m)) :
    let fHard := hardTable C id
    (∀ c ∈ C, ∃ y : Fin m → Bool, c y ≠ fHard y) ∧
    (∀ g : (Fin n → Bool) → Bool, restrictPrefix n m hm g ∈ C → g ≠ padPrefix n m hm fHard) := by
  dsimp only
  refine ⟨fun c hc => hardTable_disagrees_witness C id hC c hc, fun g hg heq => ?_⟩
  have hres : restrictPrefix n m hm g = hardTable C id := by
    rw [heq, restrictPrefix_padPrefix]
  exact hardTable_not_computed_by_list C id hC (restrictPrefix n m hm g) hg hres

/-- Upper bound `1 + 3*w + w^2 + w^3 ≤ 2 ^ (3 * (Nat.log2 w + 1) + 3)` for every `w : Nat`. -/
theorem gate_alphabet_poly_le_two_pow (w : Nat) :
    1 + 3 * w + w ^ 2 + w ^ 3 ≤ 2 ^ (3 * (Nat.log2 w + 1) + 3) := by
  have hw_lt : w < 2 ^ (Nat.log2 w + 1) := by
    rcases Nat.eq_zero_or_pos w with rfl | hpos
    · decide
    · exact Nat.lt_log2_self
  let r := 2 ^ (Nat.log2 w + 1)
  have hr1 : 1 ≤ r := Nat.two_pow_pos _
  have hw_le : w ≤ r := Nat.le_of_lt hw_lt
  have h1 : 1 + 3 * w + w ^ 2 + w ^ 3 ≤ 8 * r ^ 3 := by
    have hw2 : w ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left hw_le 2
    have hw3 : w ^ 3 ≤ r ^ 3 := Nat.pow_le_pow_left hw_le 3
    have hr_r3 : r ≤ r ^ 3 := by
      have hmul : r * 1 ≤ r * (r * r) := Nat.mul_le_mul_left r (Nat.mul_pos hr1 hr1)
      rw [Nat.mul_one] at hmul
      rw [Nat.pow_succ, Nat.pow_two, Nat.mul_comm (r * r) r]
      exact hmul
    have hr2_r3 : r ^ 2 ≤ r ^ 3 := by
      rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ hr1
    have h1_r3 : 1 ≤ r ^ 3 := Nat.pow_pos hr1
    omega
  calc 1 + 3 * w + w ^ 2 + w ^ 3 ≤ 8 * r ^ 3 := h1
    _ = 2 ^ 3 * (2 ^ (Nat.log2 w + 1)) ^ 3 := rfl
    _ = 2 ^ (3 * (Nat.log2 w + 1) + 3) := by
        rw [← Nat.pow_mul, ← Nat.pow_add, Nat.mul_comm (Nat.log2 w + 1) 3, Nat.add_comm]

/-- **`padded_hardTable_escapes_poly_circuits`** (`AGG+21` Lemma 3.3 Constructive Core):
    For any polynomial wire bound `w(n) ≤ B * (n + 1)^d` and gate bound `s(n) ≤ A * (n + 1)^k`,
    there exists `n0` such that for every `n ≥ n0`, choosing the `O(log n)` active-bit window
    `m = Nat.log2 (s(n) * (3 * (Nat.log2 (w n) + 1) + 3) + 1) + 1`:
    1. `m ≤ n` (`2^m = poly(n)`, so `hardTable` on `m` active bits runs in `PSPACE`),
    2. `(allCircuitsLe (w n) (s n)).length < 2 ^ (2 ^ m)`, and
    3. For any quantum Boolean evaluator `qEval : CircuitCode (w n) → (Fin n → Bool) → Bool`,
       the padded function `padPrefix n m hm (hardTable ...)` disagrees with every size-`≤ s(n)`
       quantum circuit on `n` input bits. -/
theorem padded_hardTable_escapes_poly_circuits (A k B d : Nat)
    (w s : Nat → Nat)
    (hw : ∀ n, w n ≤ B * (n + 1) ^ d)
    (hs : ∀ n, s n ≤ A * (n + 1) ^ k) :
    ∃ n0 : Nat, ∀ n : Nat, n0 ≤ n →
      let E := s n * (3 * (Nat.log2 (w n) + 1) + 3)
      let m := Nat.log2 (E + 1) + 1
      ∃ hm : m ≤ n,
        (allCircuitsLe (w n) (s n)).length < 2 ^ (2 ^ m) ∧
        ∀ qEval : CircuitCode (w n) → (Fin n → Bool) → Bool,
          let fHard := padPrefix n m hm
            (hardTable (allCircuitsLe (w n) (s n)) (fun c => restrictPrefix n m hm (qEval c)))
          ∀ c : CircuitCode (w n), c.length ≤ s n → qEval c ≠ fHard := by
  -- Bound `2 * (E + 1) < 2^n` via `exists_m0_poly_lt_two_pow`:
  -- Since `Nat.log2 (w n) ≤ w n ≤ B * (n + 1)^d`, `E + 1 ≤ A * (3*B + 6) * (n + 1)^(k + d) + 1`.
  let Ctot := 2 * (A * (3 * B + 6) + 1)
  obtain ⟨n0, hn0⟩ := exists_m0_poly_lt_two_pow Ctot (k + d)
  refine ⟨max n0 1, fun n hn => ?_⟩
  have hn_n0 : n0 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
  dsimp only
  let E := s n * (3 * (Nat.log2 (w n) + 1) + 3)
  let m := Nat.log2 (E + 1) + 1
  have hlogw : Nat.log2 (w n) ≤ w n := Nat.log2_le_self (w n)
  have hE_bound : 2 * (E + 1) ≤ Ctot * (n + 1) ^ (k + d) := by
    have hpow1 : 1 ≤ (n + 1) ^ d := Nat.pow_pos (Nat.succ_pos n)
    have hpow2 : 1 ≤ (n + 1) ^ (k + d) := Nat.pow_pos (Nat.succ_pos n)
    have hfac : 3 * (Nat.log2 (w n) + 1) + 3 ≤ (3 * B + 6) * (n + 1) ^ d := by
      have h1 : Nat.log2 (w n) ≤ B * (n + 1) ^ d := Nat.le_trans hlogw (hw n)
      calc 3 * (Nat.log2 (w n) + 1) + 3 = 3 * Nat.log2 (w n) + 6 := by omega
        _ ≤ 3 * (B * (n + 1) ^ d) + 6 * (n + 1) ^ d :=
            Nat.add_le_add (Nat.mul_le_mul_left 3 h1) (Nat.le_mul_of_pos_right 6 hpow1)
        _ = (3 * B + 6) * (n + 1) ^ d := by rw [Nat.add_mul, Nat.mul_assoc]
    have hE_le : E ≤ (A * (3 * B + 6)) * (n + 1) ^ (k + d) := by
      calc E ≤ (A * (n + 1) ^ k) * ((3 * B + 6) * (n + 1) ^ d) :=
            Nat.mul_le_mul (hs n) hfac
        _ = (A * (3 * B + 6)) * ((n + 1) ^ k * (n + 1) ^ d) := by
            simp only [Nat.mul_assoc]; rw [Nat.mul_left_comm ((n + 1) ^ k)]
        _ = (A * (3 * B + 6)) * (n + 1) ^ (k + d) := by rw [← Nat.pow_add]
    calc 2 * (E + 1) ≤ 2 * ((A * (3 * B + 6)) * (n + 1) ^ (k + d) + 1 * (n + 1) ^ (k + d)) := by
          omega
      _ = Ctot * (n + 1) ^ (k + d) := by
          rw [← Nat.add_mul, ← Nat.mul_assoc]
  have hE2_lt : 2 * (E + 1) < 2 ^ n := Nat.lt_of_le_of_lt hE_bound (hn0 n hn_n0)
  have hm_le : m ≤ n := by
    -- `2^m = 2 * 2^(log2(E+1)) ≤ 2 * (E+1) < 2^n`, so `m < n`, hence `m ≤ n`.
    have hpowm : 2 ^ m ≤ 2 * (E + 1) := by
      show 2 ^ (Nat.log2 (E + 1) + 1) ≤ 2 * (E + 1)
      rw [Nat.pow_succ, Nat.mul_comm]
      exact Nat.mul_le_mul_left 2 (Nat.log2_self_le (Nat.succ_ne_zero E))
    have hlt_pow : 2 ^ m < 2 ^ n := Nat.lt_of_le_of_lt hpowm hE2_lt
    rcases Nat.lt_or_ge n m with hgt | hle
    · exfalso
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.le_of_lt hgt)
      omega
    · exact hle
  have hE_lt_2m : E < 2 ^ m := by
    have hlt : E + 1 < 2 ^ (Nat.log2 (E + 1) + 1) := Nat.lt_log2_self
    dsimp [m]; omega
  have hcard : (allCircuitsLe (w n) (s n)).length < 2 ^ (2 ^ m) := by
    have h1 := (length_allCircuitsLe_bound (w n) (s n)).2
    have h2 : (1 + 3 * w n + w n ^ 2 + w n ^ 3) ^ s n ≤ 2 ^ E := by
      calc (1 + 3 * w n + w n ^ 2 + w n ^ 3) ^ s n
          ≤ (2 ^ (3 * (Nat.log2 (w n) + 1) + 3)) ^ s n :=
            Nat.pow_le_pow_left (gate_alphabet_poly_le_two_pow (w n)) (s n)
        _ = 2 ^ ((3 * (Nat.log2 (w n) + 1) + 3) * s n) := by rw [← Nat.pow_mul]
        _ = 2 ^ E := by rw [Nat.mul_comm]
    have h3 : 2 ^ E < 2 ^ (2 ^ m) := two_pow_lt_two_pow hE_lt_2m
    exact Nat.lt_of_le_of_lt (Nat.le_trans h1 h2) h3
  refine ⟨hm_le, hcard, fun qEval c hc heq => ?_⟩
  have hres : restrictPrefix n m hm_le (qEval c) =
      hardTable (allCircuitsLe (w n) (s n)) (fun c' => restrictPrefix n m hm_le (qEval c')) := by
    rw [heq, restrictPrefix_padPrefix]
  exact hardTable_not_computed_by_list (allCircuitsLe (w n) (s n))
    (fun c' => restrictPrefix n m hm_le (qEval c')) hcard c ((mem_allCircuitsLe c).mp hc) hres

/-! #### Concrete Boolean Function-Family Counting Model for `WilliamsEasyWitnessLaw` -/

/-- An infinite family of `n`-bit Boolean functions `L_n : {0, 1}^n → {0, 1}` (`n : Nat`). -/
abbrev BoolFuncFamily : Type := (n : Nat) → (Fin n → Bool) → Bool

/-- Embed an `n`-bit input `x` into `(n + 1)` wires by initializing clean output wire `n` to `false`. -/
def initCleanLastWire {n : Nat} (x : Fin n → Bool) : Fin (n + 1) → Bool :=
  fun j => if hj : j.val < n then x ⟨j.val, hj⟩ else false

/-- Concrete quantum Born-probability Boolean evaluator on `(n + 1)`-qubit `{H, X, Z, CNOT, Toffoli}`
    circuits: prepares `|x, 0⟩`, applies `c : CircuitCode (n + 1)`, and outputs `true` iff the
    Born probability of measuring `1` on wire `Fin.last n` strictly exceeds `1/2` in `DyadicQ`. -/
def evalQuantumBornLast (n : Nat) (c : CircuitCode (n + 1)) (x : Fin n → Bool) : Bool :=
  let inIdx := basisIndex (initCleanLastWire x)
  let U := evalCircuitMat c
  let prob1 : DyadicQ :=
    finSum (fun y : Fin (2 ^ (n + 1)) =>
      if basisBits y (Fin.last n) then U y inIdx * U y inIdx else 0)
  decide (DyadicQ.mk Dyadic.half < prob1)

theorem evalQuantumBornLast_nil (n : Nat) :
    evalQuantumBornLast n [] = (fun _ => false) := by
  funext x
  unfold evalQuantumBornLast
  have hsum :
      finSum (fun y : Fin (2 ^ (n + 1)) =>
        if basisBits y (Fin.last n) then
          evalCircuitMat ([] : CircuitCode (n + 1)) y (basisIndex (initCleanLastWire x)) *
          evalCircuitMat ([] : CircuitCode (n + 1)) y (basisIndex (initCleanLastWire x))
        else 0) = (0 : DyadicQ) := by
    refine (finSum_congr (g := fun _ => (0 : DyadicQ)) (fun y => ?_)).trans finSum_zero
    change (if basisBits y (Fin.last n) then
      matId (2 ^ (n + 1)) y (basisIndex (initCleanLastWire x)) *
      matId (2 ^ (n + 1)) y (basisIndex (initCleanLastWire x)) else 0) = 0
    by_cases hy : y = basisIndex (initCleanLastWire x)
    · subst hy
      have hlast : basisBits (basisIndex (initCleanLastWire x)) (Fin.last n) = false := by
        rw [basisBits_basisIndex]
        unfold initCleanLastWire
        simp [Fin.last]
      rw [hlast]
      rfl
    · simp [matId, hy, zero_mul]
  dsimp only
  rw [hsum]
  decide

/-- The constant-`false` Boolean function family. -/
def constFalseFamily : BoolFuncFamily := fun _ _ => false

/-- Concrete polynomial-size quantum circuit class `C[A · (n + 1)^k]`: `L` is computed for all
    sufficiently large `n` by an `(n + 1)`-wire `{H, X, Z, CNOT, Toffoli}` circuit of length
    `≤ A * (n + 1)^k` under `evalQuantumBornLast`. -/
def InQuantumCircuitPoly (A k : Nat) (L : BoolFuncFamily) : Prop :=
  ∃ n1 : Nat, ∀ n : Nat, n1 ≤ n →
    ∃ c : CircuitCode (n + 1), c.length ≤ A * (n + 1) ^ k ∧ evalQuantumBornLast n c = L n

/-- Concrete `O(log n)`-active-bit polynomial-table junta class (`PSPACE ⊆ EXP ⊆ NEXP` model):
    at every input length `n`, `L n` depends only on `m ≤ n` prefix bits whose full truth table
    has polynomial size `2^m ≤ C * (n + 1)^d`. -/
def InPolyTableJuntaFamily (L : BoolFuncFamily) : Prop :=
  ∃ C d : Nat, ∀ n : Nat,
    ∃ (m : Nat) (hm : m ≤ n) (f : (Fin m → Bool) → Bool),
      2 ^ m ≤ C * (n + 1) ^ d ∧ L n = padPrefix n m hm f

/-- Explicit `O(log n)`-padded `hardTable` Boolean function family diagonalizing against all
    `(n + 1)`-wire quantum circuits of size `≤ A * (n + 1)^k`. -/
def paddedHardTableFamily (A k : Nat) : BoolFuncFamily :=
  fun n =>
    let s := A * (n + 1) ^ k
    let E := s * (3 * (Nat.log2 (n + 1) + 1) + 3)
    let m := Nat.log2 (E + 1) + 1
    if hm : m ≤ n then
      padPrefix n m hm
        (hardTable (allCircuitsLe (n + 1) s)
          (fun c => restrictPrefix n m hm (evalQuantumBornLast n c)))
    else
      fun _ => false

/-- Deterministic `2^{n/2} · s` runtime profile realizing linear-exponent (`p = 1, q = 1 < 2`)
    padded `Gap-CAPP` simulation savings. -/
def groverPaddedDetTime (n s : Nat) : Nat :=
  2 ^ (n / 2) * s

/-- **`williamsEasyWitnessLaw_padded_hardTable_model`**:
    Complexity-theoretic counting/diagonalization model of `WilliamsEasyWitnessLaw` on actual
    Boolean function families `BoolFuncFamily := (n : Nat) → (Fin n → Bool) → Bool` backed by
    `padded_hardTable_escapes_poly_circuits` and `bqp_subquadratic_or_fast_capp_winwin`:
    for every polynomial circuit bound `A * (n + 1)^k`:
    1. `HasNontrivialDetCAPP groverPaddedDetTime` holds unconditionally (non-vacuous antecedent),
    2. `WilliamsEasyWitnessLaw BoolFuncFamily InPolyTableJuntaFamily (InQuantumCircuitPoly A k) groverPaddedDetTime`
       holds constructively,
    3. `constFalseFamily` inhabits `InPolyTableJuntaFamily ∩ InQuantumCircuitPoly A k`, and
    4. `paddedHardTableFamily A k` inhabits `InPolyTableJuntaFamily \ InQuantumCircuitPoly A k`. -/
theorem williamsEasyWitnessLaw_padded_hardTable_model (A k : Nat) :
    HasNontrivialDetCAPP groverPaddedDetTime ∧
    WilliamsEasyWitnessLaw BoolFuncFamily InPolyTableJuntaFamily
      (InQuantumCircuitPoly A k) groverPaddedDetTime ∧
    (InPolyTableJuntaFamily constFalseFamily ∧ InQuantumCircuitPoly A k constFalseFamily) ∧
    (InPolyTableJuntaFamily (paddedHardTableFamily A k) ∧
      ¬ InQuantumCircuitPoly A k (paddedHardTableFamily A k)) := by
  have hsim : HasSubquadraticBQPSim groverPaddedDetTime 1 := by
    refine ⟨1, 1, 1, by decide, by decide, fun m s => ?_⟩
    unfold groverPaddedDetTime
    have hdiv : (2 * m) / 2 = m := by omega
    simp [hdiv]
  have hcapp : HasNontrivialDetCAPP groverPaddedDetTime :=
    bqp_subquadratic_or_fast_capp_winwin hsim
  have hconst_junta : InPolyTableJuntaFamily constFalseFamily := by
    refine ⟨1, 0, fun n => ⟨0, Nat.zero_le n, fun _ => false, by simp, rfl⟩⟩
  have hconst_poly : InQuantumCircuitPoly A k constFalseFamily := by
    refine ⟨0, fun n _ => ⟨[], Nat.zero_le _, evalQuantumBornLast_nil n⟩⟩
  have hhard_junta : InPolyTableJuntaFamily (paddedHardTableFamily A k) := by
    refine ⟨2 * (A * 9 + 1), k + 1, fun n => ?_⟩
    let s := A * (n + 1) ^ k
    let E := s * (3 * (Nat.log2 (n + 1) + 1) + 3)
    let m := Nat.log2 (E + 1) + 1
    have hpow1 : 1 ≤ (n + 1) ^ (k + 1) := Nat.pow_pos (Nat.succ_pos n)
    by_cases hm : m ≤ n
    · refine ⟨m, hm,
        hardTable (allCircuitsLe (n + 1) s)
          (fun c => restrictPrefix n m hm (evalQuantumBornLast n c)), ?_, ?_⟩
      · have hlog : Nat.log2 (n + 1) ≤ n + 1 := Nat.log2_le_self (n + 1)
        have hfac : 3 * (Nat.log2 (n + 1) + 1) + 3 ≤ 9 * (n + 1) := by omega
        have hE_le : E ≤ (A * 9) * (n + 1) ^ (k + 1) := by
          calc E ≤ (A * (n + 1) ^ k) * (9 * (n + 1)) := Nat.mul_le_mul_left s hfac
            _ = (A * 9) * ((n + 1) ^ k * (n + 1)) := by
                simp only [Nat.mul_assoc]; rw [Nat.mul_left_comm ((n + 1) ^ k)]
            _ = (A * 9) * (n + 1) ^ (k + 1) := by rw [← Nat.pow_succ]
        have hpowm : 2 ^ m ≤ 2 * (E + 1) := by
          show 2 ^ (Nat.log2 (E + 1) + 1) ≤ 2 * (E + 1)
          rw [Nat.pow_succ, Nat.mul_comm]
          exact Nat.mul_le_mul_left 2 (Nat.log2_self_le (Nat.succ_ne_zero E))
        calc 2 ^ m ≤ 2 * (E + 1) := hpowm
          _ ≤ 2 * ((A * 9) * (n + 1) ^ (k + 1) + 1 * (n + 1) ^ (k + 1)) := by omega
          _ = 2 * (A * 9 + 1) * (n + 1) ^ (k + 1) := by rw [← Nat.add_mul, ← Nat.mul_assoc]
      · unfold paddedHardTableFamily
        dsimp only
        exact dite_eq_left hm
    · refine ⟨0, Nat.zero_le n, fun _ => false, ?_, ?_⟩
      · calc 2 ^ 0 = 1 := rfl
          _ ≤ 2 * (A * 9 + 1) * (n + 1) ^ (k + 1) :=
              Nat.mul_pos (by omega) hpow1
      · unfold paddedHardTableFamily
        dsimp only
        rw [dite_eq_right hm]
        rfl
  have hhard_not_poly : ¬ InQuantumCircuitPoly A k (paddedHardTableFamily A k) := by
    rintro ⟨n1, hn1⟩
    obtain ⟨n0, hn0⟩ := padded_hardTable_escapes_poly_circuits A k 1 1
      (fun n => n + 1) (fun n => A * (n + 1) ^ k)
      (fun n => by simp) (fun n => Nat.le_refl _)
    let n := max n0 n1
    obtain ⟨hm_le, _, hdis⟩ := hn0 n (Nat.le_max_left n0 n1)
    obtain ⟨c, hc_len, hc_eq⟩ := hn1 n (Nat.le_max_right n0 n1)
    have hfam : paddedHardTableFamily A k n =
        padPrefix n _ hm_le
          (hardTable (allCircuitsLe (n + 1) (A * (n + 1) ^ k))
            (fun c' => restrictPrefix n _ hm_le (evalQuantumBornLast n c'))) := by
      unfold paddedHardTableFamily
      simp only [hm_le, ↓reduceDIte]
    rw [hfam] at hc_eq
    exact hdis (evalQuantumBornLast n) c hc_len hc_eq
  exact ⟨hcapp,
    ⟨fun _ => ⟨paddedHardTableFamily A k, hhard_junta, hhard_not_poly⟩⟩,
    ⟨hconst_junta, hconst_poly⟩,
    ⟨hhard_junta, hhard_not_poly⟩⟩

end AGG21Diagonalization

/-! ### Part 3B: Constructive Polynomial-MGF Chernoff–Hoeffding Bound & `AGG+21` Theorem 3.1 Largeness -/

section AGG21ChernoffDensity

/-- Elementary `Nat` Bernoulli inequality: `(1 + x)^k ≥ 1 + k * x`, cleared with denominator `d`:
    `(d + x)^k ≥ d^k + k * d^(k - 1) * x`, and in particular `(d + x)^d ≥ 2 * d^d` when `x ≥ d`?
    We prove the exact scaled form `d^(k - 1) * (d + k * x) ≤ (d + x)^k` (and for `k = 0`, `1 ≤ 1`). -/
theorem bernoulli_add_scaled (d x : Nat) :
    ∀ k : Nat, d ^ k + k * x * d ^ (k - 1) ≤ (d + x) ^ k
  | 0 => by simp
  | 1 => by simp
  | k + 2 => by
      have ih := bernoulli_add_scaled d x (k + 1)
      simp only [Nat.add_sub_cancel] at ih ⊢
      have hmul : (d ^ (k + 1) + (k + 1) * x * d ^ k) * (d + x) ≤ (d + x) ^ (k + 1) * (d + x) :=
        Nat.mul_le_mul_right (d + x) ih
      rw [← Nat.pow_succ] at hmul
      refine Nat.le_trans ?_ hmul
      have hexp : (d ^ (k + 1) + (k + 1) * x * d ^ k) * (d + x) =
          d ^ (k + 2) + (k + 2) * x * d ^ (k + 1) + (k + 1) * x * x * d ^ k := by
        have hp1 : d ^ (k + 1) * d = d ^ (k + 2) := (Nat.pow_succ d (k + 1)).symm
        have hp2 : d ^ k * d = d ^ (k + 1) := (Nat.pow_succ d k).symm
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, hp1]
        have ht1 : (k + 1) * x * d ^ k * d = (k + 1) * x * d ^ (k + 1) := by
          rw [Nat.mul_assoc ((k + 1) * x), hp2]
        have ht2 : d ^ (k + 1) * x + (k + 1) * x * d ^ (k + 1) = (k + 2) * x * d ^ (k + 1) := by
          rw [Nat.mul_comm (d ^ (k + 1)) x, show x * d ^ (k + 1) = 1 * x * d ^ (k + 1) by
            rw [Nat.one_mul]]
          rw [← Nat.add_mul, ← Nat.add_mul]; congr 2; omega
        have ht3 : (k + 1) * x * d ^ k * x = (k + 1) * x * x * d ^ k := by
          rw [Nat.mul_right_comm ((k + 1) * x) (d ^ k) x]
        rw [ht1, ht3]
        omega
      rw [hexp]
      exact Nat.le_add_right _ _

/-- Corollary: `2 * d ^ (2 * k) ≤ (d + 1) ^ (2 * k)` when `d = 2 * k` (`(1 + 1/(2k))^{2k} ≥ 2`). -/
theorem bernoulli_double_block (k : Nat) (hk : 1 ≤ k) :
    2 * (2 * k) ^ (2 * k) ≤ (2 * k + 1) ^ (2 * k) := by
  have h := bernoulli_add_scaled (2 * k) 1 (2 * k)
  have hpow : 2 * k * 1 * (2 * k) ^ (2 * k - 1) = (2 * k) ^ (2 * k) := by
    rw [Nat.mul_one, Nat.mul_comm, ← Nat.pow_succ]; congr 1; omega
  rw [hpow] at h
  omega

/-- Cleared-denominator Bernoulli lower bound for subtraction:
    for `u ≤ d`, `(d - k * u) * d ^ (k - 1) ≤ (d - u) ^ k` (for `k ≥ 1`). -/
theorem bernoulli_sub_scaled (d u : Nat) :
    ∀ k : Nat, 1 ≤ k → (d - k * u) * d ^ (k - 1) ≤ (d - u) ^ k
  | 0, h => by omega
  | 1, _ => by simp
  | k + 2, _ => by
      by_cases hku : (k + 2) * u ≤ d
      · have hk1u : (k + 1) * u ≤ d := by
          have : (k + 1) * u ≤ (k + 2) * u := Nat.mul_le_mul_right u (by omega)
          omega
        have hu : u ≤ d := by
          have : 1 * u ≤ (k + 1) * u := Nat.mul_le_mul_right u (by omega)
          omega
        have ih := bernoulli_sub_scaled d u (k + 1) (Nat.succ_pos k)
        simp only [Nat.add_sub_cancel] at ih ⊢
        have hmul : (d - (k + 1) * u) * d ^ k * (d - u) ≤ (d - u) ^ (k + 1) * (d - u) :=
          Nat.mul_le_mul_right (d - u) ih
        rw [← Nat.pow_succ] at hmul
        refine Nat.le_trans ?_ hmul
        have hcore : (d - (k + 2) * u) * d ≤ (d - (k + 1) * u) * (d - u) := by
          -- `(d - (k+1)u)(d - u) = d^2 - (k+2)ud + (k+1)u^2 ≥ d^2 - (k+2)ud = (d - (k+2)u) d`
          have hInt : ((d - (k + 2) * u : Nat) : Int) * (d : Int) ≤
              ((d - (k + 1) * u : Nat) : Int) * ((d - u : Nat) : Int) := by
            rw [Int.ofNat_sub hku, Int.ofNat_sub hk1u, Int.ofNat_sub hu]
            have hdiff : ((d : Int) - ((k + 1) * u : Nat)) * ((d : Int) - (u : Int)) -
                ((d : Int) - ((k + 2) * u : Nat)) * (d : Int) =
                ((k + 1 : Nat) : Int) * ((u : Int) * (u : Int)) := by
              push_cast; poly_ring_r
            have hnn : (0 : Int) ≤ ((k + 1 : Nat) : Int) * ((u : Int) * (u : Int)) :=
              Int.mul_nonneg (Int.natCast_nonneg _) (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
            omega
          exact Int.ofNat_le.mp (by simpa only [Int.natCast_mul] using hInt)
        calc (d - (k + 2) * u) * d ^ (k + 1)
            = (d - (k + 2) * u) * d * d ^ k := by
              rw [Nat.pow_succ, Nat.mul_comm (d ^ k) d, ← Nat.mul_assoc]
          _ ≤ (d - (k + 1) * u) * (d - u) * d ^ k := Nat.mul_le_mul_right (d ^ k) hcore
          _ = (d - (k + 1) * u) * d ^ k * (d - u) := by rw [Nat.mul_right_comm]
      · have hz : d - (k + 2) * u = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hku)
        rw [hz, Nat.zero_mul]; exact Nat.zero_le _

/-- Key single-step MGF inequality for `k ≥ 1`, `q = 2 * k`, `p = 1`:
    `(q^2 - 1)^k * (q + 1) * (2 * k) ≥ (q^2)^k * (q - 1) * (2 * k + 1)`
    (i.e. `(1 - 1/(4k^2))^k * (1 + 1/(2k))/(1 - 1/(2k)) ≥ 1 + 1/(2k)`). -/
theorem mgf_single_step_factor (k : Nat) (hk : 1 ≤ k) :
    (2 * k + 1) * ((2 * k - 1) * (4 * k * k) ^ k) ≤
      (2 * k) * ((2 * k + 1) * (4 * k * k - 1) ^ k) := by
  -- Cancel the common factor `(2k + 1)`; it suffices that `(2k - 1) * (4k^2)^k ≤ 2k * (4k^2 - 1)^k`.
  -- Bernoulli gives `(4k^2 - 1)^k ≥ (4k^2 - k) * (4k^2)^(k - 1)`, and
  -- `2k * (4k^2 - k) = (2k - 1/2) * 4k^2 ≥ (2k - 1) * 4k^2`.
  have hbern := bernoulli_sub_scaled (4 * k * k) 1 k hk
  rw [Nat.mul_one] at hbern
  -- `2k * (4k^2 - k) * (4k^2)^(k - 1) = (2k * 4k - 2k) * k * (4k^2)^(k-1)` vs `(2k - 1) * (4k^2)^k`:
  have hbase : (2 * k - 1) * (4 * k * k) ≤ 2 * k * (4 * k * k - k) := by
    have hk2 : k ≤ 4 * k * k := by
      have : 1 * k ≤ (4 * k) * k := Nat.mul_le_mul_right k (by omega)
      omega
    have hInt : ((2 * k - 1 : Nat) : Int) * ((4 * k * k : Nat) : Int) ≤
        ((2 * k : Nat) : Int) * ((4 * k * k - k : Nat) : Int) := by
      rw [Int.ofNat_sub (by omega : 1 ≤ 2 * k), Int.ofNat_sub hk2]
      have hdiff : ((2 * k : Nat) : Int) * (((4 * k * k : Nat) : Int) - (k : Int)) -
          (((2 * k : Nat) : Int) - 1) * ((4 * k * k : Nat) : Int) =
          2 * (k : Int) * (k : Int) := by push_cast; poly_ring_r
      have hnn : (0 : Int) ≤ 2 * (k : Int) * (k : Int) := by
        exact Int.mul_nonneg (Int.mul_nonneg (by decide) (Int.natCast_nonneg k)) (Int.natCast_nonneg k)
      push_cast at hdiff ⊢; omega
    exact Int.ofNat_le.mp (by simpa only [Int.natCast_mul] using hInt)
  have hcore : (2 * k - 1) * (4 * k * k) ^ k ≤ 2 * k * (4 * k * k - 1) ^ k := by
    have hkpow : (4 * k * k) ^ k = (4 * k * k) * (4 * k * k) ^ (k - 1) := by
      rw [Nat.mul_comm (4 * k * k), ← Nat.pow_succ]; congr 1; omega
    calc (2 * k - 1) * (4 * k * k) ^ k
        = (2 * k - 1) * (4 * k * k) * (4 * k * k) ^ (k - 1) := by rw [hkpow, ← Nat.mul_assoc]
      _ ≤ 2 * k * (4 * k * k - k) * (4 * k * k) ^ (k - 1) := Nat.mul_le_mul_right _ hbase
      _ = 2 * k * ((4 * k * k - k) * (4 * k * k) ^ (k - 1)) := by rw [Nat.mul_assoc]
      _ ≤ 2 * k * (4 * k * k - 1) ^ k := Nat.mul_le_mul_left _ hbern
  calc (2 * k + 1) * ((2 * k - 1) * (4 * k * k) ^ k)
      ≤ (2 * k + 1) * (2 * k * (4 * k * k - 1) ^ k) := Nat.mul_le_mul_left _ hcore
    _ = 2 * k * ((2 * k + 1) * (4 * k * k - 1) ^ k) := by rw [Nat.mul_left_comm]

/-- Exponential MGF lower bound in pure `Nat` arithmetic:
    Whenever `N ≤ 2 * t * k` (`k ≥ 1`, `q = 2 * k`, `p = 1`) and `2 * a ≥ N + 2 * t` (`a ≤ N`),
    the discrete MGF weight `(q + 1)^a * (q - 1)^(N - a)` satisfies:
    `2 ^ (t / (2 * k)) * q ^ N ≤ (q + 1) ^ a * (q - 1) ^ (N - a)`. -/
theorem mgf_discrete_weight_ge_two_pow (N t k a : Nat) (hk : 1 ≤ k)
    (hNle : N ≤ 2 * t * k) (ha_le : a ≤ N) (ha_ge : N + 2 * t ≤ 2 * a) :
    2 ^ (t / (2 * k)) * (2 * k) ^ N ≤ (2 * k + 1) ^ a * (2 * k - 1) ^ (N - a) := by
  let q := 2 * k
  let E := t / (2 * k)
  -- It suffices to prove the squared inequality:
  -- `(2^E * q^N)^2 ≤ ((q + 1)^a * (q - 1)^(N - a))^2`.
  have hsq : (2 ^ E * q ^ N) * (2 ^ E * q ^ N) ≤
      ((q + 1) ^ a * (q - 1) ^ (N - a)) * ((q + 1) ^ a * (q - 1) ^ (N - a)) := by
    -- With `m := N - a` and `d := 2a - N` (so `2m + d = N`):
    -- `(q + 1)^a * (q - 1)^m = (q^2 - 1)^m * (q + 1)^d`, hence
    -- `((q + 1)^a * (q - 1)^m)^2 * (q - 1)^d = (q^2 - 1)^N * (q + 1)^d`, with no division.
    let m := N - a
    let d := 2 * a - N
    have h4k_pos : 0 < 4 * k * k := Nat.mul_pos (Nat.mul_pos (by decide) hk) hk
    have hq2m1 : (q + 1) * (q - 1) = 4 * k * k - 1 := by
      have hInt : ((q + 1 : Nat) : Int) * ((q - 1 : Nat) : Int) = ((4 * k * k - 1 : Nat) : Int) := by
        rw [Int.ofNat_sub (by dsimp [q]; omega : 1 ≤ q), Int.ofNat_sub h4k_pos]
        dsimp [q]; push_cast; poly_ring_r
      exact Int.ofNat.inj (by
        show (((q + 1) * (q - 1) : Nat) : Int) = ((4 * k * k - 1 : Nat) : Int)
        rw [Int.natCast_mul]; exact hInt)
    have h2md : 2 * m + d = N := by dsimp [m, d]; omega
    have hmd : m + d = a := by dsimp [m, d]; omega
    have hd_ge : 2 * t ≤ d := by dsimp [d]; omega
    have hq_sq : q * q = 4 * k * k := Int.ofNat.inj (by dsimp [q]; push_cast; poly_ring_r)
    -- Step 1: exact identity `((q+1)^a (q-1)^m)^2 * (q-1)^d = (4k^2 - 1)^N * (q+1)^d`
    have hrhs_id : ((q + 1) ^ a * (q - 1) ^ m) * ((q + 1) ^ a * (q - 1) ^ m) * (q - 1) ^ d =
        (4 * k * k - 1) ^ N * (q + 1) ^ d := by
      have h1 : (q + 1) ^ a * (q - 1) ^ m = (4 * k * k - 1) ^ m * (q + 1) ^ d := by
        rw [← hmd, Nat.pow_add, Nat.mul_right_comm, ← Nat.mul_pow, hq2m1]
      rw [h1]
      calc ((4 * k * k - 1) ^ m * (q + 1) ^ d) * ((4 * k * k - 1) ^ m * (q + 1) ^ d) * (q - 1) ^ d
          = ((4 * k * k - 1) ^ m * (4 * k * k - 1) ^ m) *
            ((q + 1) ^ d * (q - 1) ^ d) * (q + 1) ^ d :=
            nat_eq_of_int (by simp only [Int.natCast_mul]; poly_ring_r)
        _ = (4 * k * k - 1) ^ (2 * m) * (4 * k * k - 1) ^ d * (q + 1) ^ d := by
            rw [← Nat.pow_add, ← Nat.two_mul, ← Nat.mul_pow, hq2m1]
        _ = (4 * k * k - 1) ^ N * (q + 1) ^ d := by rw [← Nat.pow_add, h2md]
    -- Step 2: `((2k+1)/(2k))^(2t) * (q-1)^(2t) * (4k^2)^N ≤ (q+1)^(2t) * (4k^2 - 1)^N`
    have hstep_pow := Nat.pow_le_pow_left (mgf_single_step_factor k hk) (2 * t)
    -- `((2k+1) * ((2k-1) * (4k^2)^k))^(2t) ≤ ((2k) * ((2k+1) * (4k^2 - 1)^k))^(2t)`
    have hblock : (2 ^ E * 2 ^ E) * q ^ (2 * t) ≤ (q + 1) ^ (2 * t) := by
      have h4kE : (2 * k) * (2 * E) ≤ 2 * t := by
        have hdiv := Nat.mul_div_le t (2 * k)
        dsimp [E]
        calc (2 * k) * (2 * (t / (2 * k))) = 2 * ((2 * k) * (t / (2 * k))) := by rw [Nat.mul_left_comm]
          _ ≤ 2 * t := Nat.mul_le_mul_left 2 hdiv
      have hpow_blk := Nat.pow_le_pow_left (bernoulli_double_block k hk) (2 * E)
      -- `(2 * q^(2k))^(2E) ≤ (q + 1)^(2k * 2E)`
      have hqle : q ≤ q + 1 := Nat.le_succ q
      have hrem : (2 * k) * (2 * E) + (2 * t - (2 * k) * (2 * E)) = 2 * t :=
        Nat.add_sub_cancel' h4kE
      calc (2 ^ E * 2 ^ E) * q ^ (2 * t)
          = 2 ^ (2 * E) * (q ^ ((2 * k) * (2 * E)) * q ^ (2 * t - (2 * k) * (2 * E))) := by
            rw [← Nat.pow_add, ← Nat.two_mul, ← Nat.pow_add, hrem]
        _ = (2 * q ^ (2 * k)) ^ (2 * E) * q ^ (2 * t - (2 * k) * (2 * E)) := by
            have hpow_eq : (2 * q ^ (2 * k)) ^ (2 * E) = 2 ^ (2 * E) * q ^ ((2 * k) * (2 * E)) := by
              rw [Nat.mul_pow, ← Nat.pow_mul]
            rw [hpow_eq, Nat.mul_assoc]
            exact nat_eq_of_int (by simp only [Int.natCast_mul]; poly_ring_r)
        _ ≤ ((q + 1) ^ (2 * k)) ^ (2 * E) * (q + 1) ^ (2 * t - (2 * k) * (2 * E)) :=
            Nat.mul_le_mul hpow_blk (Nat.pow_le_pow_left hqle _)
        _ = (q + 1) ^ (2 * t) := by rw [← Nat.pow_mul, ← Nat.pow_add, hrem]
    -- Step 3: combine `hblock`, `hstep_pow`, and `N ≤ 2 * t * k`, then cancel `(q - 1)^d > 0`.
    have hq1_pos : 0 < q - 1 := by dsimp [q]; omega
    have h4km1_le : 4 * k * k - 1 ≤ 4 * k * k := Nat.sub_le _ 1
    have hN_gap : N + (2 * t * k - N) = 2 * t * k := Nat.add_sub_cancel' hNle
    have hcancel_target : (2 ^ E * q ^ N) * (2 ^ E * q ^ N) * ((q - 1) ^ d * (4 * k * k) ^ (2 * t * k - N)) ≤
        ((q + 1) ^ a * (q - 1) ^ m) * ((q + 1) ^ a * (q - 1) ^ m) * ((q - 1) ^ d * (4 * k * k) ^ (2 * t * k - N)) := by
      have hl_assoc : (2 ^ E * q ^ N) * (2 ^ E * q ^ N) * ((q - 1) ^ d * (4 * k * k) ^ (2 * t * k - N)) =
          (2 ^ E * q ^ N) * (2 ^ E * q ^ N) * (q - 1) ^ d * (4 * k * k) ^ (2 * t * k - N) :=
        (Nat.mul_assoc _ _ _).symm
      have hr_assoc : ((q + 1) ^ a * (q - 1) ^ m) * ((q + 1) ^ a * (q - 1) ^ m) *
            ((q - 1) ^ d * (4 * k * k) ^ (2 * t * k - N)) =
          ((q + 1) ^ a * (q - 1) ^ m) * ((q + 1) ^ a * (q - 1) ^ m) * (q - 1) ^ d * (4 * k * k) ^ (2 * t * k - N) :=
        (Nat.mul_assoc _ _ _).symm
      rw [hl_assoc, hr_assoc, hrhs_id]
      -- First notice `(q^N)^2 * (4k^2)^(2tk - N) = (4k^2)^N * (4k^2)^(2tk - N) = (4k^2)^(2tk) = ((4k^2)^k)^(2t)`.
      have hLHS_pow : (2 ^ E * q ^ N) * (2 ^ E * q ^ N) * (q - 1) ^ d * (4 * k * k) ^ (2 * t * k - N) =
          (2 ^ E * 2 ^ E) * (q - 1) ^ d * ((4 * k * k) ^ k) ^ (2 * t) := by
        have hq2N : q ^ N * q ^ N = (4 * k * k) ^ N := by
          rw [← Nat.mul_pow, hq_sq]
        calc (2 ^ E * q ^ N) * (2 ^ E * q ^ N) * (q - 1) ^ d * (4 * k * k) ^ (2 * t * k - N)
            = (2 ^ E * 2 ^ E) * (q - 1) ^ d * ((q ^ N * q ^ N) * (4 * k * k) ^ (2 * t * k - N)) :=
              nat_eq_of_int (by simp only [Int.natCast_mul]; poly_ring_r)
          _ = (2 ^ E * 2 ^ E) * (q - 1) ^ d * (4 * k * k) ^ (2 * t * k) := by
              rw [hq2N, ← Nat.pow_add (a := 4 * k * k), hN_gap]
          _ = (2 ^ E * 2 ^ E) * (q - 1) ^ d * ((4 * k * k) ^ k) ^ (2 * t) := by
              rw [← Nat.pow_mul, Nat.mul_comm k (2 * t)]
      -- And on RHS: `(4k^2 - 1)^N * (4k^2)^(2tk - N) ≥ (4k^2 - 1)^(2tk) = ((4k^2 - 1)^k)^(2t)`.
      have hRHS_ge : ((4 * k * k - 1) ^ k) ^ (2 * t) * (q + 1) ^ d ≤
          (4 * k * k - 1) ^ N * (q + 1) ^ d * (4 * k * k) ^ (2 * t * k - N) := by
        calc ((4 * k * k - 1) ^ k) ^ (2 * t) * (q + 1) ^ d
            = (4 * k * k - 1) ^ (2 * t * k) * (q + 1) ^ d := by rw [← Nat.pow_mul, Nat.mul_comm k (2 * t)]
          _ = (4 * k * k - 1) ^ N * (4 * k * k - 1) ^ (2 * t * k - N) * (q + 1) ^ d := by
              rw [← Nat.pow_add, hN_gap]
          _ ≤ (4 * k * k - 1) ^ N * (4 * k * k) ^ (2 * t * k - N) * (q + 1) ^ d :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h4km1_le _))
          _ = (4 * k * k - 1) ^ N * (q + 1) ^ d * (4 * k * k) ^ (2 * t * k - N) := by
              rw [Nat.mul_right_comm]
      rw [hLHS_pow]
      -- Also split `d = 2*t + (d - 2*t)` since `(q - 1) ≤ (q + 1)`.
      have hd_split : 2 * t + (d - 2 * t) = d := Nat.add_sub_cancel' hd_ge
      have hqm1_le : q - 1 ≤ q + 1 := by omega
      have hstep_clean : (q + 1) ^ (2 * t) * ((q - 1) ^ (2 * t) * ((4 * k * k) ^ k) ^ (2 * t)) ≤
          q ^ (2 * t) * ((q + 1) ^ (2 * t) * ((4 * k * k - 1) ^ k) ^ (2 * t)) := by
        simpa only [Nat.mul_pow, q] using hstep_pow
      have hstep_red : (q - 1) ^ (2 * t) * ((4 * k * k) ^ k) ^ (2 * t) ≤
          q ^ (2 * t) * ((4 * k * k - 1) ^ k) ^ (2 * t) := by
        have hpos : 0 < (q + 1) ^ (2 * t) := Nat.pow_pos (by omega)
        have h' : (q + 1) ^ (2 * t) * ((q - 1) ^ (2 * t) * ((4 * k * k) ^ k) ^ (2 * t)) ≤
            (q + 1) ^ (2 * t) * (q ^ (2 * t) * ((4 * k * k - 1) ^ k) ^ (2 * t)) := by
          simpa only [Nat.mul_left_comm (q ^ (2 * t))] using hstep_clean
        exact Nat.le_of_mul_le_mul_left h' hpos
      refine Nat.le_trans ?_ hRHS_ge
      calc (2 ^ E * 2 ^ E) * (q - 1) ^ d * ((4 * k * k) ^ k) ^ (2 * t)
          = (2 ^ E * 2 ^ E) * ((q - 1) ^ (2 * t) * (q - 1) ^ (d - 2 * t)) * ((4 * k * k) ^ k) ^ (2 * t) := by
            rw [← Nat.pow_add (a := q - 1), hd_split]
        _ = (2 ^ E * 2 ^ E) * ((q - 1) ^ (2 * t) * ((4 * k * k) ^ k) ^ (2 * t)) * (q - 1) ^ (d - 2 * t) :=
            nat_eq_of_int (by simp only [Int.natCast_mul]; poly_ring_r)
        _ ≤ (2 ^ E * 2 ^ E) * (q ^ (2 * t) * ((4 * k * k - 1) ^ k) ^ (2 * t)) * (q - 1) ^ (d - 2 * t) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hstep_red)
        _ = ((2 ^ E * 2 ^ E) * q ^ (2 * t)) * ((4 * k * k - 1) ^ k) ^ (2 * t) * (q - 1) ^ (d - 2 * t) :=
            nat_eq_of_int (by simp only [Int.natCast_mul]; poly_ring_r)
        _ ≤ (q + 1) ^ (2 * t) * ((4 * k * k - 1) ^ k) ^ (2 * t) * (q + 1) ^ (d - 2 * t) :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ hblock) (Nat.pow_le_pow_left hqm1_le _)
        _ = ((4 * k * k - 1) ^ k) ^ (2 * t) * ((q + 1) ^ (2 * t) * (q + 1) ^ (d - 2 * t)) :=
            nat_eq_of_int (by simp only [Int.natCast_mul]; poly_ring_r)
        _ = ((4 * k * k - 1) ^ k) ^ (2 * t) * (q + 1) ^ d := by rw [← Nat.pow_add (a := q + 1), hd_split]
    have hpos_fac : 0 < (q - 1) ^ d * (4 * k * k) ^ (2 * t * k - N) :=
      Nat.mul_pos (Nat.pow_pos hq1_pos) (Nat.pow_pos h4k_pos)
    exact Nat.le_of_mul_le_mul_right hcancel_target hpos_fac
  rcases Nat.lt_or_ge ((q + 1) ^ a * (q - 1) ^ (N - a)) (2 ^ E * q ^ N) with hgt | hle
  · exfalso
    have := Nat.mul_lt_mul_of_lt_of_lt hgt hgt
    omega
  · exact hle

/-- Signed product weight `∏_{i : Fin N} (q + p * sign(v_i) * b_i)` on a Boolean vector `v : Fin N → Bool`,
    used for the constructive Rademacher MGF identity. -/
def rademacherProd : {N : Nat} → Int → Int → (Fin N → Int) → (Fin N → Bool) → Int
  | 0, _, _, _, _ => 1
  | _ + 1, q, p, b, v =>
      rademacherProd q p (fun j => b j.castSucc) (fun j => v j.castSucc) *
        (q + p * bsign (v (Fin.last _)) * b (Fin.last _))

/-- Exact Rademacher MGF expectation identity over `{0,1}^N` (using `SensitivityBounds.cubeSum`):
    `∑_{v ∈ {0,1}^N} ∏_i (q + p * (-1)^{v_i} * b_i) = 2^N * q^N` for any bias vector `b : Fin N → Int`. -/
theorem cubeSum_rademacher_prod_eq_two_pow :
    ∀ {N : Nat} (q p : Int) (b : Fin N → Int),
      cubeSum (fun v : Fin N → Bool => rademacherProd q p b v) = ((2 ^ N : Nat) : Int) * q ^ N
  | 0, q, _, _ => by
      simp [cubeSum, rademacherProd]
  | N + 1, q, p, b => by
      simp only [cubeSum, rademacherProd, bsnoc_castSucc, bsnoc_last]
      have hfactor : ∀ c : Int,
          cubeSum (fun x : Fin N → Bool =>
            rademacherProd q p (fun j => b j.castSucc) x * c) =
          c * cubeSum (fun x : Fin N → Bool =>
            rademacherProd q p (fun j => b j.castSucc) x) := fun c => by
        rw [← cubeSum_mul_left]
        congr 1; funext x; exact Int.mul_comm _ _
      rw [hfactor, hfactor, cubeSum_rademacher_prod_eq_two_pow q p (fun j => b j.castSucc)]
      simp only [bsign, Bool.false_eq_true, ↓reduceIte, Nat.pow_succ, Int.pow_succ]
      push_cast; poly_ring_r

/-- Pointwise nonnegativity of `rademacherProd` whenever `0 ≤ p`, `|b_i| ≤ D`, and `p * D ≤ q`. -/
theorem rademacherProd_nonneg :
    ∀ {N : Nat} {q p D : Int}, 0 ≤ p → p * D ≤ q →
      ∀ (b : Fin N → Int), (∀ i, -D ≤ b i ∧ b i ≤ D) → ∀ (v : Fin N → Bool),
      0 ≤ rademacherProd q p b v
  | 0, _, _, _, _, _, _, _, _ => by show (0 : Int) ≤ 1; decide
  | _ + 1, q, p, D, hp, hD, b, hb, v => by
      simp only [rademacherProd]
      apply Int.mul_nonneg
      · exact rademacherProd_nonneg hp hD (fun j => b j.castSucc)
          (fun j => hb j.castSucc) (fun j => v j.castSucc)
      · have hlast := hb (Fin.last _)
        cases v (Fin.last _)
        · simp only [bsign, Bool.false_eq_true, ↓reduceIte, Int.mul_one]
          have h1 : -(p * D) ≤ p * b (Fin.last _) := by
            have := Int.mul_le_mul_of_nonneg_left hlast.1 hp
            rwa [Int.mul_neg] at this
          omega
        · simp only [bsign, ↓reduceIte]
          have h1 : p * b (Fin.last _) ≤ p * D := Int.mul_le_mul_of_nonneg_left hlast.2 hp
          have h2 : p * -1 * b (Fin.last _) = -(p * b (Fin.last _)) := by poly_ring_r
          omega

/-- Exact count of coordinates where `h` and `f` agree on `Fin N → Bool`. -/
def agreeCountVec {N : Nat} (h v : Fin N → Bool) : Nat :=
  finSum (fun i : Fin N => if h i == v i then 1 else 0)

theorem rademacherProd_eq_agree_pow {N : Nat} (q : Nat) (hq : 1 ≤ q) (h v : Fin N → Bool) :
    rademacherProd (q : Int) 1 (fun i => bsign (h i)) v =
      (((q + 1) ^ agreeCountVec h v * (q - 1) ^ (N - agreeCountVec h v) : Nat) : Int) := by
  induction N with
  | zero =>
      simp [rademacherProd, agreeCountVec, finSum]
  | succ N ih =>
      let prev := agreeCountVec (fun j : Fin N => h j.castSucc) (fun j : Fin N => v j.castSucc)
      have hle : prev ≤ N := by
        dsimp [prev]; unfold agreeCountVec
        calc finSum (fun j : Fin N => if (h j.castSucc == v j.castSucc) then 1 else 0)
            ≤ finSum (fun _ : Fin N => 1) := finSum_nat_le (fun j => by cases h j.castSucc <;> cases v j.castSucc <;> decide)
          _ = N := by rw [finSum_nat_const, Nat.mul_one]
      have hsplit : agreeCountVec h v = prev + (if h (Fin.last N) == v (Fin.last N) then 1 else 0) := rfl
      simp only [rademacherProd]
      rw [ih (fun j => h j.castSucc) (fun j => v j.castSucc), hsplit]
      have hqm1 : ((q - 1 : Nat) : Int) = (q : Int) - 1 := by rw [Int.ofNat_sub hq]; rfl
      cases hh : h (Fin.last N) <;> cases hv : v (Fin.last N)
      · -- false, false -> agree
        have hsub : N + 1 - (prev + 1) = N - prev := by omega
        simp only [beq_self_eq_true, ↓reduceIte, bsign, Bool.false_eq_true, hsub, Nat.pow_succ]
        push_cast; poly_ring_r
      · -- false, true -> disagree
        have hbeq : (false == true) = false := rfl
        have hsub : N + 1 - prev = (N - prev) + 1 := by omega
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, bsign, Nat.add_zero]
        rw [hsub, Nat.pow_succ]
        simp only [Int.natCast_mul, hqm1]
        dsimp only [prev]; poly_ring_r
      · -- true, false -> disagree
        have hbeq : (true == false) = false := rfl
        have hsub : N + 1 - prev = (N - prev) + 1 := by omega
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, bsign, Nat.add_zero]
        rw [hsub, Nat.pow_succ]
        simp only [Int.natCast_mul, hqm1]
        dsimp only [prev]; poly_ring_r
      · -- true, true -> agree
        have hsub : N + 1 - (prev + 1) = N - prev := by omega
        simp only [beq_self_eq_true, ↓reduceIte, bsign, hsub, Nat.pow_succ]
        push_cast; poly_ring_r

/-- Markov bridge between `allBoolVecs N` filter count and `cubeSum` over `Int`. -/
theorem cubeSum_indicator_eq_filter_length :
    ∀ {N : Nat} (P : (Fin N → Bool) → Bool),
      cubeSum (fun v : Fin N → Bool => if P v then (1 : Int) else 0) =
        (((allBoolVecs N).filter P).length : Int)
  | 0, P => by
      simp only [cubeSum, allBoolVecs, List.filter]
      cases h : P (fun i => i.elim0) <;> rfl
  | N + 1, P => by
      -- `allBoolVecs (N+1)` splits on coordinate `0`, while `cubeSum` splits on `Fin.last N`.
      -- Prove via permutation / direct `finSum` bridge? Even simpler: define a matching `bsnoc`
      -- enumeration or prove `cubeSum` equals `listSum (allBoolVecs N)` directly.
      have hlist : ∀ {M : Nat} (F : (Fin M → Bool) → Int),
          cubeSum F = ((allBoolVecs M).map F).foldl (· + ·) 0 := by
        intro M
        induction M with
        | zero =>
            intro F; simp [cubeSum, allBoolVecs]
        | succ M ih =>
            intro F
            -- Reorder coordinates: `bsnoc` on last vs `Fin.cases` on `0`.
            -- First prove `foldl` of `L1 ++ L2` splits as sum of `foldl`s:
            have hfold_acc : ∀ (L : List Int) (acc : Int),
                L.foldl (· + ·) acc = acc + L.foldl (· + ·) 0 := by
              intro L
              induction L with
              | nil => intro acc; simp
              | cons a as iha =>
                  intro acc
                  simp only [List.foldl_cons, Int.zero_add]
                  rw [iha (acc + a), iha a, Int.add_assoc]
            have hfold_app : ∀ (L1 L2 : List Int),
                (L1 ++ L2).foldl (· + ·) 0 = L1.foldl (· + ·) 0 + L2.foldl (· + ·) 0 := by
              intro L1 L2
              rw [List.foldl_append, hfold_acc]
            -- Also prove `cubeSum` splits on coordinate `0` (by induction on `M`):
            have hcube_zero : ∀ {K : Nat} (G : (Fin (K + 1) → Bool) → Int),
                cubeSum G =
                  cubeSum (fun y : Fin K → Bool => G (Fin.cases false y)) +
                  cubeSum (fun y : Fin K → Bool => G (Fin.cases true y)) := by
              intro K
              induction K with
              | zero =>
                  intro G
                  simp only [cubeSum]
                  have hf : bsnoc (fun i : Fin 0 => i.elim0) false = Fin.cases false (fun i : Fin 0 => i.elim0) := by
                    funext k; match k with | ⟨0, _⟩ => rfl | ⟨n+1, hk⟩ => omega
                  have ht : bsnoc (fun i : Fin 0 => i.elim0) true = Fin.cases true (fun i : Fin 0 => i.elim0) := by
                    funext k; match k with | ⟨0, _⟩ => rfl | ⟨n+1, hk⟩ => omega
                  rw [hf, ht]
              | succ K ihK =>
                  intro G
                  conv => lhs; unfold cubeSum
                  rw [ihK (fun x => G (bsnoc x false)), ihK (fun x => G (bsnoc x true))]
                  have hcomm : ∀ (b0 b1 : Bool) (y : Fin K → Bool),
                      bsnoc (Fin.cases b0 y) b1 = Fin.cases b0 (bsnoc y b1) := by
                    intro b0 b1 y; funext k
                    refine Fin.cases ?_ (fun j => ?_) k
                    · simp [bsnoc]
                    · simp only [Fin.cases_succ, bsnoc, Fin.val_succ]
                      by_cases hj : j.val < K
                      · have h1 : j.val + 1 < K + 1 := by omega
                        simp [hj, h1]
                      · have h1 : ¬ (j.val + 1 < K + 1) := by omega
                        simp [hj, h1]
                  simp only [hcomm]
                  conv => rhs; unfold cubeSum
                  poly_ring_r
            rw [hcube_zero F, ih (fun y => F (Fin.cases false y)), ih (fun y => F (Fin.cases true y))]
            simp only [allBoolVecs, List.map_append, List.map_map]
            rw [hfold_app]
            rfl
      have hfold_ind : ∀ {α : Type} (L : List α) (Q : α → Bool),
          (L.map (fun x => if Q x then (1 : Int) else 0)).foldl (· + ·) 0 = ((L.filter Q).length : Int) := by
        intro α L Q
        have hfold_acc : ∀ (L' : List Int) (acc : Int),
            L'.foldl (· + ·) acc = acc + L'.foldl (· + ·) 0 := by
          intro L'; induction L' with
          | nil => intro acc; simp
          | cons a as iha =>
              intro acc; simp only [List.foldl_cons, Int.zero_add]
              rw [iha (acc + a), iha a, Int.add_assoc]
        induction L with
        | nil => rfl
        | cons a as iha =>
            simp only [List.map_cons, List.foldl_cons, Int.zero_add, List.filter]
            rw [hfold_acc, iha]
            cases Q a <;> simp <;> omega
      rw [hlist, hfold_ind]

/-- Pointwise Markov bound on `cubeSum`: if `0 ≤ F v` everywhere and `M ≤ F v` whenever `P v = true`,
    then `M * (filter count) ≤ cubeSum F`. -/
theorem cubeSum_markov_int {N : Nat} (F : (Fin N → Bool) → Int) (P : (Fin N → Bool) → Bool)
    (M : Int) (hnn : ∀ v, 0 ≤ F v) (hM : ∀ v, P v = true → M ≤ F v) :
    M * (((allBoolVecs N).filter P).length : Int) ≤ cubeSum F := by
  have hpt : ∀ v : Fin N → Bool, M * (if P v then (1 : Int) else 0) ≤ F v := by
    intro v
    cases hp : P v
    · simp [Int.mul_zero]; exact hnn v
    · simp [Int.mul_one]; exact hM v hp
  have hmono : ∀ {K : Nat} (A B : (Fin K → Bool) → Int),
      (∀ v, A v ≤ B v) → cubeSum A ≤ cubeSum B := by
    intro K
    induction K with
    | zero => intro A B h; exact h _
    | succ K ih =>
        intro A B h
        simp only [cubeSum]
        exact Int.add_le_add (ih _ _ (fun x => h _)) (ih _ _ (fun x => h _))
  calc M * (((allBoolVecs N).filter P).length : Int)
      = M * cubeSum (fun v => if P v then (1 : Int) else 0) := by rw [cubeSum_indicator_eq_filter_length]
    _ = cubeSum (fun v => M * (if P v then (1 : Int) else 0)) := (cubeSum_mul_left M _).symm
    _ ≤ cubeSum F := hmono _ _ hpt

/-- **`boolean_hypothesis_approx_count_bound`** (Constructive Exponential Chernoff–Hoeffding Tail):
    Over ALL `2 ^ N` Boolean vectors `v ∈ allBoolVecs N` (for truth tables, `N = 2^n`), for any
    fixed Boolean hypothesis `h : Fin N → Bool` and any advantage count `t ≥ 1` with `k := N / (2 * t) + 1`,
    the number of vectors `v` agreeing with `h` on at least `N/2 + t` positions (`N + 2*t ≤ 2 * agreeCountVec h v`)
    satisfies the exact `Nat` exponential bound (`0` `Real.exp`, `0` `Classical.choice`):
    **`((allBoolVecs N).filter (fun v => decide (N + 2 * t ≤ 2 * agreeCountVec h v))).length * 2 ^ (t / (2 * k)) ≤ 2 ^ N`**.
    For `N = 2^n` and `t = γ * 2^n`, `t / (2 * k) = Ω(γ^2 * 2^n)`, matching `AGG+21` Eq. (5). -/
theorem boolean_hypothesis_approx_count_bound (N t : Nat) (ht : 1 ≤ t) (h : Fin N → Bool) :
    let k := N / (2 * t) + 1
    ((allBoolVecs N).filter (fun v => decide (N + 2 * t ≤ 2 * agreeCountVec h v))).length *
      2 ^ (t / (2 * k)) ≤ 2 ^ N := by
  dsimp only
  let k := N / (2 * t) + 1
  have hk : 1 ≤ k := Nat.succ_pos _
  have hNle : N ≤ 2 * t * k := by
    have hlt := (Nat.div_lt_iff_lt_mul (by omega : 0 < 2 * t)).mp (Nat.lt_succ_self (N / (2 * t)))
    rw [Nat.mul_comm] at hlt; exact Nat.le_of_lt hlt
  let q := 2 * k
  let F : (Fin N → Bool) → Int := fun v => rademacherProd (q : Int) 1 (fun i => bsign (h i)) v
  have hF_nn : ∀ v, 0 ≤ F v := fun v =>
    rademacherProd_nonneg (D := 1) (by decide) (by dsimp [q]; omega) (fun i => bsign (h i))
      (fun i => by cases h i <;> decide) v
  have hF_M : ∀ v, decide (N + 2 * t ≤ 2 * agreeCountVec h v) = true →
      ((2 ^ (t / (2 * k)) * q ^ N : Nat) : Int) ≤ F v := by
    intro v hv
    have hge : N + 2 * t ≤ 2 * agreeCountVec h v := of_decide_eq_true hv
    have hle : agreeCountVec h v ≤ N := by
      unfold agreeCountVec
      calc finSum (fun i : Fin N => if (h i == v i) then 1 else 0)
          ≤ finSum (fun _ : Fin N => 1) := finSum_nat_le (fun i => by cases h i <;> cases v i <;> decide)
        _ = N := by rw [finSum_nat_const, Nat.mul_one]
    dsimp [F]
    rw [rademacherProd_eq_agree_pow q (by dsimp [q]; omega) h v]
    exact Int.ofNat_le.mpr (mgf_discrete_weight_ge_two_pow N t k (agreeCountVec h v) hk hNle hle hge)
  have hmarkov := cubeSum_markov_int F (fun v => decide (N + 2 * t ≤ 2 * agreeCountVec h v))
    ((2 ^ (t / (2 * k)) * q ^ N : Nat) : Int) hF_nn hF_M
  have hsum : cubeSum F = ((2 ^ N : Nat) : Int) * (q : Int) ^ N :=
    cubeSum_rademacher_prod_eq_two_pow (q : Int) 1 (fun i => bsign (h i))
  rw [hsum] at hmarkov
  have hnat : (2 ^ (t / (2 * k)) * q ^ N) *
      ((allBoolVecs N).filter (fun v => decide (N + 2 * t ≤ 2 * agreeCountVec h v))).length ≤
      2 ^ N * q ^ N := by
    apply Int.ofNat_le.mp
    rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_pow]
    exact hmarkov
  have hqN_pos : 0 < q ^ N := Nat.pow_pos (by dsimp [q]; omega)
  have hreord : ((allBoolVecs N).filter (fun v => decide (N + 2 * t ≤ 2 * agreeCountVec h v))).length *
      2 ^ (t / (2 * k)) * q ^ N ≤ 2 ^ N * q ^ N := by
    simpa only [Nat.mul_assoc, Nat.mul_comm (2 ^ (t / (2 * k))), Nat.mul_left_comm] using hnat
  exact Nat.le_of_mul_le_mul_right hreord hqN_pos

/-- Exact `2^d`-term AM-GM inequality in pure `Nat` arithmetic (`0` `Classical.choice`):
    `(2^d)^(2^d) * ∏_{i : Fin (2^d)} a_i ≤ (∑_{i : Fin (2^d)} a_i)^(2^d)`.
    Powers the dyadic-valued quantum hypothesis extension of the MGF tail bound. -/
def finProdNat : {N : Nat} → (Fin N → Nat) → Nat
  | 0, _ => 1
  | _ + 1, f => finProdNat (fun i => f i.castSucc) * f (Fin.last _)

theorem finProdNat_split {m n : Nat} (f : Fin (m + n) → Nat) :
    finProdNat f = finProdNat (fun i : Fin m => f (Fin.castAdd n i)) *
      finProdNat (fun j : Fin n => f (Fin.natAdd m j)) := by
  induction n with
  | zero => simp [finProdNat]
  | succ n ih =>
      show finProdNat (fun i : Fin (m + n) => f i.castSucc) * f (Fin.last (m + n)) = _
      rw [ih (fun i => f i.castSucc)]
      simp only [finProdNat, Nat.mul_assoc]
      rfl

private theorem finProdNat_cast {m n : Nat} (h : m = n) (a : Fin m → Nat) :
    finProdNat a = finProdNat (fun i : Fin n => a ⟨i.val, h ▸ i.isLt⟩) := by
  subst h; rfl

private theorem finSumNat_cast {m n : Nat} (h : m = n) (a : Fin m → Nat) :
    finSum a = finSum (fun i : Fin n => a ⟨i.val, h ▸ i.isLt⟩) := by
  subst h; rfl

theorem dyadic_amgm_nat :
    ∀ (d : Nat) (a : Fin (2 ^ d) → Nat),
      (2 ^ d) ^ (2 ^ d) * finProdNat a ≤ (finSum a) ^ (2 ^ d)
  | 0, a => by
      have h1 : finProdNat a = a 0 := by show 1 * a 0 = a 0; exact Nat.one_mul _
      have h2 : finSum a = a 0 := by show 0 + a 0 = a 0; exact Nat.zero_add _
      simp [h1, h2]
  | d + 1, a => by
      have hcast : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ, Nat.mul_two]
      let a' : Fin (2 ^ d + 2 ^ d) → Nat := fun i => a ⟨i.val, hcast.symm ▸ i.isLt⟩
      have hprod_eq : finProdNat a = finProdNat a' := finProdNat_cast hcast a
      have hsum_eq : finSum a = finSum a' := finSumNat_cast hcast a
      rw [hprod_eq, hsum_eq, finProdNat_split, finSum_nat_split]
      let Lv : Fin (2 ^ d) → Nat := fun i => a' (Fin.castAdd (2 ^ d) i)
      let Rv : Fin (2 ^ d) → Nat := fun j => a' (Fin.natAdd (2 ^ d) j)
      have ihL := dyadic_amgm_nat d Lv
      have ihR := dyadic_amgm_nat d Rv
      have h4xy : 4 * (finSum Lv * finSum Rv) ≤ (finSum Lv + finSum Rv) ^ 2 := by
        let sL : Nat := finSum Lv
        let sR : Nat := finSum Rv
        change 4 * (sL * sR) ≤ (sL + sR) ^ 2
        rw [Nat.pow_two]
        have hInt : (4 : Int) * ((sL : Int) * (sR : Int)) ≤
            ((sL : Int) + (sR : Int)) * ((sL : Int) + (sR : Int)) := by
          have hdiff : ((sL : Int) + (sR : Int)) * ((sL : Int) + (sR : Int)) -
              4 * ((sL : Int) * (sR : Int)) =
              ((sL : Int) - (sR : Int)) * ((sL : Int) - (sR : Int)) := by poly_ring_r
          have hnn : (0 : Int) ≤ ((sL : Int) - (sR : Int)) * ((sL : Int) - (sR : Int)) := by
            rcases Int.le_total (sL : Int) (sR : Int) with h | h
            · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
            · exact Int.mul_nonneg (by omega) (by omega)
          omega
        exact Int.ofNat_le.mp (by rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_add]; exact hInt)
      have hpow4 := Nat.pow_le_pow_left h4xy (2 ^ d)
      have hmul := Nat.mul_le_mul ihL ihR
      have hLHS : (2 ^ (d + 1)) ^ (2 ^ (d + 1)) * (finProdNat Lv * finProdNat Rv) =
          4 ^ (2 ^ d) * (((2 ^ d) ^ (2 ^ d) * finProdNat Lv) * ((2 ^ d) ^ (2 ^ d) * finProdNat Rv)) := by
        have hpow_lhs : (2 ^ (d + 1)) ^ (2 ^ (d + 1)) = 4 ^ (2 ^ d) * ((2 ^ d) ^ (2 ^ d) * (2 ^ d) ^ (2 ^ d)) := by
          rw [show 2 ^ (d + 1) = 2 * 2 ^ d by rw [Nat.pow_succ, Nat.mul_comm]]
          rw [Nat.mul_pow]
          have h1 : 2 ^ (2 * 2 ^ d) = 4 ^ (2 ^ d) := by rw [Nat.pow_mul]
          have h2 : (2 ^ d) ^ (2 * 2 ^ d) = (2 ^ d) ^ (2 ^ d) * (2 ^ d) ^ (2 ^ d) := by
            rw [Nat.two_mul, Nat.pow_add]
          rw [h1, h2]
        rw [hpow_lhs]
        exact nat_eq_of_int (by simp only [Int.natCast_mul]; poly_ring_r)
      rw [hLHS]
      calc 4 ^ (2 ^ d) * (((2 ^ d) ^ (2 ^ d) * finProdNat Lv) * ((2 ^ d) ^ (2 ^ d) * finProdNat Rv))
          ≤ 4 ^ (2 ^ d) * ((finSum Lv) ^ (2 ^ d) * (finSum Rv) ^ (2 ^ d)) := Nat.mul_le_mul_left _ hmul
        _ = (4 * (finSum Lv * finSum Rv)) ^ (2 ^ d) := by rw [Nat.mul_pow, Nat.mul_pow]
        _ ≤ ((finSum Lv + finSum Rv) ^ 2) ^ (2 ^ d) := hpow4
        _ = (finSum Lv + finSum Rv) ^ (2 ^ (d + 1)) := by
            rw [← Nat.pow_mul, Nat.pow_succ, Nat.mul_comm]

/-- Single-coordinate dyadic-precision concavity lower bound (via `dyadic_amgm_nat`):
    for `D = 2^d`, `0 ≤ m + D ≤ 2*D` (`-D ≤ m ≤ D`), and `q ≥ 1`:
    `(D * (q + 1))^(D + m) * (D * (q - 1))^(D - m) ≤ (q * D + m)^(2 * D)`. -/
theorem dyadic_amgm_two_val (d q : Nat) (hq : 1 ≤ q) (r : Nat) (hr : r ≤ 2 ^ (d + 1)) :
    (2 ^ d) ^ (2 ^ (d + 1)) * ((q + 1) ^ r * (q - 1) ^ (2 ^ (d + 1) - r)) ≤
      (q * 2 ^ d + r - 2 ^ d) ^ (2 ^ (d + 1)) := by
  let M := 2 ^ (d + 1)
  have hM : M = 2 * 2 ^ d := by dsimp [M]; rw [Nat.pow_succ, Nat.mul_comm]
  let a : Fin M → Nat := fun i => if i.val < r then q + 1 else q - 1
  have hprod : finProdNat a = (q + 1) ^ r * (q - 1) ^ (M - r) := by
    have hgen : ∀ (K s : Nat), s ≤ K →
        finProdNat (fun i : Fin K => if i.val < s then q + 1 else q - 1) =
          (q + 1) ^ s * (q - 1) ^ (K - s) := by
      intro K
      induction K with
      | zero => intro s hs; have := Nat.le_zero.mp hs; subst this; simp [finProdNat]
      | succ K ih =>
          intro s hs
          simp only [finProdNat, Fin.val_castSucc, Fin.val_last]
          by_cases hlt : K < s
          · have hsK : s = K + 1 := by omega
            subst hsK
            have hcongr : (fun i : Fin K => if i.val < K + 1 then q + 1 else q - 1) =
                (fun i : Fin K => if i.val < K then q + 1 else q - 1) := by
              funext i; simp [i.isLt, Nat.lt_succ_of_lt i.isLt]
            rw [hcongr, ih K (Nat.le_refl K)]
            simp [Nat.sub_self, Nat.pow_succ]
          · have hsK : s ≤ K := by omega
            rw [ih s hsK, ite_eq_right hlt, show K + 1 - s = (K - s) + 1 by omega, Nat.pow_succ, Nat.mul_assoc]
    exact hgen M r hr
  have hsum : finSum a = 2 * (q * 2 ^ d + r - 2 ^ d) := by
    have hgen : ∀ (K s : Nat), s ≤ K →
        finSum (fun i : Fin K => if i.val < s then q + 1 else q - 1) =
          s * (q + 1) + (K - s) * (q - 1) := by
      intro K
      induction K with
      | zero => intro s hs; have := Nat.le_zero.mp hs; subst this; simp [finSum]
      | succ K ih =>
          intro s hs
          simp only [finSum, Fin.val_castSucc, Fin.val_last]
          by_cases hlt : K < s
          · have hsK : s = K + 1 := by omega
            subst hsK
            have hcongr : (fun i : Fin K => if i.val < K + 1 then q + 1 else q - 1) =
                (fun i : Fin K => if i.val < K then q + 1 else q - 1) := by
              funext i; simp [i.isLt, Nat.lt_succ_of_lt i.isLt]
            rw [hcongr, ih K (Nat.le_refl K), ite_eq_left (Nat.lt_succ_self K)]
            simp [Nat.sub_self, Nat.succ_mul]
          · have hsK : s ≤ K := by omega
            rw [ih s hsK, ite_eq_right hlt, show K + 1 - s = (K - s) + 1 by omega, Nat.succ_mul, Nat.add_assoc]
    rw [hgen M r hr]
    have hInt : ((r * (q + 1) + (M - r) * (q - 1) : Nat) : Int) =
        ((2 * (q * 2 ^ d + r - 2 ^ d) : Nat) : Int) := by
      have hge1 : 2 ^ d ≤ q * 2 ^ d + r := by
        have : 1 * 2 ^ d ≤ q * 2 ^ d := Nat.mul_le_mul_right _ hq
        omega
      rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul, Int.ofNat_sub hr, Int.ofNat_sub hq,
          Int.natCast_mul, Int.ofNat_sub hge1, show (2 ^ (d + 1) : Nat) = 2 * 2 ^ d from hM]
      push_cast; poly_ring_r
    exact Int.ofNat.inj hInt
  have hamgm := dyadic_amgm_nat (d + 1) a
  rw [hprod, hsum] at hamgm
  have hpow2 : (2 ^ (d + 1)) ^ M = 2 ^ M * (2 ^ d) ^ M := by
    rw [show 2 ^ (d + 1) = 2 * 2 ^ d by rw [Nat.pow_succ, Nat.mul_comm], Nat.mul_pow]
  have hrhs2 : (2 * (q * 2 ^ d + r - 2 ^ d)) ^ M = 2 ^ M * (q * 2 ^ d + r - 2 ^ d) ^ M :=
    Nat.mul_pow 2 _ M
  rw [hpow2, hrhs2, Nat.mul_assoc] at hamgm
  exact Nat.le_of_mul_le_mul_left hamgm (Nat.two_pow_pos M)

/-- **`quantum_hypothesis_approx_count_bound`** (`AGG+21` Theorem 3.1 Density Engine for Dyadic
    Quantum Hypotheses):
    For any fixed quantum/probabilistic hypothesis with dyadic acceptance probabilities
    `Pr[U(x) = 1] = num_x / 2^d` (`0 ≤ num_x ≤ 2^d`, centered bias `b_x = 2 * num_x - 2^d ∈ [-2^d, 2^d]`),
    over all `2^N` Boolean vectors `v ∈ allBoolVecs N`, the count of vectors where the centered
    quantum agreement `∑_i bsign(v_i) * b_i ≥ 2 * t * 2^d` (`t ≥ 1`, `k = N / (2 * t) + 1`) obeys
    the EXACT same `2^{-Ω(t^2 / N)}` exponential tail bound:
    `count * 2 ^ (t / (2 * k)) ≤ 2 ^ N`. -/
theorem quantum_hypothesis_approx_count_bound (N d t : Nat) (ht : 1 ≤ t)
    (num : Fin N → Nat) (hnum : ∀ i, num i ≤ 2 ^ d) :
    let D := 2 ^ d
    let bias : Fin N → Int := fun i => 2 * (num i : Int) - (D : Int)
    let k := N / (2 * t) + 1
    let goodP : (Fin N → Bool) → Bool := fun v =>
      decide ((2 * t * D : Int) ≤ finSum (fun i : Fin N => bsign (v i) * bias i))
    ((allBoolVecs N).filter goodP).length * 2 ^ (t / (2 * k)) ≤ 2 ^ N := by
  dsimp only
  let D := 2 ^ d
  let bias : Fin N → Int := fun i => 2 * (num i : Int) - (D : Int)
  let k := N / (2 * t) + 1
  have hk : 1 ≤ k := Nat.succ_pos _
  let q := 2 * k
  have hq1 : 1 ≤ q := by dsimp [q]; omega
  have hNle : N ≤ 2 * t * k := by
    have hlt := (Nat.div_lt_iff_lt_mul (by omega : 0 < 2 * t)).mp (Nat.lt_succ_self (N / (2 * t)))
    rw [Nat.mul_comm] at hlt; exact Nat.le_of_lt hlt
  let F : (Fin N → Bool) → Int := fun v => rademacherProd ((q * D : Nat) : Int) 1 bias v
  have hbias_bd : ∀ i : Fin N, -(D : Int) ≤ bias i ∧ bias i ≤ (D : Int) := by
    intro i; have hi : (num i : Int) ≤ (D : Int) := Int.ofNat_le.mpr (hnum i); dsimp [bias]
    exact ⟨by omega, by omega⟩
  have hF_nn : ∀ v, 0 ≤ F v := fun v =>
    rademacherProd_nonneg (D := (D : Int)) (by decide) (by
      have h1 := Int.ofNat_le.mpr (Nat.mul_le_mul_right D hq1)
      rw [Nat.one_mul] at h1; rw [Int.one_mul]; exact h1) bias hbias_bd v
  -- For every `v` satisfying `goodP`, prove `(2^(t/(2k)) * (q*D)^N) ≤ F v` by raising to power `2 * D`
  -- using `dyadic_amgm_two_val` coordinatewise and `mgf_discrete_weight_ge_two_pow` at the end.
  have hF_M : ∀ v : Fin N → Bool,
      decide ((2 * t * D : Int) ≤ finSum (fun i : Fin N => bsign (v i) * bias i)) = true →
      ((2 ^ (t / (2 * k)) * (q * D) ^ N : Nat) : Int) ≤ F v := by
    intro v hv
    have hsum_ge : (2 * t * D : Int) ≤ finSum (fun i : Fin N => bsign (v i) * bias i) :=
      of_decide_eq_true hv
    -- Define `r_i := D + bsign(v_i) * bias_i ∈ [0, 2*D]` as a `Nat`, so `∑ r_i = N * D + ∑ bsign * bias`.
    let rNat : Fin N → Nat := fun i =>
      if v i then 2 * D - 2 * num i else 2 * num i
    have hr_le : ∀ i : Fin N, rNat i ≤ 2 ^ (d + 1) := by
      intro i; have hi := hnum i
      dsimp [rNat, D]; rw [Nat.pow_succ, Nat.mul_comm]
      cases v i <;> simp <;> omega
    have hr_int : ∀ i : Fin N, (rNat i : Int) = (D : Int) + bsign (v i) * bias i := by
      intro i; have hi := hnum i
      dsimp [rNat, bias, D]
      cases v i
      · simp [bsign]; omega
      · simp only [↓reduceIte, bsign, Int.neg_mul, Int.one_mul]
        rw [Int.ofNat_sub (by omega : 2 * num i ≤ 2 * 2 ^ d)]
        push_cast; omega
    -- Prove `(D^(2D))^N * ((q+1)^(∑ r_i) * (q-1)^(2*D*N - ∑ r_i)) ≤ (F v)^(2*D)` by induction on `N`:
    have hpow_amgm : ∀ {K : Nat} (numK : Fin K → Nat) (hnumK : ∀ i, numK i ≤ D) (vK : Fin K → Bool),
        let biasK : Fin K → Int := fun i => 2 * (numK i : Int) - (D : Int)
        let rK : Fin K → Nat := fun i => if vK i then 2 * D - 2 * numK i else 2 * numK i
        let Rsum := finSum rK
        Rsum ≤ 2 * D * K ∧
        (((D ^ (2 * D)) ^ K * ((q + 1) ^ Rsum * (q - 1) ^ (2 * D * K - Rsum)) : Nat) : Int) ≤
          (rademacherProd ((q * D : Nat) : Int) 1 biasK vK) ^ (2 * D) := by
      intro K
      induction K with
      | zero =>
          intro _ _ _
          refine ⟨Nat.le_refl 0, ?_⟩
          change (((D ^ (2 * D)) ^ 0 * ((q + 1) ^ 0 * (q - 1) ^ (2 * D * 0 - 0)) : Nat) : Int) ≤ (1 : Int) ^ (2 * D)
          rw [Nat.mul_zero, Nat.sub_zero, Nat.pow_zero, Nat.pow_zero, Nat.pow_zero, Nat.mul_one, Int.one_pow]
          exact Int.le_refl 1
      | succ K ih =>
          intro numK hnumK vK
          dsimp only
          have ihK := ih (fun j => numK j.castSucc) (fun j => hnumK j.castSucc) (fun j => vK j.castSucc)
          dsimp only at ihK
          let prevR := finSum (fun j : Fin K => if vK j.castSucc then 2 * D - 2 * numK j.castSucc else 2 * numK j.castSucc)
          let rLast := if vK (Fin.last K) then 2 * D - 2 * numK (Fin.last K) else 2 * numK (Fin.last K)
          have hrLast_le : rLast ≤ 2 * D := by
            have := hnumK (Fin.last K); dsimp [rLast]; cases vK (Fin.last K) <;> simp <;> omega
          have hRsplit : finSum (fun i : Fin (K + 1) => if vK i then 2 * D - 2 * numK i else 2 * numK i) =
              prevR + rLast := rfl
          have hRle : finSum (fun i : Fin (K + 1) => if vK i then 2 * D - 2 * numK i else 2 * numK i) ≤
              2 * D * (K + 1) := by
            have := ihK.1; rw [hRsplit, Nat.mul_succ]; omega
          refine ⟨hRle, ?_⟩
          have hcoord_nat := dyadic_amgm_two_val d q hq1 rLast (by
            rwa [Nat.pow_succ, Nat.mul_comm])
          have h2D : 2 ^ (d + 1) = 2 * D := by dsimp [D]; rw [Nat.pow_succ, Nat.mul_comm]
          rw [h2D] at hcoord_nat
          have hfactor_eq : ((q * D + rLast - D : Nat) : Int) =
              ((q * D : Nat) : Int) + 1 * bsign (vK (Fin.last K)) *
                (2 * (numK (Fin.last K) : Int) - (D : Int)) := by
            have hgeD : D ≤ q * D + rLast := by
              have : 1 * D ≤ q * D := Nat.mul_le_mul_right D hq1; omega
            rw [Int.ofNat_sub hgeD, Int.natCast_add, Int.one_mul]
            have hl := hnumK (Fin.last K)
            dsimp [rLast]
            cases vK (Fin.last K)
            · simp [bsign]; omega
            · simp only [↓reduceIte, bsign, Int.neg_mul, Int.one_mul]
              rw [Int.ofNat_sub (by omega : 2 * numK (Fin.last K) ≤ 2 * D)]
              push_cast; omega
          have hcoord_int : ((D ^ (2 * D) * ((q + 1) ^ rLast * (q - 1) ^ (2 * D - rLast)) : Nat) : Int) ≤
              (((q * D : Nat) : Int) + 1 * bsign (vK (Fin.last K)) *
                (2 * (numK (Fin.last K) : Int) - (D : Int))) ^ (2 * D) := by
            rw [← hfactor_eq]
            exact Int.ofNat_le.mpr (by simpa only [Nat.mul_assoc] using hcoord_nat)
          have hnn1 : (0 : Int) ≤ (((D ^ (2 * D)) ^ K * ((q + 1) ^ prevR * (q - 1) ^ (2 * D * K - prevR)) : Nat) : Int) :=
            Int.natCast_nonneg _
          have hnn2 : (0 : Int) ≤ ((D ^ (2 * D) * ((q + 1) ^ rLast * (q - 1) ^ (2 * D - rLast)) : Nat) : Int) :=
            Int.natCast_nonneg _
          have hprod_le := Int.mul_le_mul ihK.2 hcoord_int hnn2
            (Int.le_trans hnn1 ihK.2)
          simp only [rademacherProd]
          rw [Int.mul_pow]
          have hsub_eq : 2 * D * (K + 1) - (prevR + rLast) =
              (2 * D * K - prevR) + (2 * D - rLast) := by
            have := ihK.1; rw [Nat.mul_succ]; omega
          have hnat_eq : (D ^ (2 * D)) ^ (K + 1) * ((q + 1) ^ (prevR + rLast) * (q - 1) ^ (2 * D * (K + 1) - (prevR + rLast))) =
              ((D ^ (2 * D)) ^ K * ((q + 1) ^ prevR * (q - 1) ^ (2 * D * K - prevR))) *
              (D ^ (2 * D) * ((q + 1) ^ rLast * (q - 1) ^ (2 * D - rLast))) := by
            rw [hsub_eq, Nat.pow_succ, Nat.pow_add, Nat.pow_add]
            exact nat_eq_of_int (by simp only [Int.natCast_mul]; poly_ring_r)
          rw [hRsplit, hnat_eq, Int.natCast_mul]
          exact hprod_le
    obtain ⟨hRle, hRpow⟩ := hpow_amgm num hnum v
    let Rsum := finSum rNat
    have hRsum_int : (Rsum : Int) = (N * D : Nat) + finSum (fun i : Fin N => bsign (v i) * bias i) := by
      have hgen : ∀ {K : Nat} (f : Fin K → Nat) (g : Fin K → Int),
          (∀ i, (f i : Int) = (D : Int) + g i) →
          ((finSum f : Nat) : Int) = (K * D : Nat) + finSum g := by
        intro K
        induction K with
        | zero => intro _ _ _; simp [finSum]
        | succ K ih =>
            intro f g hfg
            show ((finSum (fun i : Fin K => f i.castSucc) + f (Fin.last K) : Nat) : Int) = _
            rw [Int.natCast_add, ih _ _ (fun i => hfg i.castSucc), hfg (Fin.last K)]
            show ((K * D : Nat) : Int) + finSum (fun i : Fin K => g i.castSucc) + ((D : Int) + g (Fin.last K)) =
              (((K + 1) * D : Nat) : Int) + (finSum (fun i : Fin K => g i.castSucc) + g (Fin.last K))
            rw [Nat.succ_mul]; push_cast; poly_ring_r
      exact hgen rNat (fun i => bsign (v i) * bias i) hr_int
    -- Now apply `mgf_discrete_weight_ge_two_pow` at length `N' = 2 * D * N`, advantage `t' = 2 * D * t`, `k = k`.
    have hRge : 2 * D * N + 2 * (2 * D * t) ≤ 2 * Rsum := by
      apply Int.ofNat_le.mp
      have h1 : (2 * (N * D : Int) + 2 * (2 * t * D : Int)) ≤ 2 * (Rsum : Int) := by
        rw [hRsum_int]; push_cast; omega
      have hL : ((2 * D * N + 2 * (2 * D * t) : Nat) : Int) = 2 * ((N : Int) * (D : Int)) + 2 * (2 * (t : Int) * (D : Int)) := by
        push_cast; poly_ring_r
      rw [hL, Int.natCast_mul]; exact h1
    have hN'le : 2 * D * N ≤ 2 * (2 * D * t) * k := by
      calc 2 * D * N ≤ 2 * D * (2 * t * k) := Nat.mul_le_mul_left (2 * D) hNle
        _ = 2 * (2 * D * t) * k := nat_eq_of_int (by simp only [Int.natCast_mul]; poly_ring_r)
    have hmgf := mgf_discrete_weight_ge_two_pow (2 * D * N) (2 * D * t) k Rsum hk hN'le hRle hRge
    have hE_le : 2 * D * (t / (2 * k)) ≤ (2 * D * t) / (2 * k) := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < 2 * k)]
      calc 2 * D * (t / (2 * k)) * (2 * k) = 2 * D * ((t / (2 * k)) * (2 * k)) := by rw [Nat.mul_assoc]
        _ ≤ 2 * D * t := Nat.mul_le_mul_left (2 * D) (by rw [Nat.mul_comm]; exact Nat.mul_div_le t (2 * k))
    have hmgf2 : (2 ^ (t / (2 * k)) * (q * D) ^ N) ^ (2 * D) ≤
        (D ^ (2 * D)) ^ N * ((q + 1) ^ Rsum * (q - 1) ^ (2 * D * N - Rsum)) := by
      have hpow_rearr : (2 ^ (t / (2 * k)) * (q * D) ^ N) ^ (2 * D) =
          (D ^ (2 * D)) ^ N * (2 ^ (2 * D * (t / (2 * k))) * q ^ (2 * D * N)) := by
        have h1 : (2 ^ (t / (2 * k)) * (q * D) ^ N) ^ (2 * D) =
            (2 ^ (t / (2 * k))) ^ (2 * D) * ((q ^ N) ^ (2 * D) * (D ^ N) ^ (2 * D)) := by
          rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow]
        have h2 : (2 ^ (t / (2 * k))) ^ (2 * D) = 2 ^ (2 * D * (t / (2 * k))) := by
          rw [← Nat.pow_mul, Nat.mul_comm]
        have h3 : (q ^ N) ^ (2 * D) = q ^ (2 * D * N) := by
          rw [← Nat.pow_mul, Nat.mul_comm]
        have h4 : (D ^ N) ^ (2 * D) = (D ^ (2 * D)) ^ N := by
          calc (D ^ N) ^ (2 * D) = D ^ (N * (2 * D)) := (Nat.pow_mul D N (2 * D)).symm
            _ = D ^ ((2 * D) * N) := by rw [Nat.mul_comm]
            _ = (D ^ (2 * D)) ^ N := Nat.pow_mul D (2 * D) N
        rw [h1, h2, h3, h4]
        exact nat_eq_of_int (by simp only [Int.natCast_mul]; poly_ring_r)
      calc (2 ^ (t / (2 * k)) * (q * D) ^ N) ^ (2 * D)
          = (D ^ (2 * D)) ^ N * (2 ^ (2 * D * (t / (2 * k))) * q ^ (2 * D * N)) := hpow_rearr
        _ ≤ (D ^ (2 * D)) ^ N * (2 ^ ((2 * D * t) / (2 * k)) * q ^ (2 * D * N)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hE_le))
        _ ≤ (D ^ (2 * D)) ^ N * ((q + 1) ^ Rsum * (q - 1) ^ (2 * D * N - Rsum)) :=
            Nat.mul_le_mul_left _ hmgf
    have hpow_final : (((2 ^ (t / (2 * k)) * (q * D) ^ N : Nat) : Int)) ^ (2 * D) ≤ (F v) ^ (2 * D) := by
      refine Int.le_trans ?_ hRpow
      have := Int.ofNat_le.mpr hmgf2
      simpa only [Int.natCast_pow, Int.natCast_mul] using this
    -- Since both sides are nonnegative and `2 * D ≥ 2 > 0`, `a^(2D) ≤ b^(2D)` implies `a ≤ b`.
    have hFnn : 0 ≤ F v := hF_nn v
    rcases Int.le_total ((2 ^ (t / (2 * k)) * (q * D) ^ N : Nat) : Int) (F v) with hle | hge
    · exact hle
    · by_cases heq : F v = ((2 ^ (t / (2 * k)) * (q * D) ^ N : Nat) : Int)
      · rw [heq]; exact Int.le_refl _
      · exfalso
        have hgt : F v < ((2 ^ (t / (2 * k)) * (q * D) ^ N : Nat) : Int) := by omega
        have hpow_lt : ∀ (m : Nat) (x y : Int), 0 ≤ x → x < y → 1 ≤ m → x ^ m < y ^ m := by
          intro m
          induction m with
          | zero => intro _ _ _ _ hm; omega
          | succ m ihm =>
              intro x y hx hxy _
              cases m with
              | zero => rw [Int.pow_one, Int.pow_one]; exact hxy
              | succ m' =>
                  have ih := ihm x y hx hxy (Nat.succ_pos m')
                  have hxm : 0 ≤ x ^ (m' + 1) := Int.pow_nonneg hx
                  have hy : 0 < y := by omega
                  rw [Int.pow_succ x (m' + 1), Int.pow_succ y (m' + 1)]
                  exact Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hxy) hxm)
                    (Int.mul_lt_mul_of_pos_right ih hy)
        have h2Dpos : 1 ≤ 2 * D := by have := Nat.two_pow_pos d; dsimp [D]; omega
        have := hpow_lt (2 * D) (F v) _ hFnn hgt h2Dpos
        omega
  have hmarkov := cubeSum_markov_int F
    (fun v => decide ((2 * t * D : Int) ≤ finSum (fun i : Fin N => bsign (v i) * bias i)))
    ((2 ^ (t / (2 * k)) * (q * D) ^ N : Nat) : Int) hF_nn hF_M
  have hsum : cubeSum F = ((2 ^ N : Nat) : Int) * ((q * D : Nat) : Int) ^ N :=
    cubeSum_rademacher_prod_eq_two_pow ((q * D : Nat) : Int) 1 bias
  rw [hsum] at hmarkov
  have hnat : (2 ^ (t / (2 * k)) * (q * D) ^ N) *
      ((allBoolVecs N).filter (fun v => decide ((2 * t * D : Int) ≤ finSum (fun i : Fin N => bsign (v i) * bias i)))).length ≤
      2 ^ N * (q * D) ^ N := by
    apply Int.ofNat_le.mp
    rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_pow]
    exact hmarkov
  have hqDN_pos : 0 < (q * D) ^ N := Nat.pow_pos (Nat.mul_pos (by omega) (Nat.two_pow_pos d))
  have hreord : ((allBoolVecs N).filter (fun v => decide ((2 * t * D : Int) ≤ finSum (fun i : Fin N => bsign (v i) * bias i)))).length *
      2 ^ (t / (2 * k)) * (q * D) ^ N ≤ 2 ^ N * (q * D) ^ N := by
    simpa only [Nat.mul_assoc, Nat.mul_comm (2 ^ (t / (2 * k))), Nat.mul_left_comm] using hnat
  exact Nat.le_of_mul_le_mul_right hreord hqDN_pos

/-- Union-bound helper for `List.filter (fun v => H.any (P · v))`. -/
private theorem filter_any_length_le_sum {α β : Type} (L : List β) (H : List α) (P : α → β → Bool)
    (B : Nat) (hB : ∀ h ∈ H, (L.filter (P h)).length ≤ B) :
    (L.filter (fun v => H.any (fun h => P h v))).length ≤ H.length * B := by
  induction H with
  | nil =>
      have : L.filter (fun _ => false) = [] := by
        induction L with
        | nil => rfl
        | cons _ _ ih => simp [List.filter, ih]
      simp [this]
  | cons h hs ih =>
      have hpred : (fun v => (h :: hs).any (fun h' => P h' v)) =
          (fun v => P h v || hs.any (fun h' => P h' v)) :=
        funext (fun _ => List.any_cons)
      rw [hpred]
      have hsplit : ∀ U : List β,
          (U.filter (fun v => P h v || hs.any (fun h' => P h' v))).length ≤
            (U.filter (P h)).length + (U.filter (fun v => hs.any (fun h' => P h' v))).length := by
        intro U
        induction U with
        | nil => simp
        | cons u us ihu =>
            cases hp1 : P h u <;> cases hp2 : hs.any (fun h' => P h' u) <;>
              simp [List.filter, hp1, hp2] <;> omega
      have h1 := hB h (List.mem_cons_self ..)
      have h2 := ih (fun h' hh' => hB h' (List.mem_cons_of_mem h hh'))
      simp only [List.length_cons, Nat.succ_mul]
      have := hsplit L
      omega

/-- **`agg_theorem_3_1_union_bound_density`** (`AGG+21` Theorem 3.1 Largeness / Density Core):
    Given any list `H` of candidate Boolean hypotheses on `N = 2^n` points and advantage count `t ≥ 1`
    with `k := N / (2 * t) + 1`, if `2 * H.length ≤ 2 ^ (t / (2 * k))` (the exact `AGG+21` regime
    `T(n) ≤ γ(n)^2 * 2^n / (λ * n)`), then:
    1. At most `2^N / 2` vectors in `allBoolVecs N` are `(t / N)`-approximated by SOME `h ∈ H`, and
    2. **At least `1/2` of all `2^N` truth tables** are NOT `(t / N)`-approximated by any `h ∈ H`
       (i.e. `2 * hardCount ≥ 2^N` — exact `≥ 1/2` natural-property density). -/
theorem agg_theorem_3_1_union_bound_density (N t : Nat) (ht : 1 ≤ t)
    (H : List (Fin N → Bool))
    (hsize : 2 * H.length ≤ 2 ^ (t / (2 * (N / (2 * t) + 1)))) :
    let approxByAny : (Fin N → Bool) → Bool :=
      fun v => H.any (fun h => decide (N + 2 * t ≤ 2 * agreeCountVec h v))
    2 * ((allBoolVecs N).filter approxByAny).length ≤ 2 ^ N ∧
    2 ^ N ≤ 2 * ((allBoolVecs N).filter (fun v => !(approxByAny v))).length := by
  dsimp only
  let k := N / (2 * t) + 1
  let E := t / (2 * k)
  let approxByAny : (Fin N → Bool) → Bool :=
    fun v => H.any (fun h => decide (N + 2 * t ≤ 2 * agreeCountVec h v))
  have hsingle : ∀ h ∈ H,
      ((allBoolVecs N).filter (fun v => decide (N + 2 * t ≤ 2 * agreeCountVec h v))).length *
        2 ^ E ≤ 2 ^ N :=
    fun h _ => boolean_hypothesis_approx_count_bound N t ht h
  have hunion : ((allBoolVecs N).filter approxByAny).length * 2 ^ E ≤ H.length * 2 ^ N := by
    -- Multiply `filter_any_length_le_sum` by `2^E` via direct induction on `H`
    clear hsize
    induction H with
    | nil =>
        have : (allBoolVecs N).filter (fun _ => false) = [] := by
          induction (allBoolVecs N) with
          | nil => rfl
          | cons _ _ ih => simp [List.filter, ih]
        simp [approxByAny, this]
    | cons h hs ih =>
        have hpred : (fun v => (h :: hs).any (fun h' => decide (N + 2 * t ≤ 2 * agreeCountVec h' v))) =
            (fun v => decide (N + 2 * t ≤ 2 * agreeCountVec h v) ||
              hs.any (fun h' => decide (N + 2 * t ≤ 2 * agreeCountVec h' v))) :=
          funext (fun _ => List.any_cons)
        dsimp only [approxByAny] at *
        rw [hpred]
        have hsplit : ∀ U : List (Fin N → Bool),
            (U.filter (fun v => decide (N + 2 * t ≤ 2 * agreeCountVec h v) ||
              hs.any (fun h' => decide (N + 2 * t ≤ 2 * agreeCountVec h' v)))).length ≤
            (U.filter (fun v => decide (N + 2 * t ≤ 2 * agreeCountVec h v))).length +
            (U.filter (fun v => hs.any (fun h' => decide (N + 2 * t ≤ 2 * agreeCountVec h' v)))).length := by
          intro U; induction U with
          | nil => simp
          | cons u us ihu =>
              cases hp1 : decide (N + 2 * t ≤ 2 * agreeCountVec h u) <;>
                cases hp2 : hs.any (fun h' => decide (N + 2 * t ≤ 2 * agreeCountVec h' u)) <;>
                simp [List.filter, hp1, hp2] <;> omega
        have h1 := hsingle h (List.mem_cons_self ..)
        have h2 := ih (fun h' hh' => hsingle h' (List.mem_cons_of_mem h hh'))
        calc ((allBoolVecs N).filter _).length * 2 ^ E
            ≤ (((allBoolVecs N).filter (fun v => decide (N + 2 * t ≤ 2 * agreeCountVec h v))).length +
               ((allBoolVecs N).filter (fun v => hs.any (fun h' => decide (N + 2 * t ≤ 2 * agreeCountVec h' v)))).length) *
                2 ^ E := Nat.mul_le_mul_right _ (hsplit _)
          _ = ((allBoolVecs N).filter (fun v => decide (N + 2 * t ≤ 2 * agreeCountVec h v))).length * 2 ^ E +
              ((allBoolVecs N).filter (fun v => hs.any (fun h' => decide (N + 2 * t ≤ 2 * agreeCountVec h' v)))).length * 2 ^ E :=
              Nat.add_mul _ _ _
          _ ≤ 2 ^ N + hs.length * 2 ^ N := Nat.add_le_add h1 h2
          _ = hs.length * 2 ^ N + 2 ^ N := Nat.add_comm _ _
          _ = (h :: hs).length * 2 ^ N := by rw [List.length_cons, Nat.succ_mul]
  have hle_half : 2 * ((allBoolVecs N).filter approxByAny).length ≤ 2 ^ N := by
    have hEpos : 0 < 2 ^ E := Nat.two_pow_pos E
    have hmul : (2 * ((allBoolVecs N).filter approxByAny).length) * 2 ^ E ≤ 2 ^ N * 2 ^ E := by
      calc (2 * ((allBoolVecs N).filter approxByAny).length) * 2 ^ E
          = 2 * (((allBoolVecs N).filter approxByAny).length * 2 ^ E) := by rw [Nat.mul_assoc]
        _ ≤ 2 * (H.length * 2 ^ N) := Nat.mul_le_mul_left 2 hunion
        _ = (2 * H.length) * 2 ^ N := by rw [Nat.mul_assoc]
        _ ≤ 2 ^ E * 2 ^ N := Nat.mul_le_mul_right (2 ^ N) hsize
        _ = 2 ^ N * 2 ^ E := Nat.mul_comm _ _
    exact Nat.le_of_mul_le_mul_right hmul hEpos
  have hpart : ∀ (L : List (Fin N → Bool)) (p : (Fin N → Bool) → Bool),
      (L.filter (fun x => !(p x))).length + (L.filter p).length = L.length := by
    intro L p; induction L with
    | nil => rfl
    | cons a as ih => cases hpa : p a <;> simp [List.filter, hpa] <;> omega
  have htot := hpart (allBoolVecs N) approxByAny
  rw [length_allBoolVecs N] at htot
  dsimp only [approxByAny] at hle_half htot
  exact ⟨hle_half, by omega⟩

/-- Direct instantiation of `agg_theorem_3_1_union_bound_density` on `{H, X, Z, CNOT, Toffoli}`
    quantum circuits `allCircuitsLe w s` (`N = 2^n`): whenever
    `2 * (1 + 3*w + w^2 + w^3)^s ≤ 2 ^ (t / (2 * (2^n / (2 * t) + 1)))`, at least `1/2` of all
    `2 ^ (2 ^ n)` truth tables are `(t / 2^n)`-inapproximable by ALL size-`≤ s` quantum circuits. -/
theorem agg_theorem_3_1_quantum_circuit_density (w n s t : Nat) (ht : 1 ≤ t)
    (qEval : CircuitCode w → (Fin n → Bool) → Bool)
    (hbudget : 2 * (1 + 3 * w + w ^ 2 + w ^ 3) ^ s ≤
      2 ^ (t / (2 * (2 ^ n / (2 * t) + 1)))) :
    let H : List (Fin (2 ^ n) → Bool) :=
      (allCircuitsLe w s).map (fun c idx => qEval c (basisBits idx))
    let approxByCirc : (Fin (2 ^ n) → Bool) → Bool :=
      fun v => H.any (fun h => decide (2 ^ n + 2 * t ≤ 2 * agreeCountVec h v))
    2 ^ (2 ^ n) ≤ 2 * ((allBoolVecs (2 ^ n)).filter (fun v => !(approxByCirc v))).length := by
  dsimp only
  let H : List (Fin (2 ^ n) → Bool) :=
    (allCircuitsLe w s).map (fun c idx => qEval c (basisBits idx))
  have hH_le : 2 * H.length ≤ 2 ^ (t / (2 * (2 ^ n / (2 * t) + 1))) := by
    have hlen : H.length = (allCircuitsLe w s).length := List.length_map ..
    rw [hlen]
    exact Nat.le_trans (Nat.mul_le_mul_left 2 (length_allCircuitsLe_bound w s).2) hbudget
  exact (agg_theorem_3_1_union_bound_density (2 ^ n) t ht H hH_le).2

end AGG21ChernoffDensity

/-! ### Part 3C: `AGG+21` PRG-Encoded Language `L_G` (Lemma 3.5) & Constructive `BQE ⊈ C[n^k]` Win-Win -/

section AGG21WinWin

variable {R : Type} [LinearOrderedCommRing R]

/-- A finite-truth-table pseudorandom generator family `G : (Fin ℓ → Bool) → (Fin m → Bool)` at
    truth-table length `m = 2 ^ n`, mapping `ℓ`-bit seeds to `n`-bit Boolean truth tables. -/
def prgTruthTable {ℓ n : Nat} (G : (Fin ℓ → Bool) → (Fin (2 ^ n) → Bool))
    (seed : Fin ℓ → Bool) : (Fin n → Bool) → Bool :=
  fun x => G seed (basisIndex x)

/-- The `AGG+21` Lemma 3.5 PRG-encoded slice function `L_G(seed, x) := G(seed)[x]` on `ℓ + n` bits. -/
def prgEncodedSlice {ℓ n : Nat} (G : (Fin ℓ → Bool) → (Fin (2 ^ n) → Bool)) :
    (Fin (ℓ + n) → Bool) → Bool :=
  fun u =>
    let seed : Fin ℓ → Bool := fun i => u (Fin.castAdd n i)
    let x : Fin n → Bool := fun j => u (Fin.natAdd ℓ j)
    prgTruthTable G seed x

/-- Fixing the `ℓ`-bit prefix of `prgEncodedSlice G` to `seed` recovers `prgTruthTable G seed`. -/
def fixPrefix {ℓ n : Nat} (seed : Fin ℓ → Bool) (f : (Fin (ℓ + n) → Bool) → Bool) :
    (Fin n → Bool) → Bool :=
  fun x => f (fun k : Fin (ℓ + n) =>
    if h : k.val < ℓ then seed ⟨k.val, h⟩
    else x ⟨k.val - ℓ, by have := k.isLt; omega⟩)

theorem fixPrefix_prgEncodedSlice {ℓ n : Nat}
    (G : (Fin ℓ → Bool) → (Fin (2 ^ n) → Bool)) (seed : Fin ℓ → Bool) :
    fixPrefix seed (prgEncodedSlice G) = prgTruthTable G seed := by
  funext x
  unfold fixPrefix prgEncodedSlice prgTruthTable
  have hseed : (fun i : Fin ℓ =>
      if h : (Fin.castAdd n i).val < ℓ then seed ⟨(Fin.castAdd n i).val, h⟩
      else x ⟨(Fin.castAdd n i).val - ℓ, by have := (Fin.castAdd n i).isLt; omega⟩) = seed := by
    funext i; simp [Fin.val_castAdd, i.isLt]
  have hx : (fun j : Fin n =>
      if h : (Fin.natAdd ℓ j).val < ℓ then seed ⟨(Fin.natAdd ℓ j).val, h⟩
      else x ⟨(Fin.natAdd ℓ j).val - ℓ, by have := (Fin.natAdd ℓ j).isLt; omega⟩) = x := by
    funext j
    have hnot : ¬ (ℓ + j.val < ℓ) := by omega
    simp only [Fin.val_natAdd, hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
  dsimp only
  rw [hseed, hx]

/-- Exact cleared-denominator **Promise Quantum Natural Property** (`AGG+21` Def. 2.12) at input
    arity `n` (`N = 2^n`) against a concept family `Easy : ((Fin n → Bool) → Bool) → Prop` over
    any `[LinearOrderedCommRing R]`:
    - `accProb : (Fin (2 ^ n) → Bool) → R` models the quantum distinguisher's acceptance probability
      `‖Π_1 F |tt, 0⟩‖² ∈ [0, 1]`,
    - `isDense : (Fin (2 ^ n) → Bool) → Bool` marks the dense `≥ ρ` YES subset `Γ_n` (constructive
      witness avoiding `Classical.propDecidable`),
    - `accProb tt ≥ α_yes` on `Γ_n` (`isDense tt = true`),
    - `accProb tt ≤ β_no` whenever `Easy (fun x => tt (basisIndex x))` holds,
    - `ρ` fraction of all `2^(2^n)` truth tables satisfy `isDense tt = true` (cleared:
      `ρ_num * 2^(2^n) ≤ denseCount * ρ_den`). -/
structure PromiseQuantumNatProp (n : Nat) {R : Type} [LinearOrderedCommRing R]
    (Easy : ((Fin n → Bool) → Bool) → Prop) (α_yes β_no : R) (ρ_num ρ_den : Nat) where
  accProb : (Fin (2 ^ n) → Bool) → R
  isDense : (Fin (2 ^ n) → Bool) → Bool
  accProb_nonneg : ∀ tt, le 0 (accProb tt)
  accepts_dense : ∀ tt, isDense tt = true → le α_yes (accProb tt)
  rejects_easy : ∀ tt, Easy (fun x => tt (basisIndex x)) → le (accProb tt) β_no
  density_bound :
    ρ_num * 2 ^ (2 ^ n) ≤ ((allBoolVecs (2 ^ n)).filter isDense).length * ρ_den

/-- Helper: `cubeSum` of `accProb` over `{0,1}^M` lower-bounded by `α_yes * denseCount`. -/
private theorem cubeSum_ge_of_dense {M : Nat} (f : (Fin M → Bool) → R) (P : (Fin M → Bool) → Bool)
    (α : R) (hnn : ∀ v, le 0 (f v)) (hα : ∀ v, P v = true → le α (f v)) :
    le (natCast ((allBoolVecs M).filter P).length * α) (cubeSum f) := by
  have hpt : ∀ v : Fin M → Bool, le ((if P v then (1 : R) else 0) * α) (f v) := by
    intro v
    cases hp : P v
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_mul]; exact hnn v
    · simp only [↓reduceIte, one_mul]; exact hα v hp
  have hmono : ∀ {K : Nat} (A B : (Fin K → Bool) → R),
      (∀ v, le (A v) (B v)) → le (cubeSum A) (cubeSum B) := by
    intro K; induction K with
    | zero => intro A B h; exact h _
    | succ K ih =>
        intro A B h; simp only [cubeSum]
        exact add_le_add_ord (ih _ _ (fun x => h _)) (ih _ _ (fun x => h _))
  have hind : ∀ {K : Nat} (Q : (Fin K → Bool) → Bool),
      cubeSum (fun v : Fin K → Bool => if Q v then (1 : R) else 0) =
        natCast ((allBoolVecs K).filter Q).length := by
    intro K Q
    have hInt := cubeSum_indicator_eq_filter_length Q
    -- Map `cubeSum` over `Int` to `R` via `intCast`.
    have hmap : ∀ {J : Nat} (g : (Fin J → Bool) → Int),
        cubeSum (fun v => (intCast (g v) : R)) = intCast (cubeSum g) := by
      intro J; induction J with
      | zero => intro g; rfl
      | succ J ih =>
          intro g; simp only [cubeSum, ih, intCast_add]
    have hcongr : (fun v : Fin K → Bool => if Q v then (1 : R) else 0) =
        (fun v : Fin K → Bool => (intCast (if Q v then (1 : Int) else 0) : R)) := by
      funext v; cases Q v <;> simp [intCast_one, intCast_zero]
    rw [hcongr, hmap, hInt, intCast_ofNat]
  have hsum_mul : cubeSum (fun v : Fin M → Bool => (if P v then (1 : R) else 0) * α) =
      natCast ((allBoolVecs M).filter P).length * α := by
    have h1 : (fun v : Fin M → Bool => (if P v then (1 : R) else 0) * α) =
        (fun v : Fin M → Bool => α * (if P v then (1 : R) else 0)) := funext (fun _ => mul_comm _ _)
    rw [h1, cubeSum_mul_left, hind, mul_comm]
  rw [← hsum_mul]
  exact hmono _ _ hpt

/-- Helper: `cubeSum` of a function bounded above by `β` is at most `2^M * β`. -/
private theorem cubeSum_le_const {M : Nat} (f : (Fin M → Bool) → R) (β : R)
    (hβ : ∀ v, le (f v) β) :
    le (cubeSum f) (natCast (2 ^ M) * β) := by
  induction M with
  | zero =>
      simp only [cubeSum, Nat.pow_zero, natCast_one, one_mul]; exact hβ _
  | succ M ih =>
      simp only [cubeSum]
      have h1 := add_le_add_ord (ih (fun x => f (bsnoc x false)) (fun x => hβ _))
        (ih (fun x => f (bsnoc x true)) (fun x => hβ _))
      rwa [show natCast (2 ^ M) * β + natCast (2 ^ M) * β = natCast (2 ^ (M + 1)) * β by
        rw [Nat.pow_succ, Nat.mul_two, natCast_add]; poly_ring_r] at h1

/-- **`prg_language_circuit_restriction_breaks_natprop`** (`AGG+21` Lemma 3.5 Core):
    Suppose a circuit class `Easy` on `n` bits receives every prefix-restriction `fixPrefix seed (prgEncodedSlice G)`
    (e.g., because `prgEncodedSlice G` lies in `C[S]` and `C` is closed under input restrictions).
    Then any `PromiseQuantumNatProp n Easy α_yes β_no ρ_num ρ_den` with `0 ≤ α_yes` achieves
    **exact cleared-denominator distinguishing advantage** between the uniform distribution on
    `{0,1}^{2^n}` and the PRG distribution `G(U_ℓ)`:
    `ρ_num * α_yes - ρ_den * β_no` (multiplied by `2^(2^n) * 2^ℓ`):
    `natCast (2 ^ (2 ^ n) * 2 ^ ℓ) * (natCast ρ_num * α_yes - natCast ρ_den * β_no) ≤`
    `natCast ρ_den * (natCast (2 ^ ℓ) * E_U[accProb] - natCast (2 ^ (2 ^ n)) * E_G[accProb])`.
    In particular, at `ρ = 1/2`, `α_yes = 3/4`, `β_no = 1/4`, distinguishing advantage is `≥ 1/8`. -/
theorem prg_language_circuit_restriction_breaks_natprop {ℓ n : Nat}
    {Easy : ((Fin n → Bool) → Bool) → Prop} {α_yes β_no : R} {ρ_num ρ_den : Nat}
    (G : (Fin ℓ → Bool) → (Fin (2 ^ n) → Bool))
    (D : PromiseQuantumNatProp n Easy α_yes β_no ρ_num ρ_den)
    (hα_nn : le 0 α_yes)
    (hEasy_all : ∀ seed : Fin ℓ → Bool, Easy (fixPrefix seed (prgEncodedSlice G))) :
    le (natCast (2 ^ (2 ^ n) * 2 ^ ℓ) * (natCast ρ_num * α_yes - natCast ρ_den * β_no))
      (natCast ρ_den * (natCast (2 ^ ℓ) * cubeSum D.accProb -
        natCast (2 ^ (2 ^ n)) * cubeSum (fun seed : Fin ℓ → Bool => D.accProb (G seed)))) := by
  -- 1. Uniform sum lower bound: `ρ_num * 2^(2^n) * α_yes ≤ ρ_den * cubeSum D.accProb`
  have hUnif1 : le (natCast ((allBoolVecs (2 ^ n)).filter D.isDense).length * α_yes)
      (cubeSum D.accProb) :=
    cubeSum_ge_of_dense D.accProb D.isDense α_yes D.accProb_nonneg D.accepts_dense
  have hDensR : le (natCast (ρ_num * 2 ^ (2 ^ n)) : R)
      (natCast (((allBoolVecs (2 ^ n)).filter D.isDense).length * ρ_den)) := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le D.density_bound
    rw [hd, natCast_add, le_iff_sub_nonneg,
        show (natCast (ρ_num * 2 ^ (2 ^ n)) + natCast d : R) - natCast (ρ_num * 2 ^ (2 ^ n)) =
          natCast d by poly_ring_r]
    exact natCast_nonneg d
  have hUnif : le (natCast (2 ^ (2 ^ n)) * (natCast ρ_num * α_yes))
      (natCast ρ_den * cubeSum D.accProb) := by
    have h1 := mul_le_mul_of_nonneg_right_ord hDensR hα_nn
    have h2 := mul_le_mul_of_nonneg_left_ord (natCast_nonneg ρ_den) hUnif1
    rw [natCast_mul, natCast_mul] at h1
    have h3 : le (natCast ρ_num * natCast (2 ^ (2 ^ n)) * α_yes)
        (natCast ρ_den * cubeSum D.accProb) := by
      refine le_trans h1 ?_
      rwa [show natCast ((allBoolVecs (2 ^ n)).filter D.isDense).length * natCast ρ_den * α_yes =
          natCast ρ_den * (natCast ((allBoolVecs (2 ^ n)).filter D.isDense).length * α_yes) by poly_ring_r]
    rwa [show natCast ρ_num * natCast (2 ^ (2 ^ n)) * α_yes =
        natCast (2 ^ (2 ^ n)) * (natCast ρ_num * α_yes) by poly_ring_r] at h3
  -- 2. PRG sum upper bound: `cubeSum (accProb ∘ G) ≤ 2^ℓ * β_no`
  have hPRG : le (cubeSum (fun seed : Fin ℓ → Bool => D.accProb (G seed)))
      (natCast (2 ^ ℓ) * β_no) := by
    apply cubeSum_le_const
    intro seed
    have he := hEasy_all seed
    rw [fixPrefix_prgEncodedSlice] at he
    exact D.rejects_easy (G seed) he
  -- 3. Combine.
  have hA := mul_le_mul_of_nonneg_left_ord (natCast_nonneg (2 ^ ℓ)) hUnif
  have hB := mul_le_mul_of_nonneg_left_ord (mul_nonneg (natCast_nonneg ρ_den) (natCast_nonneg (2 ^ (2 ^ n)))) hPRG
  rw [le_iff_sub_nonneg] at hA hB ⊢
  have hsum := add_nonneg hA hB
  rw [natCast_mul]
  rwa [show (natCast (2 ^ ℓ) * (natCast ρ_den * cubeSum D.accProb) -
            natCast (2 ^ ℓ) * (natCast (2 ^ (2 ^ n)) * (natCast ρ_num * α_yes))) +
          (natCast ρ_den * natCast (2 ^ (2 ^ n)) * (natCast (2 ^ ℓ) * β_no) -
            natCast ρ_den * natCast (2 ^ (2 ^ n)) * cubeSum (fun seed : Fin ℓ → Bool => D.accProb (G seed))) =
        natCast ρ_den * (natCast (2 ^ ℓ) * cubeSum D.accProb -
            natCast (2 ^ (2 ^ n)) * cubeSum (fun seed : Fin ℓ → Bool => D.accProb (G seed))) -
          natCast (2 ^ (2 ^ n)) * natCast (2 ^ ℓ) * (natCast ρ_num * α_yes - natCast ρ_den * β_no) by poly_ring_r] at hsum

/-- Pseudorandomness security predicate (cleared of denominators): `G` is `ε`-pseudorandom against
    distinguisher `D` iff the normalized uniform-vs-PRG acceptance gap is `< ε` (strictly, or `≤ ε`). -/
def IsPRGSecureAgainst {ℓ n : Nat} {R : Type} [LinearOrderedCommRing R]
    (G : (Fin ℓ → Bool) → (Fin (2 ^ n) → Bool))
    (accProb : (Fin (2 ^ n) → Bool) → R) (ε : R) : Prop :=
  le (natCast (2 ^ ℓ) * cubeSum accProb -
      natCast (2 ^ (2 ^ n)) * cubeSum (fun seed : Fin ℓ → Bool => accProb (G seed)))
    (natCast (2 ^ (2 ^ n) * 2 ^ ℓ) * ε)

/-- Contrapositive of Lemma 3.5: if `G` is `ε`-PRG-secure against `D` with
    `ρ_den * ε < ρ_num * α_yes - ρ_den * β_no` (and `0 < ρ_den`), then `prgEncodedSlice G`
    CANNOT have all its seed-restrictions in `Easy`. -/
theorem prg_security_forbids_easy_slice {ℓ n : Nat}
    {Easy : ((Fin n → Bool) → Bool) → Prop} {α_yes β_no ε : R} {ρ_num ρ_den : Nat}
    (G : (Fin ℓ → Bool) → (Fin (2 ^ n) → Bool))
    (D : PromiseQuantumNatProp n Easy α_yes β_no ρ_num ρ_den)
    (hα_nn : le 0 α_yes)
    (hsec : IsPRGSecureAgainst G D.accProb ε)
    (hgap : natCast ρ_den * ε < natCast ρ_num * α_yes - natCast ρ_den * β_no) :
    ¬ (∀ seed : Fin ℓ → Bool, Easy (fixPrefix seed (prgEncodedSlice G))) := by
  intro hall
  have hbrk := prg_language_circuit_restriction_breaks_natprop G D hα_nn hall
  have hsec_scaled := mul_le_mul_of_nonneg_left_ord (natCast_nonneg ρ_den) hsec
  have hle := le_trans hbrk hsec_scaled
  have hpos : (0 : R) < natCast (2 ^ (2 ^ n) * 2 ^ ℓ) :=
    natCast_pos (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))
  have hlt : natCast (2 ^ (2 ^ n) * 2 ^ ℓ) * (natCast ρ_den * ε) <
      natCast (2 ^ (2 ^ n) * 2 ^ ℓ) * (natCast ρ_num * α_yes - natCast ρ_den * β_no) :=
    mul_lt_mul_of_pos_left_ord hpos hgap
  rw [show natCast ρ_den * (natCast (2 ^ (2 ^ n) * 2 ^ ℓ) * ε) =
      natCast (2 ^ (2 ^ n) * 2 ^ ℓ) * (natCast ρ_den * ε) by poly_ring_r] at hle
  exact not_lt_of_le_ord hle hlt

/-- **`AGG21Framework`** (Conditional Complexity-Class Signature):
    Assumed conditional structure premise packaging abstract complexity-class predicates (`PSPACE`,
    `BQSUBEXP`, `E`, `BQE`, `C[n^k]`) and slice/prefix-closure axioms for the conditional `AGG+21`
    win-win (`UniformQuantumPRGLaw` and `QuantumLearnerFamily`), while the concrete circuit
    diagonalization (`padded_hardTable_escapes_poly_circuits`) and PRG restriction break
    (`prg_language_circuit_restriction_breaks_natprop`) are unconditionally mechanized. -/
structure AGG21Framework (Lang : Type) where
  InPSPACE : Lang → Prop
  InBQSUBEXP : Lang → Prop
  InE : Lang → Prop
  InBQE : Lang → Prop
  /-- `InCircuitClass k L` means `L ∈ C[n^k]` (computed by `C`-circuits of size `n^k`). -/
  InCircuitClass : Nat → Lang → Prop
  /-- Slice extractor `slice L n` giving the `n`-bit Boolean function of `L`. -/
  slice : Lang → (n : Nat) → (Fin n → Bool) → Bool
  /-- Slice-level circuit membership predicate `SliceEasy n k f`. -/
  SliceEasy : (n k : Nat) → ((Fin n → Bool) → Bool) → Prop
  /-- Language-level `C[n^k]` implies slice-level `SliceEasy` at all sufficiently large lengths. -/
  circuit_slice_eventually :
    ∀ k L, InCircuitClass k L → ∃ N0 : Nat, ∀ n, N0 ≤ n → SliceEasy n k (slice L n)
  /-- Closure under prefix restrictions (`C` closed under fixing variables to constants `0, 1`). -/
  closed_under_prefix :
    ∀ (k ℓ n : Nat) (f : (Fin (ℓ + n) → Bool) → Bool),
      SliceEasy (ℓ + n) k f → ∀ seed : Fin ℓ → Bool, SliceEasy n k (fixPrefix seed f)
  /-- Standard uniform inclusions `E ⊆ BQE` and `BQSUBEXP ⊆ BQE`. -/
  E_subset_BQE : ∀ L, InE L → InBQE L
  BQSUBEXP_subset_BQE : ∀ L, InBQSUBEXP L → InBQE L
  /-- `AGG+21` Lemma 3.3 (`PSPACE` diagonalization against `C[n^k]`, backed constructively by
      `padded_hardTable_escapes_poly_circuits`). -/
  pspace_diag : ∀ k : Nat, ∃ L : Lang, InPSPACE L ∧ ¬ InCircuitClass k L

/-- **`UniformQuantumPRGLaw`** (Conditional `AGG+21` Theorem 3.2 PRG Premise):
    Assumed conditional structure premise over `AGG21Framework` packaging the `PSPACE`-hardness-to-PRG
    construction (`¬ (PSPACE ⊆ BQSUBEXP) → ∃ L_G ∈ E` fooling `PromiseQuantumNatProp`), whereas the
    Lemma 3.3 circuit diagonalizer (`padded_hardTable_escapes_poly_circuits`) and Lemma 3.5
    PRG-slice restriction break (`prg_language_circuit_restriction_breaks_natprop`) are
    unconditionally mechanized. -/
structure UniformQuantumPRGLaw {Lang : Type} (F : AGG21Framework Lang)
    {R : Type} [LinearOrderedCommRing R] where
  υ : Nat
  hυ : 1 ≤ υ
  prg_from_pspace_hard :
    ¬ (∀ L : Lang, F.InPSPACE L → F.InBQSUBEXP L) →
    ∀ (k : Nat) (α_yes β_no ε : R) (ρ_num ρ_den : Nat),
      le 0 α_yes →
      le 0 ε →
      natCast ρ_den * ε < natCast ρ_num * α_yes - natCast ρ_den * β_no →
      (∀ n : Nat, PromiseQuantumNatProp n (F.SliceEasy n (k * υ)) α_yes β_no ρ_num ρ_den) →
      ∃ L_G : Lang, F.InE L_G ∧
        ∀ N0 : Nat, ∃ (ℓ n : Nat) (G : (Fin ℓ → Bool) → (Fin (2 ^ n) → Bool)),
          N0 ≤ ℓ + n ∧
          F.slice L_G (ℓ + n) = prgEncodedSlice G ∧
          ∀ D : PromiseQuantumNatProp n (F.SliceEasy n (k * υ)) α_yes β_no ρ_num ρ_den,
            IsPRGSecureAgainst G D.accProb ε

/-- **`agg_theorem_3_4_natprop_winwin`** (Conditional on `AGG21Framework` and `UniformQuantumPRGLaw`):
    Assumes `F : AGG21Framework Lang` and `hPRG : UniformQuantumPRGLaw F` as conditional structure
    premises (along with a uniform `PromiseQuantumNatProp` distinguisher family), and combines them
    with the unconditionally mechanized Lemma 3.5 restriction break
    `prg_language_circuit_restriction_breaks_natprop` (and concrete Lemma 3.3 diagonalization
    `padded_hardTable_escapes_poly_circuits`) to deduce `¬ (∀ L, F.InBQE L → F.InCircuitClass k L)`
    without `Classical.choice`. -/
theorem agg_theorem_3_4_natprop_winwin {Lang : Type} {F : AGG21Framework Lang}
    {R : Type} [LinearOrderedCommRing R]
    (hPRG : UniformQuantumPRGLaw F (R := R))
    (k : Nat) (α_yes β_no ε : R) (ρ_num ρ_den : Nat)
    (hα_nn : le 0 α_yes)
    (hε_nn : le 0 ε)
    (hgap : natCast ρ_den * ε < natCast ρ_num * α_yes - natCast ρ_den * β_no)
    (hnat : ∀ n : Nat, PromiseQuantumNatProp n (F.SliceEasy n (k * hPRG.υ)) α_yes β_no ρ_num ρ_den)
    (hmono : ∀ (n a b : Nat) (f : (Fin n → Bool) → Bool), a ≤ b → F.SliceEasy n a f → F.SliceEasy n b f) :
    ¬ (∀ L : Lang, F.InBQE L → F.InCircuitClass k L) := by
  intro hBQE_sub
  -- Step 1 (Constructive): `BQE ⊆ C[n^k]` immediately refutes `PSPACE ⊆ BQSUBEXP` via Lemma 3.3.
  have hPSPACE_hard : ¬ (∀ L : Lang, F.InPSPACE L → F.InBQSUBEXP L) := by
    intro hpspace_sub
    obtain ⟨L_k, hL_pspace, hL_hard⟩ := F.pspace_diag k
    exact hL_hard (hBQE_sub L_k (F.BQSUBEXP_subset_BQE L_k (hpspace_sub L_k hL_pspace)))
  -- Step 2: Invoke `UniformQuantumPRGLaw` to get `L_G ∈ E` fooling `hnat` infinitely often.
  obtain ⟨L_G, hLG_E, hLG_io⟩ :=
    hPRG.prg_from_pspace_hard hPSPACE_hard k α_yes β_no ε ρ_num ρ_den hα_nn hε_nn hgap hnat
  -- Step 3: Since `L_G ∈ E ⊆ BQE ⊆ C[n^k]`, its slices lie in `SliceEasy m k` for all `m ≥ N0`.
  have hLG_C : F.InCircuitClass k L_G := hBQE_sub L_G (F.E_subset_BQE L_G hLG_E)
  obtain ⟨N0, hN0⟩ := F.circuit_slice_eventually k L_G hLG_C
  -- Step 4: Pick `(ℓ, n, G)` with `ℓ + n ≥ N0`; every seed-restriction lies in `SliceEasy n (k * υ)`.
  obtain ⟨ℓ, n, G, hlen, hslice, hsec⟩ := hLG_io N0
  have hslice_easy : F.SliceEasy (ℓ + n) k (prgEncodedSlice G) := by
    rw [← hslice]; exact hN0 (ℓ + n) hlen
  have hk_le : k ≤ k * hPRG.υ := Nat.le_mul_of_pos_right k hPRG.hυ
  have hall_easy : ∀ seed : Fin ℓ → Bool, F.SliceEasy n (k * hPRG.υ) (fixPrefix seed (prgEncodedSlice G)) :=
    fun seed => hmono n k (k * hPRG.υ) _ hk_le (F.closed_under_prefix k ℓ n _ hslice_easy seed)
  -- Step 5: Contradiction with Lemma 3.5 (`prg_security_forbids_easy_slice`).
  exact prg_security_forbids_easy_slice G (hnat n) hα_nn (hsec (hnat n)) hgap hall_easy

/-- **`QuantumLearnerFamily`** (Conditional `AGG+21` Theorem 3.1 Learner-to-NatProp Premise):
    Assumed conditional structure premise over `AGG21Framework` packaging a uniform family of
    `PromiseQuantumNatProp` distinguishers against `C[n^a]` from quantum PAC learners, whereas the
    polynomial-MGF Chernoff–Hoeffding union-bound density core
    (`agg_theorem_3_1_union_bound_density`, `agg_theorem_3_1_quantum_circuit_density`),
    `padded_hardTable_escapes_poly_circuits`, and `prg_language_circuit_restriction_breaks_natprop`
    are unconditionally mechanized. -/
structure QuantumLearnerFamily {Lang : Type} (F : AGG21Framework Lang)
    {R : Type} [LinearOrderedCommRing R] where
  α_yes : R
  β_no : R
  ε : R
  ρ_num : Nat
  ρ_den : Nat
  hα_nn : le 0 α_yes
  hε_nn : le 0 ε
  hgap : natCast ρ_den * ε < natCast ρ_num * α_yes - natCast ρ_den * β_no
  learner_to_natprop :
    ∀ a n : Nat, PromiseQuantumNatProp n (F.SliceEasy n a) α_yes β_no ρ_num ρ_den

/-- **`agg_theorem_1_learning_implies_bqe_not_subset_poly`** (Conditional on `AGG21Framework`,
    `UniformQuantumPRGLaw`, and `QuantumLearnerFamily`):
    Assumes `AGG21Framework`, `UniformQuantumPRGLaw`, and `QuantumLearnerFamily` as conditional
    structure premises, and combines them with the unconditionally mechanized PRG restriction break
    `prg_language_circuit_restriction_breaks_natprop` (backed on circuits by
    `padded_hardTable_escapes_poly_circuits` and `agg_theorem_3_1_quantum_circuit_density`) to
    deduce `∀ k : Nat, ¬ (∀ L, F.InBQE L → F.InCircuitClass k L)` constructively. -/
theorem agg_theorem_1_learning_implies_bqe_not_subset_poly
    {Lang : Type} {F : AGG21Framework Lang} {R : Type} [LinearOrderedCommRing R]
    (hPRG : UniformQuantumPRGLaw F (R := R))
    (hLearn : QuantumLearnerFamily F (R := R))
    (hmono : ∀ (n a b : Nat) (f : (Fin n → Bool) → Bool), a ≤ b → F.SliceEasy n a f → F.SliceEasy n b f) :
    ∀ k : Nat, ¬ (∀ L : Lang, F.InBQE L → F.InCircuitClass k L) :=
  fun k =>
    agg_theorem_3_4_natprop_winwin hPRG k hLearn.α_yes hLearn.β_no hLearn.ε
      hLearn.ρ_num hLearn.ρ_den hLearn.hα_nn hLearn.hε_nn hLearn.hgap
      (fun n => hLearn.learner_to_natprop (k * hPRG.υ) n) hmono

/-- Constructive non-vacuity witness for `AGG21Framework` + `UniformQuantumPRGLaw` +
    `QuantumLearnerFamily` over `Int` (using the identity generator `G = id` at `(ℓ = 2^n, n)` so
    PRG advantage is identically `0`, proving our interfaces are consistent and inhabited). -/
theorem agg21_interfaces_nonvacuous :
    ∃ (Lang : Type) (F : AGG21Framework Lang),
      Nonempty (UniformQuantumPRGLaw F (R := Int)) ∧
      Nonempty (QuantumLearnerFamily F (R := Int)) := by
  let Lang := (m : Nat) → (Fin m → Bool) → Bool
  let constTrue : Lang := fun _ _ => true
  let constFalse : Lang := fun _ _ => false
  let F : AGG21Framework Lang := {
    InPSPACE := fun _ => True
    InBQSUBEXP := fun L => L = constTrue
    InE := fun _ => True
    InBQE := fun _ => True
    InCircuitClass := fun _ L => L = constTrue
    slice := fun L n => L n
    SliceEasy := fun _ _ f => f = (fun _ => true)
    circuit_slice_eventually := fun _ L hL => ⟨0, fun _ _ => by subst hL; rfl⟩
    closed_under_prefix := fun _ _ _ f hf seed => by subst hf; rfl
    E_subset_BQE := fun _ _ => trivial
    BQSUBEXP_subset_BQE := fun _ _ => trivial
    pspace_diag := fun _ => ⟨constFalse, trivial, fun h => by
      have h0 := congrFun (congrFun h 0) (fun i => i.elim0)
      exact Bool.noConfusion h0⟩
  }
  -- Build a single language `L_id` whose `(2^n + n)`-th slice equals `prgEncodedSlice id`.
  -- Notice `n ↦ 2^n + n` is strictly increasing, so we recover `n` uniquely by scanning `≤ m`.
  let findN (m : Nat) : Option Nat :=
    (List.range (m + 1)).find? (fun n => decide (2 ^ n + n = m))
  have hfind_hit : ∀ n : Nat, findN (2 ^ n + n) = some n := by
    intro n
    have hinj : ∀ a b : Nat, 2 ^ a + a = 2 ^ b + b → a = b := by
      intro a b hab
      rcases Nat.lt_trichotomy a b with hlt | heq | hgt
      · have := two_pow_lt_two_pow hlt; omega
      · exact heq
      · have := two_pow_lt_two_pow hgt; omega
    have hmem : n ∈ List.range (2 ^ n + n + 1) := List.mem_range.mpr (by have := Nat.two_pow_pos n; omega)
    have hsome : ∃ r, findN (2 ^ n + n) = some r := by
      cases hf : findN (2 ^ n + n) with
      | none =>
          exfalso
          have := List.find?_eq_none.mp hf n hmem
          simp at this
      | some r => exact ⟨r, rfl⟩
    obtain ⟨r, hr⟩ := hsome
    have hpred := List.find?_some hr
    have heq : 2 ^ r + r = 2 ^ n + n := of_decide_eq_true hpred
    rw [hr, hinj r n heq]
  let L_id : Lang := fun m u =>
    match h : findN m with
    | none => false
    | some n =>
        if heq : 2 ^ n + n = m then
          prgEncodedSlice (ℓ := 2 ^ n) (n := n) id (fun k => u ⟨k.val, heq ▸ k.isLt⟩)
        else false
  have hL_id_slice : ∀ n : Nat, L_id (2 ^ n + n) = prgEncodedSlice (ℓ := 2 ^ n) (n := n) id := by
    intro n
    funext u
    dsimp only [L_id]
    split
    · rename_i hnone; rw [hfind_hit n] at hnone; cases hnone
    · rename_i n' hsome
      rw [hfind_hit n] at hsome; injection hsome with hn; subst hn
      simp only [↓reduceDIte]
  let prgLaw : UniformQuantumPRGLaw F (R := Int) := {
    υ := 1
    hυ := Nat.le_refl 1
    prg_from_pspace_hard := fun _ _ _ _ ε _ _ _ hε_nn _ _ =>
      ⟨L_id, trivial, fun N0 => ⟨2 ^ N0, N0, id, by have := Nat.two_pow_pos N0; omega, hL_id_slice N0, fun D => by
        unfold IsPRGSecureAgainst
        change le (natCast (2 ^ 2 ^ N0) * cubeSum D.accProb -
            natCast (2 ^ 2 ^ N0) * cubeSum D.accProb) (natCast (2 ^ 2 ^ N0 * 2 ^ 2 ^ N0) * ε)
        rw [CommRingOps.sub_self]
        exact mul_nonneg (natCast_nonneg _) hε_nn⟩⟩
  }
  -- Constructive `QuantumLearnerFamily` over `Int` with `α_yes = 4, β_no = 0, ε = 1, ρ = 1/2`
  let isNotAllTrue (M : Nat) (v : Fin M → Bool) : Bool :=
    !((List.finRange M).all (fun i => v i))
  have hnotAllTrue_count : ∀ M : Nat, 1 ≤ M →
      2 ^ M ≤ 2 * ((allBoolVecs M).filter (isNotAllTrue M)).length := by
    intro M hM
    have hpart : ∀ (L : List (Fin M → Bool)) (p : (Fin M → Bool) → Bool),
        (L.filter (fun x => !(p x))).length + (L.filter p).length = L.length := by
      intro L p; induction L with
      | nil => rfl
      | cons a as ih => cases hpa : p a <;> simp [List.filter, hpa] <;> omega
    let allT : (Fin M → Bool) → Bool := fun v => (List.finRange M).all (fun i => v i)
    have hsum := hpart (allBoolVecs M) allT
    rw [length_allBoolVecs M] at hsum
    have hallT_iff : ∀ v : Fin M → Bool, allT v = true ↔ v = (fun _ => true) := by
      intro v; unfold allT
      simp only [List.all_eq_true, List.mem_finRange, true_implies]
      exact ⟨fun h => funext h, fun h i => by rw [h]⟩
    have hfilter_nil : ∀ (a : Fin M → Bool), allT a = true →
        ∀ L : List (Fin M → Bool), a ∉ L → L.filter allT = [] := by
      intro a ha L
      have ha_eq : a = (fun _ => true) := (hallT_iff a).mp ha
      induction L with
      | nil => intro _; rfl
      | cons b bs ihb =>
          intro hnot
          cases hb : allT b with
          | false =>
              simp only [List.filter, hb]
              exact ihb (fun hm => hnot (List.mem_cons_of_mem b hm))
          | true =>
              have hb_eq : b = (fun _ => true) := (hallT_iff b).mp hb
              rw [← hb_eq] at ha_eq
              exact absurd (ha_eq ▸ List.mem_cons_self ..) hnot
    have huniq : ((allBoolVecs M).filter allT).length ≤ 1 := by
      have hnd := nodup_allBoolVecs M
      have haux : ∀ L : List (Fin M → Bool), L.Nodup → (L.filter allT).length ≤ 1 := by
        intro L hL; induction L with
        | nil => simp
        | cons a as ih =>
            rw [List.nodup_cons] at hL
            cases ha : allT a with
            | false => simp only [List.filter, ha]; exact ih hL.2
            | true =>
                simp [List.filter, ha, hfilter_nil a ha as hL.1]
      exact haux (allBoolVecs M) hnd
    have h2M : 2 ≤ 2 ^ M := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) hM
    show 2 ^ M ≤ 2 * ((allBoolVecs M).filter (fun v => !(allT v))).length
    omega
  let learnFam : QuantumLearnerFamily F (R := Int) := {
    α_yes := 4
    β_no := 0
    ε := 1
    ρ_num := 1
    ρ_den := 2
    hα_nn := Or.inl (by decide)
    hε_nn := Or.inl (by decide)
    hgap := by decide
    learner_to_natprop := fun _ n => {
      accProb := fun tt => if isNotAllTrue (2 ^ n) tt then 4 else 0
      isDense := isNotAllTrue (2 ^ n)
      accProb_nonneg := fun tt => by
        cases isNotAllTrue (2 ^ n) tt
        · exact le_refl 0
        · exact Or.inl (by decide)
      accepts_dense := fun tt h => by rw [h]; exact le_refl 4
      rejects_easy := fun tt heasy => by
        have htrue : ∀ i : Fin (2 ^ n), tt i = true := fun i => by
          have := congrFun heasy (basisBits i)
          rwa [basisIndex_basisBits] at this
        have hfalse : isNotAllTrue (2 ^ n) tt = false := by
          unfold isNotAllTrue
          have : (List.finRange (2 ^ n)).all (fun i => tt i) = true := by
            simp only [List.all_eq_true, List.mem_finRange, true_implies]
            exact htrue
          rw [this]; rfl
        rw [hfalse]; exact le_refl 0
      density_bound := by
        rw [Nat.one_mul, Nat.mul_comm]
        exact hnotAllTrue_count (2 ^ n) (Nat.two_pow_pos n)
    }
  }
  exact ⟨Lang, F, ⟨prgLaw⟩, ⟨learnFam⟩⟩

end AGG21WinWin

end PvPCore
