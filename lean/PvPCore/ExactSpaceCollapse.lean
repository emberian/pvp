/-
  PvPCore/ExactSpaceCollapse.lean
  Exact (`δ = 0`) clean oracle synthesis primitives, Wiener-Khinchin bent-shift orthogonality,
  exact catalytic basis-state convexity & affine-matrix obstructions, and the exact `k`-design
  frame-potential impostor hierarchy up to the universal `d ≥ 3` 4-design barrier.

  1. Chebyshev-`T₃` Oblivious Amplitude Amplification & Uncomputed Phase Cancellation:
     Over any `CommRingOps R`, the 3-round oblivious amplitude-amplification operator
     `Q = -W R₀ Wᵀ R₀ W` on `span{|0^m⟩, |⊥⟩}` preserves orthogonality (`Qᵀ Q = I₂`) when
     `α² + β² = 1` and acts on `|0^m⟩` with target amplitude `(3 - 4α²)α` and orthogonal
     leakage `(1 - 4α²)β`. Conjugating `C_{|0⟩}(Z)` on `input ⊗ ancilla` by `I₂ ⊗ U`
     cancels both `+1` and `-1` signs via `(±1)² = +1`, yielding exact `Z ⊗ |0⟩` (with zero
     global phase and zero ancilla garbage) at `4α² = 1` (`|α| = 1/2` or `|α| = 1`) and
     exact `I₂ ⊗ |0⟩` at `α = 0`.
  2. Wiener-Khinchin Bent-Shift Orthogonality & Translation-Phase Duality:
     Constructive (Choice-free) proof over `Int` that if `f_hat : (Fin m → Bool) → Int`
     satisfies `(f_hat y)² = 1` for all `y` (bentness), then the phase-shifted dual
     `g_s(y) = (-1)^{s · y} f_hat(y)` has exact Forrelation sum `2^m` at `s = 0^m` and `0`
     for every nonzero shift `s ≠ 0^m`, together with the XOR-translation Fourier identity
     `walshCoeff (fun x => f (xorVec x t)) y = walshChar y t * walshCoeff f y`.
  3. Exact-to-Exact (`δ = 0, δ' = 0`) Catalytic Convexity & Degree-1 DJ Obstruction:
     Over any `LinearOrderedCommRing R`, if `0 ≤ p_τ ≤ 1` for all `τ : Fin M`, then
     `∑_τ p_τ = M ↔ ∀ τ, p_τ = 1` and `∑_τ p_τ = 0 ↔ ∀ τ, p_τ = 0`; moreover no degree-1
     symmetric diagonal matrix family can match `Z ⊗ I` on balanced inputs and `±I` on both
     constant inputs (`+1^N` and `-1^N`).
  4. Exact `k`-Design Frame Potential Impostor Hierarchy & 4-Design Barrier:
     Exact cleared-denominator frame potential and stabilizer moment identities across:
     - `k = 1` impostor (`n`-qubit Pauli group `P_n`: `F₁ = 1`, snaps at `F₂ = 4^n > 2`);
     - `k = 2` impostor (`r = 6` qutrit Clifford `PCl₁(3)`, order `216`: `F₁ = 1, F₂ = 2`,
       snaps at `F₃ = 7 > 6, F₄ = 40 > 24`, and `m ≥ 2` qutrit Clifford `1, 2, 8, 80`);
     - `k = 3` impostors (`n`-qubit stabilizer states `∏_{i=0}^{k-2}(2^i + 1)` over
       `2^n ∏_{i=0}^{k-2}(2^n + 2^i)`: exact match to Haar at `k = 1, 2, 3`, snapping strictly
       above Haar by `6(2^n - 1) > 0` at `k = 4` for every `n ≥ 1` with asymptotic limit
       `F₄ = 30 > 24` (Haar 4th moment `24`); 2-qubit `PCl₂(2)` order `11,520` at `F₄ = 29`; Witting
       `PSp(4, F₃)` order `25,920` in `d = 4` at `F₁..₄ = 1, 2, 6, 25 = 24 + 1`);
     - `d = 2` exceptional ceiling: binary octahedral `2O = PCl₁(2)` (`F₁..₄ = 1, 2, 5, 15`)
       and binary icosahedral `2I ⊂ SU(2)` over `Z[φ]`: exact unitary **5-design** matching
       Catalan Haar moments `C₁..₅ = 1, 2, 5, 14, 42` in `Z[φ]` and snapping by `+1` at
       `k = 6` (`F₆(2I) = 133 > 132 = C₆`).
  5. Two-Rung Total/Exact Separation, Bent Hyperplane Vanishing, & 4-Query `DQC₁` Self-Duality Trap:
     - Rung 1 (`URASC(0, 1/6)` on total `Dictator₀`): 1-query exact (`δ = 0`) clean ancilla
       restoration `ctrlDiag_clean_zero_exact` on all `{-1, 1}^N` vs. `N ≤ 12 T · 2^s`
       catalytic lower bound `dictator_sensitivity_tradeoff`.
     - Directional-derivative bent Walsh hyperplane vanishing `bent_deriv_walsh_vanishes_off_hyperplane`:
       whenever `dotBool z w = true`, `∑_x χ_w(x) f(x ⊕ z) f(x) = 0`.
     - 4-query `DQC₁` self-dual trace identity `dqc1_four_query_self_dual_trace` &
       `dqc1_self_dual_bent_shift_leak`: for flat-magnitude symmetric Hadamard `H` with `H² = cN · I`
       and `V = H D_g H D_f H`, `Tr(V²) = cN² h_sq (∑_x f(x) g(x))²`, certifying why unmasked
       self-dual bent seeds leak `(2^m)²` in 4 `DQC₁` queries prior to contragredient `GL(m, F₂)` masking.
-/

import PvPCore.SensitivityBounds
import PvPCore.CatalyticMonogamy
import PvPCore.ZPhi
import PvPCore.TotalSearchMQ

namespace PvPCore

/-! ### Part 1: Chebyshev-`T₃` Oblivious Amplitude Amplification & Phase Cancellation -/

section ChebyshevT3

open CommRingOps

variable {R : Type} [CommRingOps R]

/-- Amplified target amplitude `(3 - 4α²)α = -T₃(α)` of `-W R₀ Wᵀ R₀ W |0^m⟩` along `|0^m⟩`. -/
def chebyshev_T3_amp_coeff (α : R) : R :=
  (intCast 3 - intCast 4 * (α * α)) * α

/-- Orthogonal leakage amplitude `(1 - 4α²)β` of `-W R₀ Wᵀ R₀ W |0^m⟩` along `|⊥⟩`. -/
def chebyshev_T3_orth_coeff (α β : R) : R :=
  (1 - intCast 4 * (α * α)) * β

/-- Norm preservation: whenever `α² + β² = 1`, the amplified state still has unit squared norm. -/
theorem chebyshev_T3_unit_norm {α β : R} (hunit : α * α + β * β = 1) :
    chebyshev_T3_amp_coeff α * chebyshev_T3_amp_coeff α +
      chebyshev_T3_orth_coeff α β * chebyshev_T3_orth_coeff α β = 1 := by
  unfold chebyshev_T3_amp_coeff chebyshev_T3_orth_coeff
  have hβ : β * β = 1 - α * α := by
    rw [← hunit]; poly_ring_r
  calc ((intCast 3 - intCast 4 * (α * α)) * α) * ((intCast 3 - intCast 4 * (α * α)) * α) +
        ((1 - intCast 4 * (α * α)) * β) * ((1 - intCast 4 * (α * α)) * β)
      = (intCast 3 - intCast 4 * (α * α)) * (intCast 3 - intCast 4 * (α * α)) * (α * α) +
        (1 - intCast 4 * (α * α)) * (1 - intCast 4 * (α * α)) * (β * β) := by poly_ring_r
    _ = (intCast 3 - intCast 4 * (α * α)) * (intCast 3 - intCast 4 * (α * α)) * (α * α) +
        (1 - intCast 4 * (α * α)) * (1 - intCast 4 * (α * α)) * (1 - α * α) := by rw [hβ]
    _ = 1 := by poly_ring_r

/-- Plateaued YES locus (`4α² = 1`, i.e., `α = ±1/2`): the orthogonal leakage vanishes
    identically (`δ = 0`) and the target amplitude `σ = (3 - 4α²)α = 2α` satisfies `σ² = 1`. -/
theorem chebyshev_T3_at_quarter_sq {α : R} (β : R) (hquarter : intCast 4 * (α * α) = 1) :
    chebyshev_T3_amp_coeff α * chebyshev_T3_amp_coeff α = 1 ∧
      chebyshev_T3_orth_coeff α β = 0 := by
  unfold chebyshev_T3_amp_coeff chebyshev_T3_orth_coeff
  rw [hquarter]
  refine ⟨?_, ?_⟩
  · calc ((intCast 3 - 1) * α) * ((intCast 3 - 1) * α)
        = intCast 4 * (α * α) := by poly_ring_r
      _ = 1 := hquarter
  · poly_ring_r

/-- Plateaued NO locus (`α = 0`): the target amplitude along `|0^m⟩` remains identically `0`. -/
theorem chebyshev_T3_at_zero (β : R) :
    chebyshev_T3_amp_coeff (0 : R) = 0 ∧ chebyshev_T3_orth_coeff (0 : R) β = β := by
  unfold chebyshev_T3_amp_coeff chebyshev_T3_orth_coeff
  refine ⟨by poly_ring_r, by poly_ring_r⟩

/-- Reflection `R₀ = 2|0⟩⟨0| - I₂ = diag(1, -1)` on the 2D subspace `span{|0^m⟩, |⊥⟩}`. -/
def r0SubMat : Mat 2 2 R :=
  fun i j => match i.val, j.val with
    | 0, 0 => 1
    | 1, 1 => -1
    | _, _ => 0

/-- 2D subspace action `W = [[α, -β], [β, α]]` mapping `|0^m⟩ ↦ α|0^m⟩ + β|⊥⟩`. -/
def wSubMat (α β : R) : Mat 2 2 R :=
  fun i j => match i.val, j.val with
    | 0, 0 => α
    | 0, 1 => -β
    | 1, 0 => β
    | 1, 1 => α
    | _, _ => 0

/-- Three-round oblivious amplitude-amplification matrix `Q = -W R₀ Wᵀ R₀ W` on `span{|0^m⟩, |⊥⟩}`. -/
def chebyshevT3Mat (α β : R) : Mat 2 2 R :=
  matNeg (matMul (wSubMat α β)
    (matMul r0SubMat (matMul (transpose (wSubMat α β)) (matMul r0SubMat (wSubMat α β)))))

private theorem fin2_sum {f : Fin 2 → R} : finSum f = f 0 + f 1 := by
  show (0 + f 0) + f 1 = f 0 + f 1
  rw [zero_add]

private theorem fin4_sum {f : Fin 4 → R} : finSum f = ((f 0 + f 1) + f 2) + f 3 := by
  show ((((0 + f 0) + f 1) + f 2) + f 3) = ((f 0 + f 1) + f 2) + f 3
  rw [zero_add]

/-- Exact column-0 decomposition of `Q = -W R₀ Wᵀ R₀ W`: whenever `α² + β² = 1`,
    `Q |0^m⟩ = ((3 - 4α²)α) |0^m⟩ + ((1 - 4α²)β) |⊥⟩`. -/
theorem chebyshevT3Mat_col0_decomp {α β : R} (hunit : α * α + β * β = 1) :
    chebyshevT3Mat α β 0 0 = chebyshev_T3_amp_coeff α ∧
      chebyshevT3Mat α β 1 0 = chebyshev_T3_orth_coeff α β := by
  have hβ : β * β = 1 - α * α := by rw [← hunit]; poly_ring_r
  unfold chebyshevT3Mat chebyshev_T3_amp_coeff chebyshev_T3_orth_coeff
  simp only [matNeg, matMul, transpose, fin2_sum, wSubMat, r0SubMat, Fin.val_zero, Fin.val_one]
  refine ⟨?_, ?_⟩
  · calc -(α * (1 * (α * (1 * α + 0 * β) + β * (0 * α + -1 * β)) +
          0 * (-β * (1 * α + 0 * β) + α * (0 * α + -1 * β))) +
          -β * (0 * (α * (1 * α + 0 * β) + β * (0 * α + -1 * β)) +
          -1 * (-β * (1 * α + 0 * β) + α * (0 * α + -1 * β))))
        = α * (intCast 3 * (β * β) - α * α) := by poly_ring_r
      _ = α * (intCast 3 * (1 - α * α) - α * α) := by rw [hβ]
      _ = (intCast 3 - intCast 4 * (α * α)) * α := by poly_ring_r
  · calc -(β * (1 * (α * (1 * α + 0 * β) + β * (0 * α + -1 * β)) +
          0 * (-β * (1 * α + 0 * β) + α * (0 * α + -1 * β))) +
          α * (0 * (α * (1 * α + 0 * β) + β * (0 * α + -1 * β)) +
          -1 * (-β * (1 * α + 0 * β) + α * (0 * α + -1 * β))))
        = β * (β * β - intCast 3 * (α * α)) := by poly_ring_r
      _ = β * ((1 - α * α) - intCast 3 * (α * α)) := by rw [hβ]
      _ = (1 - intCast 4 * (α * α)) * β := by poly_ring_r

theorem r0SubMat_orthogonal : matMul (transpose (r0SubMat (R := R))) r0SubMat = matId 2 := by
  funext ⟨i, hi⟩ ⟨j, hj⟩
  match i, j with
  | 0, 0 | 1, 1 =>
      simp only [matMul, transpose, matId, fin2_sum, r0SubMat, Fin.val_zero, Fin.val_one, ↓reduceIte]
      poly_ring_r
  | 0, 1 =>
      have hne : (⟨0, hi⟩ : Fin 2) ≠ ⟨1, hj⟩ := fun h => by cases h
      simp only [matMul, transpose, matId, fin2_sum, r0SubMat, Fin.val_zero, Fin.val_one, hne, ↓reduceIte]
      poly_ring_r
  | 1, 0 =>
      have hne : (⟨1, hi⟩ : Fin 2) ≠ ⟨0, hj⟩ := fun h => by cases h
      simp only [matMul, transpose, matId, fin2_sum, r0SubMat, Fin.val_zero, Fin.val_one, hne, ↓reduceIte]
      poly_ring_r
  | n + 2, _ => exact False.elim (Nat.not_lt_zero n (Nat.lt_of_add_lt_add_right hi))
  | _, n + 2 => exact False.elim (Nat.not_lt_zero n (Nat.lt_of_add_lt_add_right hj))

theorem wSubMat_orthogonal {α β : R} (hunit : α * α + β * β = 1) :
    matMul (transpose (wSubMat α β)) (wSubMat α β) = matId 2 := by
  funext ⟨i, hi⟩ ⟨j, hj⟩
  match i, j with
  | 0, 0 =>
      simp only [matMul, transpose, matId, fin2_sum, wSubMat, Fin.val_zero, Fin.val_one, ↓reduceIte]
      exact hunit
  | 0, 1 =>
      have hne : (⟨0, hi⟩ : Fin 2) ≠ ⟨1, hj⟩ := fun h => by cases h
      simp only [matMul, transpose, matId, fin2_sum, wSubMat, Fin.val_zero, Fin.val_one, hne, ↓reduceIte]
      poly_ring_r
  | 1, 0 =>
      have hne : (⟨1, hi⟩ : Fin 2) ≠ ⟨0, hj⟩ := fun h => by cases h
      simp only [matMul, transpose, matId, fin2_sum, wSubMat, Fin.val_zero, Fin.val_one, hne, ↓reduceIte]
      poly_ring_r
  | 1, 1 =>
      simp only [matMul, transpose, matId, fin2_sum, wSubMat, Fin.val_zero, Fin.val_one, ↓reduceIte]
      calc -β * -β + α * α = α * α + β * β := by poly_ring_r
        _ = 1 := hunit
  | n + 2, _ => exact False.elim (Nat.not_lt_zero n (Nat.lt_of_add_lt_add_right hi))
  | _, n + 2 => exact False.elim (Nat.not_lt_zero n (Nat.lt_of_add_lt_add_right hj))

theorem wSubMat_transpose_orthogonal {α β : R} (hunit : α * α + β * β = 1) :
    matMul (wSubMat α β) (transpose (wSubMat α β)) = matId 2 := by
  funext ⟨i, hi⟩ ⟨j, hj⟩
  match i, j with
  | 0, 0 =>
      simp only [matMul, transpose, matId, fin2_sum, wSubMat, Fin.val_zero, Fin.val_one, ↓reduceIte]
      calc α * α + -β * -β = α * α + β * β := by poly_ring_r
        _ = 1 := hunit
  | 0, 1 =>
      have hne : (⟨0, hi⟩ : Fin 2) ≠ ⟨1, hj⟩ := fun h => by cases h
      simp only [matMul, transpose, matId, fin2_sum, wSubMat, Fin.val_zero, Fin.val_one, hne, ↓reduceIte]
      poly_ring_r
  | 1, 0 =>
      have hne : (⟨1, hi⟩ : Fin 2) ≠ ⟨0, hj⟩ := fun h => by cases h
      simp only [matMul, transpose, matId, fin2_sum, wSubMat, Fin.val_zero, Fin.val_one, hne, ↓reduceIte]
      poly_ring_r
  | 1, 1 =>
      simp only [matMul, transpose, matId, fin2_sum, wSubMat, Fin.val_zero, Fin.val_one, ↓reduceIte]
      calc β * β + α * α = α * α + β * β := by poly_ring_r
        _ = 1 := hunit
  | n + 2, _ => exact False.elim (Nat.not_lt_zero n (Nat.lt_of_add_lt_add_right hi))
  | _, n + 2 => exact False.elim (Nat.not_lt_zero n (Nat.lt_of_add_lt_add_right hj))

private theorem matNeg_eq_scale_neg_one {m n : Nat} (A : Mat m n R) :
    matNeg A = matScale (-1) A := by
  funext i j; simp only [matNeg, matScale]; poly_ring_r

private theorem transpose_matNeg {m n : Nat} (A : Mat m n R) :
    transpose (matNeg A) = matNeg (transpose A) := rfl

/-- `Q = -W R₀ Wᵀ R₀ W` is orthogonal (`Qᵀ Q = I₂`) whenever `α² + β² = 1`. -/
theorem chebyshevT3Mat_orthogonal {α β : R} (hunit : α * α + β * β = 1) :
    matMul (transpose (chebyshevT3Mat α β)) (chebyshevT3Mat α β) = matId 2 := by
  unfold chebyshevT3Mat
  rw [transpose_matNeg, matNeg_eq_scale_neg_one, matNeg_eq_scale_neg_one,
    matMul_scale_left, matMul_scale_right]
  simp only [transpose_matMul, transpose_transpose]
  have h1 := wSubMat_orthogonal hunit
  have h2 := wSubMat_transpose_orthogonal hunit
  have hr := r0SubMat_orthogonal (R := R)
  calc matScale (-1) (matScale (-1)
        (matMul
          (matMul (matMul (matMul (matMul (transpose (wSubMat α β)) (transpose r0SubMat))
            (wSubMat α β)) (transpose r0SubMat)) (transpose (wSubMat α β)))
          (matMul (wSubMat α β) (matMul r0SubMat (matMul (transpose (wSubMat α β))
            (matMul r0SubMat (wSubMat α β)))))))
      = matScale (-1) (matScale (-1) (matId 2)) := by
          congr 2
          rw [matMul_assoc, matMul_assoc, matMul_assoc, matMul_assoc]
          rw [← matMul_assoc (transpose (wSubMat α β)) (wSubMat α β), h1, matMul_id_left]
          rw [← matMul_assoc (transpose r0SubMat) r0SubMat, hr, matMul_id_left]
          rw [← matMul_assoc (wSubMat α β) (transpose (wSubMat α β)), h2, matMul_id_left]
          rw [← matMul_assoc (transpose r0SubMat) r0SubMat, hr, matMul_id_left]
          exact h1
    _ = matId 2 := by
          funext i j; simp only [matScale, matId]; poly_ring_r

/-- `I₂ ⊗ U` on the 4-dimensional space `input (Fin 2) ⊗ ancilla (Fin 2)` in basis
    `(|0,0⟩, |0,1⟩, |1,0⟩, |1,1⟩)`. -/
def kronId2Left (U : Mat 2 2 R) : Mat 4 4 R :=
  fun i j => match i.val, j.val with
    | 0, 0 => U 0 0 | 0, 1 => U 0 1
    | 1, 0 => U 1 0 | 1, 1 => U 1 1
    | 2, 2 => U 0 0 | 2, 3 => U 0 1
    | 3, 2 => U 1 0 | 3, 3 => U 1 1
    | _, _ => 0

/-- Ancilla-zero controlled-`Z` gate `C_{|0⟩}(Z) = diag(1, 1, -1, 1)`: flips phase on `|1, 0⟩`. -/
def ctrlZeroZ4 : Mat 4 4 R :=
  fun i j => match i.val, j.val with
    | 0, 0 => 1
    | 1, 1 => 1
    | 2, 2 => -1
    | 3, 3 => 1
    | _, _ => 0

/-- Clean-ancilla conjugated unitary `(I₂ ⊗ Uᵀ) C_{|0⟩}(Z) (I₂ ⊗ U)`. -/
def cleanConjZ4 (U : Mat 2 2 R) : Mat 4 4 R :=
  matMul (kronId2Left (transpose U)) (matMul ctrlZeroZ4 (kronId2Left U))

/-- Phase-cancelling YES theorem (`(±1)² = +1`): if `U |0⟩ = σ |0⟩` with `σ² = 1` and zero
    `|⊥⟩` component (`U 1 0 = 0`), then `(I₂ ⊗ Uᵀ) C_{|0⟩}(Z) (I₂ ⊗ U)` maps `|0, 0⟩ ↦ +|0, 0⟩`
    and `|1, 0⟩ ↦ -|1, 0⟩` with **zero global phase** and **zero ancilla garbage**, regardless
    of whether `σ = +1` or `σ = -1`. -/
theorem cleanConjZ4_exact_phase_cancel {U : Mat 2 2 R}
    (hunit01 : (matMul (transpose U) U) 0 1 = 0)
    (hsq : U 0 0 * U 0 0 = 1) (horth : U 1 0 = 0) :
    cleanConjZ4 U 0 0 = 1 ∧ cleanConjZ4 U 1 0 = 0 ∧
      cleanConjZ4 U 2 0 = 0 ∧ cleanConjZ4 U 3 0 = 0 ∧
      cleanConjZ4 U 0 2 = 0 ∧ cleanConjZ4 U 1 2 = 0 ∧
      cleanConjZ4 U 2 2 = -1 ∧ cleanConjZ4 U 3 2 = 0 := by
  simp only [matMul, transpose, fin2_sum, horth] at hunit01
  have hu01 : U 0 1 = 0 := by
    calc U 0 1 = 1 * U 0 1 := (one_mul _).symm
      _ = (U 0 0 * U 0 0) * U 0 1 := by rw [hsq]
      _ = U 0 0 * (U 0 0 * U 0 1 + 0 * U 1 1) := by poly_ring_r
      _ = U 0 0 * 0 := by rw [hunit01]
      _ = 0 := mul_zero _
  unfold cleanConjZ4
  simp only [matMul, transpose, fin4_sum, kronId2Left, ctrlZeroZ4,
    show (0 : Fin 4).val = 0 from rfl, show (1 : Fin 4).val = 1 from rfl,
    show (2 : Fin 4).val = 2 from rfl, show (3 : Fin 4).val = 3 from rfl, horth, hu01]
  refine ⟨?_, by poly_ring_r, by poly_ring_r, by poly_ring_r,
    by poly_ring_r, by poly_ring_r, ?_, by poly_ring_r⟩
  · calc (((U 0 0 * (((1 * U 0 0 + 0 * 0) + 0 * 0) + 0 * 0) +
          0 * (((0 * U 0 0 + 1 * 0) + 0 * 0) + 0 * 0)) +
          0 * (((0 * U 0 0 + 0 * 0) + -1 * 0) + 0 * 0)) +
          0 * (((0 * U 0 0 + 0 * 0) + 0 * 0) + 1 * 0))
        = U 0 0 * U 0 0 := by poly_ring_r
      _ = 1 := hsq
  · calc (((0 * (((1 * 0 + 0 * 0) + 0 * U 0 0) + 0 * 0) +
          0 * (((0 * 0 + 1 * 0) + 0 * U 0 0) + 0 * 0)) +
          U 0 0 * (((0 * 0 + 0 * 0) + -1 * U 0 0) + 0 * 0)) +
          0 * (((0 * 0 + 0 * 0) + 0 * U 0 0) + 1 * 0))
        = -(U 0 0 * U 0 0) := by poly_ring_r
      _ = -1 := by rw [hsq]

/-- Orthogonal NO theorem (`U 0 0 = 0` and `Uᵀ U = I₂`): when `U |0⟩ ⊥ |0⟩`, `C_{|0⟩}(Z)` never
    fires and `Uᵀ` restores the ancilla exactly, mapping `|0, 0⟩ ↦ +|0, 0⟩` and `|1, 0⟩ ↦ +|1, 0⟩`. -/
theorem cleanConjZ4_exact_orth_identity {U : Mat 2 2 R}
    (hunit00 : (matMul (transpose U) U) 0 0 = 1)
    (hunit10 : (matMul (transpose U) U) 1 0 = 0)
    (hz : U 0 0 = 0) :
    cleanConjZ4 U 0 0 = 1 ∧ cleanConjZ4 U 1 0 = 0 ∧
      cleanConjZ4 U 2 0 = 0 ∧ cleanConjZ4 U 3 0 = 0 ∧
      cleanConjZ4 U 0 2 = 0 ∧ cleanConjZ4 U 1 2 = 0 ∧
      cleanConjZ4 U 2 2 = 1 ∧ cleanConjZ4 U 3 2 = 0 := by
  simp only [matMul, transpose, fin2_sum, hz] at hunit00 hunit10
  unfold cleanConjZ4
  simp only [matMul, transpose, fin4_sum, kronId2Left, ctrlZeroZ4,
    show (0 : Fin 4).val = 0 from rfl, show (1 : Fin 4).val = 1 from rfl,
    show (2 : Fin 4).val = 2 from rfl, show (3 : Fin 4).val = 3 from rfl, hz]
  refine ⟨?_, ?_, by poly_ring_r, by poly_ring_r, by poly_ring_r, by poly_ring_r, ?_, ?_⟩
  · calc (((0 * (((1 * 0 + 0 * U 1 0) + 0 * 0) + 0 * 0) +
          U 1 0 * (((0 * 0 + 1 * U 1 0) + 0 * 0) + 0 * 0)) +
          0 * (((0 * 0 + 0 * U 1 0) + -1 * 0) + 0 * 0)) +
          0 * (((0 * 0 + 0 * U 1 0) + 0 * 0) + 1 * 0))
        = 0 * 0 + U 1 0 * U 1 0 := by poly_ring_r
      _ = 1 := hunit00
  · calc (((U 0 1 * (((1 * 0 + 0 * U 1 0) + 0 * 0) + 0 * 0) +
          U 1 1 * (((0 * 0 + 1 * U 1 0) + 0 * 0) + 0 * 0)) +
          0 * (((0 * 0 + 0 * U 1 0) + -1 * 0) + 0 * 0)) +
          0 * (((0 * 0 + 0 * U 1 0) + 0 * 0) + 1 * 0))
        = U 0 1 * 0 + U 1 1 * U 1 0 := by poly_ring_r
      _ = 0 := hunit10
  · calc (((0 * (((1 * 0 + 0 * 0) + 0 * 0) + 0 * U 1 0) +
          0 * (((0 * 0 + 1 * 0) + 0 * 0) + 0 * U 1 0)) +
          0 * (((0 * 0 + 0 * 0) + -1 * 0) + 0 * U 1 0)) +
          U 1 0 * (((0 * 0 + 0 * 0) + 0 * 0) + 1 * U 1 0))
        = 0 * 0 + U 1 0 * U 1 0 := by poly_ring_r
      _ = 1 := hunit00
  · calc (((0 * (((1 * 0 + 0 * 0) + 0 * 0) + 0 * U 1 0) +
          0 * (((0 * 0 + 1 * 0) + 0 * 0) + 0 * U 1 0)) +
          U 0 1 * (((0 * 0 + 0 * 0) + -1 * 0) + 0 * U 1 0)) +
          U 1 1 * (((0 * 0 + 0 * 0) + 0 * 0) + 1 * U 1 0))
        = U 0 1 * 0 + U 1 1 * U 1 0 := by poly_ring_r
      _ = 0 := hunit10

/-- Combined Chebyshev-`T₃` exact clean phase implementation theorem:
    `cleanConjZ4 (chebyshevT3Mat α β)` implements `Z ⊗ |0⟩` with zero error and zero global
    phase at `4α² = 1` (`α = ±1/2`), and `I₂ ⊗ |0⟩` with zero error at `α = 0, β² = 1`. -/
theorem chebyshev_T3_exact_amplification_yes {α β : R}
    (hunit : α * α + β * β = 1) (hquarter : intCast 4 * (α * α) = 1) :
    cleanConjZ4 (chebyshevT3Mat α β) 0 0 = 1 ∧
      cleanConjZ4 (chebyshevT3Mat α β) 1 0 = 0 ∧
      cleanConjZ4 (chebyshevT3Mat α β) 2 2 = -1 ∧
      cleanConjZ4 (chebyshevT3Mat α β) 3 2 = 0 := by
  have horthMat := chebyshevT3Mat_orthogonal hunit
  have hu01 : (matMul (transpose (chebyshevT3Mat α β)) (chebyshevT3Mat α β)) 0 1 = 0 := by
    rw [horthMat]; rfl
  obtain ⟨h00, h10⟩ := chebyshevT3Mat_col0_decomp hunit
  obtain ⟨hsq, horth⟩ := chebyshev_T3_at_quarter_sq β hquarter
  have hsq' : chebyshevT3Mat α β 0 0 * chebyshevT3Mat α β 0 0 = 1 := by rw [h00]; exact hsq
  have horth' : chebyshevT3Mat α β 1 0 = 0 := by rw [h10]; exact horth
  obtain ⟨c00, c10, _, _, _, _, c22, c32⟩ := cleanConjZ4_exact_phase_cancel hu01 hsq' horth'
  exact ⟨c00, c10, c22, c32⟩

theorem chebyshev_T3_exact_amplification_no {β : R} (hβ : β * β = 1) :
    cleanConjZ4 (chebyshevT3Mat (0 : R) β) 0 0 = 1 ∧
      cleanConjZ4 (chebyshevT3Mat (0 : R) β) 1 0 = 0 ∧
      cleanConjZ4 (chebyshevT3Mat (0 : R) β) 2 2 = 1 ∧
      cleanConjZ4 (chebyshevT3Mat (0 : R) β) 3 2 = 0 := by
  have hunit : (0 : R) * 0 + β * β = 1 := by rw [zero_mul, zero_add]; exact hβ
  have horthMat := chebyshevT3Mat_orthogonal hunit
  obtain ⟨h00, _⟩ := chebyshevT3Mat_col0_decomp hunit
  obtain ⟨hz0, _⟩ := chebyshev_T3_at_zero β
  have hz : chebyshevT3Mat (0 : R) β 0 0 = 0 := by rw [h00]; exact hz0
  have hu00 : (matMul (transpose (chebyshevT3Mat (0 : R) β)) (chebyshevT3Mat (0 : R) β)) 0 0 = 1 := by
    rw [horthMat]; rfl
  have hu10 : (matMul (transpose (chebyshevT3Mat (0 : R) β)) (chebyshevT3Mat (0 : R) β)) 1 0 = 0 := by
    rw [horthMat]; rfl
  obtain ⟨c00, c10, _, _, _, _, c22, c32⟩ := cleanConjZ4_exact_orth_identity hu00 hu10 hz
  exact ⟨c00, c10, c22, c32⟩

end ChebyshevT3

/-! ### Part 2: Wiener-Khinchin Bent-Shift Orthogonality & Translation-Phase Duality -/

section BentShift

open CommRingOps

/-- Constructive (Choice-free) witness extraction: every nonzero bit-vector `s : Fin m → Bool`
    has an explicit coordinate `i : Fin m` with `s i = true`. -/
theorem exists_bit_true_of_ne_zero :
    ∀ {m : Nat} {s : Fin m → Bool}, s ≠ (fun _ => false) → ∃ i : Fin m, s i = true
  | 0, s, hne => absurd (funext fun k => k.elim0) hne
  | m + 1, s, hne => by
      cases hs : s (Fin.last m) with
      | true => exact ⟨Fin.last m, hs⟩
      | false =>
          have hpre : (fun j : Fin m => s j.castSucc) ≠ (fun _ => false) := by
            intro heq
            apply hne
            funext k
            refine Fin.lastCases hs (fun j => ?_) k
            exact congrFun heq j
          obtain ⟨j, hj⟩ := exists_bit_true_of_ne_zero hpre
          exact ⟨j.castSucc, hj⟩

/-- Character orthogonality along coordinate `i` when `s i = true`: flipping bit `i` negates
    `walshChar s y`, so `cubeSum (walshChar s) = 0`. -/
theorem cubeSum_walshChar_eq_zero_of_bit_true {m : Nat} (s : Fin m → Bool) {i : Fin m}
    (hi : s i = true) : cubeSum (fun y => walshChar s y) = 0 := by
  have hflip := cubeSum_flip (fun y => walshChar s y) i
  have hneg : (fun y => walshChar s (flipBit y i)) = (fun y => -walshChar s y) := by
    funext y
    rw [walshChar_flip, hi]
    show (-1 : Int) * walshChar s y = -walshChar s y
    omega
  rw [hneg, cubeSum_neg] at hflip
  have hdouble : cubeSum (fun y => walshChar s y) + cubeSum (fun y => walshChar s y) = 0 := by
    calc cubeSum (fun y => walshChar s y) + cubeSum (fun y => walshChar s y)
        = -cubeSum (fun y => walshChar s y) + cubeSum (fun y => walshChar s y) := by rw [hflip]
      _ = 0 := CommRingOps.neg_add _
  exact eq_zero_of_add_self_eq_zero hdouble

/-- Every nonzero character `s ≠ 0^m` sums to `0` over `{0,1}^m`. -/
theorem cubeSum_walshChar_eq_zero_of_ne_zero {m : Nat} {s : Fin m → Bool}
    (hne : s ≠ (fun _ => false)) : cubeSum (fun y => walshChar s y) = 0 := by
  obtain ⟨i, hi⟩ := exists_bit_true_of_ne_zero hne
  exact cubeSum_walshChar_eq_zero_of_bit_true s hi

private theorem finSum_nat_const_zero : ∀ m : Nat, finSum (fun _ : Fin m => (0 : Nat)) = 0
  | 0 => rfl
  | m + 1 => by simp only [finSum, finSum_nat_const_zero m]

theorem walshChar_zero_left {m : Nat} (y : Fin m → Bool) :
    walshChar (fun _ => false) y = 1 := by
  unfold walshChar andCount
  have hz : finSum (fun k : Fin m => if (false && y k) then 1 else 0) = 0 :=
    finSum_nat_const_zero m
  rw [hz]; rfl

theorem cubeSum_const_one : ∀ m : Nat, cubeSum (fun _ : Fin m → Bool => (1 : Int)) = 2 ^ m
  | 0 => rfl
  | m + 1 => by
      simp only [cubeSum, cubeSum_const_one m]
      rw [Int.pow_succ]
      omega

/-- Phase-shifted dual function `g_s(y) = (-1)^{s · y} f_hat(y)`. -/
def bentShiftDual {m : Nat} (f_hat : BoolCubeFn m) (s : Fin m → Bool) : BoolCubeFn m :=
  fun y => walshChar s y * f_hat y

/-- **Wiener-Khinchin Bent-Shift Orthogonality (`NO` case)**: if `f_hat : (Fin m → Bool) → Int`
    is bent in dual form (`f_hat y * f_hat y = 1` for all `y`), then for every nonzero shift
    `s ≠ 0^m`, the unnormalized Forrelation inner product `∑_y f_hat(y) g_s(y)` vanishes
    identically (`δ = 0` exact orthogonality). -/
theorem bent_shift_forrelation_zero {m : Nat} (f_hat : BoolCubeFn m)
    (hbent : ∀ y : Fin m → Bool, f_hat y * f_hat y = 1)
    {s : Fin m → Bool} (hs : s ≠ (fun _ => false)) :
    cubeSum (fun y => f_hat y * bentShiftDual f_hat s y) = 0 := by
  have hcongr : (fun y => f_hat y * bentShiftDual f_hat s y) = (fun y => walshChar s y) := by
    funext y
    unfold bentShiftDual
    calc f_hat y * (walshChar s y * f_hat y)
        = walshChar s y * (f_hat y * f_hat y) := by poly_ring_r
      _ = walshChar s y * 1 := by rw [hbent y]
      _ = walshChar s y := Int.mul_one _
  rw [hcongr]
  exact cubeSum_walshChar_eq_zero_of_ne_zero hs

/-- **Wiener-Khinchin Bent-Shift (`YES` case)**: at `s = 0^m`, `∑_y f_hat(y) g_0(y) = 2^m`
    (so normalized `Φ = +1`, and `-1` for `-g_0`). -/
theorem bent_shift_forrelation_yes {m : Nat} (f_hat : BoolCubeFn m)
    (hbent : ∀ y : Fin m → Bool, f_hat y * f_hat y = 1) :
    cubeSum (fun y => f_hat y * bentShiftDual f_hat (fun _ => false) y) = 2 ^ m := by
  have hcongr : (fun y => f_hat y * bentShiftDual f_hat (fun _ => false) y) =
      (fun _ => (1 : Int)) := by
    funext y
    unfold bentShiftDual
    rw [walshChar_zero_left, Int.one_mul, hbent y]
  rw [hcongr, cubeSum_const_one]

/-- Pointwise XOR shift `x ⊕ t` on `{0,1}^m`. -/
def xorVec {m : Nat} (x t : Fin m → Bool) : Fin m → Bool :=
  fun k => xor (x k) (t k)

theorem xorVec_bsnoc {m : Nat} (x t : Fin m → Bool) (bx bt : Bool) :
    xorVec (bsnoc x bx) (bsnoc t bt) = bsnoc (xorVec x t) (xor bx bt) := by
  funext k
  refine Fin.lastCases ?_ (fun j => ?_) k
  · simp [xorVec, bsnoc_last]
  · simp [xorVec, bsnoc_castSucc]

/-- Reindexing `cubeSum` by any XOR translation `x ↦ x ⊕ t` leaves the sum unchanged. -/
theorem cubeSum_xorShift {R : Type} [CommRingOps R] :
    ∀ {m : Nat} (g : (Fin m → Bool) → R) (t : Fin m → Bool),
      cubeSum (fun x => g (xorVec x t)) = cubeSum g
  | 0, g, t => by
      show g (xorVec (fun k => k.elim0) t) = g (fun k => k.elim0)
      congr 1; funext k; exact k.elim0
  | m + 1, g, t => by
      let t' : Fin m → Bool := fun j => t j.castSucc
      have ht : t = bsnoc t' (t (Fin.last m)) := (bsnoc_eta t).symm
      rw [ht]
      simp only [cubeSum, xorVec_bsnoc]
      cases t (Fin.last m) with
      | false =>
          simp only [Bool.xor_false]
          rw [cubeSum_xorShift (fun x => g (bsnoc x false)) t',
            cubeSum_xorShift (fun x => g (bsnoc x true)) t']
      | true =>
          simp only [Bool.xor_true, Bool.not_false, Bool.not_true]
          rw [cubeSum_xorShift (fun x => g (bsnoc x true)) t',
            cubeSum_xorShift (fun x => g (bsnoc x false)) t', CommRingOps.add_comm]

theorem xorVec_involutive {m : Nat} (x t : Fin m → Bool) :
    xorVec (xorVec x t) t = x := by
  funext k; unfold xorVec; cases x k <;> cases t k <;> rfl

theorem andCount_symm {m : Nat} (S x : Fin m → Bool) :
    andCount S x = andCount x S := by
  unfold andCount
  exact finSum_nat_congr (fun k => by rw [Bool.and_comm])

theorem walshChar_symm {m : Nat} (S x : Fin m → Bool) :
    walshChar S x = walshChar x S := by
  unfold walshChar; rw [andCount_symm]

theorem walshChar_xor_right {m : Nat} (y x t : Fin m → Bool) :
    walshChar y (xorVec x t) = walshChar y x * walshChar y t := by
  rw [walshChar_symm y (xorVec x t), walshChar_symm y x, walshChar_symm y t]
  exact (walshChar_mul x t y).symm

/-- **Translation-Phase Duality**: translating a Boolean function `f` by `t` multiplies its
    Walsh-Fourier transform by `(-1)^{y · t}`, turning `(F_t, F̂_t) = (F_t, G_t)` YES instances
    into `(F_0, G_t)` NO instances by an input translation on `F` alone. -/
theorem walshCoeff_xorShift {m : Nat} (f : BoolCubeFn m) (t y : Fin m → Bool) :
    walshCoeff (fun x => f (xorVec x t)) y = walshChar y t * walshCoeff f y := by
  unfold walshCoeff
  dsimp only
  have h := cubeSum_xorShift (fun u => walshChar y (xorVec u t) * f u) t
  simp only [xorVec_involutive] at h
  rw [h, ← cubeSum_mul_left]
  congr 1
  funext u
  rw [walshChar_xor_right]
  poly_ring_r

end BentShift

/-! ### Part 3: Exact Catalytic Convexity (`URASC(0, 0)`) & Degree-1 DJ Obstruction -/

section ExactCatalyticConvexity

open CommRingOps LinearOrderedCommRing

variable {R : Type} [LinearOrderedCommRing R]

theorem finSum_const_one : ∀ M : Nat, finSum (fun _ : Fin M => (1 : R)) = natCast M
  | 0 => rfl
  | M + 1 => by
      simp only [finSum, finSum_const_one M, natCast_succ]

/-- Sum of nonnegative elements in a linearly ordered commutative ring vanishes iff every
    summand vanishes (Choice-free via `lt_trichotomy` and `finSum_pos_of_nonneg`). -/
theorem finSum_eq_zero_iff_forall_eq_zero_of_nonneg {M : Nat} {f : Fin M → R}
    (hnn : ∀ τ : Fin M, le 0 (f τ)) :
    finSum f = 0 ↔ ∀ τ : Fin M, f τ = 0 := by
  constructor
  · intro hsum τ
    rcases hnn τ with hpos | hz
    · have hgt := finSum_pos_of_nonneg hnn τ hpos
      rw [hsum] at hgt
      exact absurd hgt (lt_irrefl 0)
    · exact hz.symm
  · exact finSum_eq_zero

private theorem sub_nonneg_of_le {a b : R} (hab : le a b) : le 0 (b - a) := by
  rcases hab with hlt | heq
  · exact Or.inl ((sub_pos_iff b a).mpr hlt)
  · right; rw [heq, sub_self]

/-- **Exact Catalytic / `DQC_s` Basis-State Convexity (`URASC(0, 0)`)**:
    When each computational-basis catalyst state `|τ⟩` (`τ : Fin M`, `M = 2^c`) produces an
    acceptance probability `p τ ∈ [0, 1]`, the maximally-mixed average equals `1` (`∑_τ p τ = M`)
    iff **every single basis state** satisfies `p τ = 1`, and equals `0` (`∑_τ p τ = 0`) iff
    **every single basis state** satisfies `p τ = 0`. -/
theorem exact_catalytic_requires_every_basis_state {M : Nat} {p : Fin M → R}
    (h0 : ∀ τ : Fin M, le 0 (p τ)) (h1 : ∀ τ : Fin M, le (p τ) 1) :
    (finSum p = natCast M ↔ ∀ τ : Fin M, p τ = 1) ∧
      (finSum p = 0 ↔ ∀ τ : Fin M, p τ = 0) := by
  refine ⟨?_, finSum_eq_zero_iff_forall_eq_zero_of_nonneg h0⟩
  have hdiff_nn : ∀ τ : Fin M, le 0 (1 - p τ) := fun τ => sub_nonneg_of_le (h1 τ)
  have hzero_iff := finSum_eq_zero_iff_forall_eq_zero_of_nonneg hdiff_nn
  constructor
  · intro hsum τ
    have hsub : finSum (fun τ : Fin M => 1 - p τ) = 0 := by
      rw [finSum_sub, finSum_const_one, hsum, sub_self]
    have hτ := hzero_iff.mp hsub τ
    exact ((sub_eq_zero_iff 1 (p τ)).mp hτ).symm
  · intro hall
    rw [finSum_congr hall, finSum_const_one]

/-- **Degree-1 Symmetric Matrix Obstruction on Deutsch-Jozsa (`URASC(0, 0)` at `T = 1`)**:
    No degree-1 matrix polynomial `M(S) = C₀ + S · C₁` in `S = ∑_i x_i` can equal `Z ⊗ I`
    (eigenvalues `+1` on top block and `-1` on bottom block) at `S = 0` (Balanced) while
    simultaneously equaling scalar multiples `s_+ I` at `S = +N` (`+1^N`) and `s_- I` at
    `S = -N` (`-1^N`), because `M(+N) + M(-N) = 2 C₀` forces `+2 = s_+ + s_- = -2`. -/
theorem no_degree1_sym_matrix_dj (N c0_top c0_bot c1_top c1_bot s_pos s_neg : R)
    (hbal_top : c0_top = 1) (hbal_bot : c0_bot = -1)
    (hpos_top : c0_top + N * c1_top = s_pos)
    (hpos_bot : c0_bot + N * c1_bot = s_pos)
    (hneg_top : c0_top - N * c1_top = s_neg)
    (hneg_bot : c0_bot - N * c1_bot = s_neg) : False := by
  have hsum_top : (1 : R) + 1 = s_pos + s_neg := by
    calc (1 : R) + 1 = (c0_top + N * c1_top) + (c0_top - N * c1_top) := by
            rw [hbal_top]; poly_ring_r
      _ = s_pos + s_neg := by rw [hpos_top, hneg_top]
  have hsum_bot : (-1 : R) + -1 = s_pos + s_neg := by
    calc (-1 : R) + -1 = (c0_bot + N * c1_bot) + (c0_bot - N * c1_bot) := by
            rw [hbal_bot]; poly_ring_r
      _ = s_pos + s_neg := by rw [hpos_bot, hneg_bot]
  have htwo_eq : ((1 : R) + 1) + ((1 : R) + 1) = 0 := by
    calc ((1 : R) + 1) + ((1 : R) + 1)
        = (s_pos + s_neg) - ((-1 : R) + -1) := by rw [← hsum_top]; poly_ring_r
      _ = (s_pos + s_neg) - (s_pos + s_neg) := by rw [hsum_bot]
      _ = 0 := sub_self _
  have htwo_pos : (0 : R) < (1 : R) + 1 := add_pos zero_lt_one zero_lt_one
  have hfour_pos : (0 : R) < ((1 : R) + 1) + ((1 : R) + 1) := add_pos htwo_pos htwo_pos
  rw [htwo_eq] at hfour_pos
  exact lt_irrefl 0 hfour_pos

end ExactCatalyticConvexity

/-! ### Part 4: Exact `k`-Design Frame Potential Impostor Hierarchy & 4-Design Barrier -/

section ImpostorCartography

/-- **`k = 1` Impostor (`n`-qubit Projective Pauli Group `P_n`, order `4^n`)**:
    `pauliFrameSum n k = ∑_{[P] ∈ P_n} |Tr(P)|^{2k} = (2^n)^{2k}` (since the identity has
    `|Tr(I)|² = 4^n` and all `4^n - 1` non-identity Paulis are traceless). -/
def pauliFrameSum (n k : Nat) : Nat := (2 ^ n) ^ (2 * k)

private theorem two_pow_sq_eq_four_pow : ∀ n : Nat, (2 ^ n) ^ 2 = 4 ^ n
  | 0 => rfl
  | n + 1 => by
      have ih := two_pow_sq_eq_four_pow n
      have hsq : ∀ x : Nat, x ^ 2 = x * x := fun x => by
        show (1 * x) * x = x * x; rw [Nat.one_mul]
      rw [hsq (2 ^ (n + 1)), show 2 ^ (n + 1) = 2 ^ n * 2 from rfl,
        show 4 ^ (n + 1) = 4 ^ n * 4 from rfl, ← ih, hsq (2 ^ n)]
      calc (2 ^ n * 2) * (2 ^ n * 2) = (2 ^ n * 2 ^ n) * (2 * 2) :=
              Nat.mul_mul_mul_comm _ _ _ _
        _ = (2 ^ n * 2 ^ n) * 4 := rfl

theorem pauli_exact_1design (n : Nat) : pauliFrameSum n 1 = 1 * 4 ^ n := by
  unfold pauliFrameSum
  rw [Nat.mul_one, Nat.one_mul, two_pow_sq_eq_four_pow]

theorem pauli_snaps_at_k2 {n : Nat} (hn : 1 ≤ n) :
    pauliFrameSum n 2 = 4 ^ n * 4 ^ n ∧ 2 * 4 ^ n < pauliFrameSum n 2 ∧ 2 < 2 ^ n + 1 := by
  unfold pauliFrameSum
  have hsq : ∀ x : Nat, x ^ 2 = x * x := fun x => by
    show (1 * x) * x = x * x; rw [Nat.one_mul]
  have hpow : (2 ^ n) ^ (2 * 2) = 4 ^ n * 4 ^ n := by
    show (((1 * 2 ^ n) * 2 ^ n) * 2 ^ n) * 2 ^ n = 4 ^ n * 4 ^ n
    rw [Nat.one_mul, Nat.mul_assoc (2 ^ n * 2 ^ n), ← hsq (2 ^ n), two_pow_sq_eq_four_pow]
  rw [hpow]
  have h2n : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
  have h4n : 4 ≤ 4 ^ n := by
    calc 4 = 4 ^ 1 := rfl
      _ ≤ 4 ^ n := Nat.pow_le_pow_right (by decide) hn
  have h4pos : 0 < 4 ^ n := by omega
  refine ⟨rfl, ?_, by omega⟩
  calc 2 * 4 ^ n < 4 * 4 ^ n := Nat.mul_lt_mul_of_pos_right (by decide) h4pos
    _ ≤ 4 ^ n * 4 ^ n := Nat.mul_le_mul_right (4 ^ n) h4n

/-- **`k = 2` Impostor (`r = 6` Potts / Single-Qutrit Clifford `PCl₁(3)` = Hesse Group, order `216`)**:
    Exact `|Tr(U)|²` conjugacy-class decomposition: `1` class of `|Tr|² = 9`, `24` of `|Tr|² = 3`,
    `135` of `|Tr|² = 1`, and `56` of `|Tr|² = 0` (`1 + 24 + 135 + 56 = 216`). -/
def qutritCl1FrameSum (k : Nat) : Nat :=
  9 ^ k + 24 * 3 ^ k + 135 * 1 ^ k + 56 * 0 ^ k

theorem r6_qutrit_cl1_impostor_moments :
    1 + 24 + 135 + 56 = 216 ∧
      qutritCl1FrameSum 1 = 216 * 1 ∧
      qutritCl1FrameSum 2 = 216 * 2 ∧
      qutritCl1FrameSum 3 = 216 * 7 ∧
      qutritCl1FrameSum 4 = 216 * 40 := by
  decide

/-- **`k = 3` Impostor (`n`-qubit Clifford Group `Cl_n(2)` & Stabilizer State Moments)**:
    Exact Kueng-Gross numerator `∏_{i=0}^{k-2}(2^i + 1)` (`1, 2, 6, 30` for `k = 1..4`) and
    stabilizer denominator `2^n ∏_{i=0}^{k-2}(2^n + 2^i)` vs. Haar `∏_{j=0}^{k-1}(2^n + j)`. -/
def stabMomentNum : Nat → Nat
  | 0 => 1
  | 1 => 1
  | k + 2 => stabMomentNum (k + 1) * (2 ^ k + 1)

def stabMomentDen (n : Nat) : Nat → Nat
  | 0 => 1
  | 1 => 2 ^ n
  | k + 2 => stabMomentDen n (k + 1) * (2 ^ n + 2 ^ k)

def haarStateNum : Nat → Nat
  | 0 => 1
  | k + 1 => haarStateNum k * (k + 1)

def haarStateDen (n : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => haarStateDen n k * (2 ^ n + k)

theorem stabMomentNum_values :
    stabMomentNum 1 = 1 ∧ stabMomentNum 2 = 2 ∧
      stabMomentNum 3 = 6 ∧ stabMomentNum 4 = 30 ∧
      haarStateNum 4 = 24 ∧ 24 < stabMomentNum 4 := by
  decide

/-- Webb/Zhu/Kueng-Gross 3-Design Identity: for **every** qubit count `n`, `n`-qubit stabilizer
    moments match Haar identically at `k = 1, 2, 3` (`0 = 0`, `2^0 = 1`, `2^1 = 2`). -/
theorem clifford_stabilizer_exact_3design (n : Nat) :
    stabMomentNum 1 * haarStateDen n 1 = haarStateNum 1 * stabMomentDen n 1 ∧
      stabMomentNum 2 * haarStateDen n 2 = haarStateNum 2 * stabMomentDen n 2 ∧
      stabMomentNum 3 * haarStateDen n 3 = haarStateNum 3 * stabMomentDen n 3 := by
  simp only [stabMomentNum, stabMomentDen, haarStateNum, haarStateDen,
    Nat.one_mul, Nat.add_zero]
  exact ⟨by omega, trivial, trivial⟩

/-- **Exact `k = 4` Gottesman-Knill / Magic `M₂` Snap**: at `k = 4`, `2² = 4 ≠ 3`, so the
    cross-multiplied excess of stabilizer 4th moments over Haar equals
    `6 * 2^n * (2^n + 1) * (2^n + 2) * (2^n - 1)`, which is **strictly positive for every `n ≥ 1`**. -/
theorem clifford_stabilizer_snaps_at_k4 {n : Nat} (hn : 1 ≤ n) :
    (stabMomentNum 4 : Int) * haarStateDen n 4 - (haarStateNum 4 : Int) * stabMomentDen n 4 =
      6 * (2 ^ n : Int) * ((2 ^ n : Int) + 1) * ((2 ^ n : Int) + 2) * ((2 ^ n : Int) - 1) ∧
      haarStateNum 4 * stabMomentDen n 4 < stabMomentNum 4 * haarStateDen n 4 := by
  have hdiff :
      (stabMomentNum 4 : Int) * haarStateDen n 4 - (haarStateNum 4 : Int) * stabMomentDen n 4 =
        6 * (2 ^ n : Int) * ((2 ^ n : Int) + 1) * ((2 ^ n : Int) + 2) * ((2 ^ n : Int) - 1) := by
    simp only [stabMomentNum, stabMomentDen, haarStateNum, haarStateDen]
    push_cast
    poly_ring_r
  refine ⟨hdiff, ?_⟩
  have h2n : (2 : Int) ≤ (2 : Int) ^ n := by
    have hnat : 2 ≤ 2 ^ n :=
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
    exact Int.ofNat_le.mpr hnat
  have hpos1 : (0 : Int) < 6 * (2 ^ n : Int) := by omega
  have hpos2 : (0 : Int) < (2 ^ n : Int) + 1 := by omega
  have hpos3 : (0 : Int) < (2 ^ n : Int) + 2 := by omega
  have hpos4 : (0 : Int) < (2 ^ n : Int) - 1 := by omega
  have hprod_pos : (0 : Int) <
      6 * (2 ^ n : Int) * ((2 ^ n : Int) + 1) * ((2 ^ n : Int) + 2) * ((2 ^ n : Int) - 1) :=
    Int.mul_pos (Int.mul_pos (Int.mul_pos hpos1 hpos2) hpos3) hpos4
  rw [← hdiff] at hprod_pos
  have hlt_int : (haarStateNum 4 * stabMomentDen n 4 : Nat) <
      ((stabMomentNum 4 * haarStateDen n 4 : Nat) : Int) := by
    push_cast at hprod_pos ⊢; omega
  exact Int.ofNat_lt.mp hlt_int

/-- **2-Qubit Projective Clifford `PCl₂(2)` (order `11,520`) & Witting `PSp(4, F₃)` (order `25,920`)
    in Dimension `d = 4`**:
    Exact `|Tr(U)|²` histograms demonstrating the `d ≥ 3` finite-group **4-Design Barrier**:
    both groups are exact unitary 3-designs (`F₁ = 1, F₂ = 2, F₃ = 6`), with `PCl₂(2)` snapping
    at `F₄ = 29 > 24` and Witting `PSp(4, F₃)` coming within `+1` of the Haar 4th moment `24` at `F₄ = 25`. -/
def qubitCl2FrameSum (k : Nat) : Nat :=
  3825 * 0 ^ k + 4864 * 1 ^ k + 2400 * 2 ^ k + 400 * 4 ^ k + 30 * 8 ^ k + 1 * 16 ^ k

def wittingPSp43FrameSum (k : Nat) : Nat :=
  7155 * 0 ^ k + 15744 * 1 ^ k + 2160 * 3 ^ k + 780 * 4 ^ k + 80 * 7 ^ k + 1 * 16 ^ k

theorem d4_clifford_and_witting_4design_barrier :
    3825 + 4864 + 2400 + 400 + 30 + 1 = 11520 ∧
      qubitCl2FrameSum 1 = 11520 * 1 ∧
      qubitCl2FrameSum 2 = 11520 * 2 ∧
      qubitCl2FrameSum 3 = 11520 * 6 ∧
      qubitCl2FrameSum 4 = 11520 * 29 ∧
      7155 + 15744 + 2160 + 780 + 80 + 1 = 25920 ∧
      wittingPSp43FrameSum 1 = 25920 * 1 ∧
      wittingPSp43FrameSum 2 = 25920 * 2 ∧
      wittingPSp43FrameSum 3 = 25920 * 6 ∧
      wittingPSp43FrameSum 4 = 25920 * 25 := by
  decide

/-- **`d = 2` Exceptional Ceiling (`SU(2)` Haar Catalan Moments `C_k` vs. `2O` and `2I` in `Z[φ]`)**:
    In `d = 2`, Haar frame potentials are the Catalan numbers `C₁..₆ = 1, 2, 5, 14, 42, 132`.
    - Binary octahedral `2O = PCl₁(2)` (projective order `|S₄| = 24`): exact **3-design**,
      snaps at `F₄ = 15 = C₄ + 1`.
    - Binary icosahedral `2I ⊂ SU(2)` (projective order `|A₅| = 60`): order-5 classes carry
      exact golden-ratio squared traces `φ²` and `φ̄²` in `ZPhi = Z[φ]`, summing via Lucas
      numbers `L_{2k}` to an exact unitary **5-design** (`F₁..₅ = 1, 2, 5, 14, 42`) that snaps
      by `+1` at `k = 6` (`F₆(2I) = 133 = C₆ + 1`). -/
def catalanSU2Haar : Nat → Int
  | 1 => 1 | 2 => 2 | 3 => 5 | 4 => 14 | 5 => 42 | 6 => 132 | _ => 0

def twoOFrameSum (k : Nat) : Int :=
  4 ^ k + 8 * 1 ^ k + 6 * 2 ^ k

theorem twoO_exact_3design_snaps_k4 :
    1 + 9 + 8 + 6 = 24 ∧
      twoOFrameSum 1 = 24 * catalanSU2Haar 1 ∧
      twoOFrameSum 2 = 24 * catalanSU2Haar 2 ∧
      twoOFrameSum 3 = 24 * catalanSU2Haar 3 ∧
      twoOFrameSum 4 = 24 * 15 ∧ catalanSU2Haar 4 < 15 := by
  decide

/-- Unnormalized `A₅ = 2I / {±I}` frame-potential sum in the exact golden ring `Z[φ]`:
    `1 · 4^k + 15 · 0^k + 20 · 1^k + 12 · ((φ²)^k + (φ̄²)^k)`. -/
def twoIFrameSumZPhi (k : Nat) : ZPhi :=
  ZPhi.add (ZPhi.ofInt ((4 : Int) ^ k + 20 * (1 : Int) ^ k + 15 * (0 : Int) ^ k))
    (ZPhi.mul (ZPhi.ofInt 12)
      (ZPhi.add (ZPhi.pow ZPhi.phiSq k) (ZPhi.pow (ZPhi.conj ZPhi.phiSq) k)))

/-- **Binary Icosahedral `2I ⊂ SU(2)` Exact 5-Design & `k = 6` Snap over `Z[φ]`**:
    The irrational `φ` components cancel identically across the two icosahedral 5-cycle classes,
    yielding `60 · C_k` for `k = 1..5` (`1, 2, 5, 14, 42`) and `60 · 133` (`C₆ + 1`) at `k = 6`. -/
theorem twoI_exact_5design_and_k6_snap_zphi :
    1 + 15 + 20 + 12 + 12 = 60 ∧
      twoIFrameSumZPhi 1 = ZPhi.ofInt (60 * catalanSU2Haar 1) ∧
      twoIFrameSumZPhi 2 = ZPhi.ofInt (60 * catalanSU2Haar 2) ∧
      twoIFrameSumZPhi 3 = ZPhi.ofInt (60 * catalanSU2Haar 3) ∧
      twoIFrameSumZPhi 4 = ZPhi.ofInt (60 * catalanSU2Haar 4) ∧
      twoIFrameSumZPhi 5 = ZPhi.ofInt (60 * catalanSU2Haar 5) ∧
      twoIFrameSumZPhi 6 = ZPhi.ofInt (60 * 133) ∧
      catalanSU2Haar 6 < 133 := by
  decide

end ImpostorCartography

/-! ### Part 5: Total Exact Dictator Separation, Bent Hyperplane Vanishing, & 4-Query `DQC₁` Self-Dual Trace -/

section DictatorAndSelfDualTrap

open CommRingOps

/-- **Total Exact Dictator Catalytic Lower Bound (`dictator_sensitivity_tradeoff`)**:
    For `Dictator₀(x) = x₀` defined on **all** `x ∈ {0, 1}^N` (no promise), any scaled acceptance
    polynomial `f = D · p` satisfying `p(x) ≤ 1/3` when `x₀ = false`, `p(x) ≥ 2/3` when `x₀ = true`,
    and the `s`-clean-qubit edge sensitivity bound `N · |f(x ⊕ e₀) - f(x)| ≤ 4 T 2^s D` obeys
    `N ≤ 12 · T · 2^s`. -/
theorem dictator_sensitivity_tradeoff {N T s : Nat} {D : Int} (f : BoolCubeFn N)
    (hN : 0 < N) (hD : 0 < D)
    (hfalse : ∀ x : Fin N → Bool, x ⟨0, hN⟩ = false → 3 * f x ≤ D)
    (htrue : ∀ x : Fin N → Bool, x ⟨0, hN⟩ = true → 2 * D ≤ 3 * f x)
    (hedge : ∀ x : Fin N → Bool,
      (N : Int) * ((f (flipBit x ⟨0, hN⟩) - f x).natAbs : Int) ≤ 4 * T * 2 ^ s * D) :
    N ≤ 12 * T * 2 ^ s := by
  let i0 : Fin N := ⟨0, hN⟩
  let x0 : Fin N → Bool := fun _ => false
  have hx0 : x0 i0 = false := rfl
  have hx1 : flipBit x0 i0 i0 = true := by simp [flipBit, x0]
  have h0 := hfalse x0 hx0
  have h1 := htrue (flipBit x0 i0) hx1
  have he := hedge x0
  have hgap : D ≤ 3 * ((f (flipBit x0 i0) - f x0).natAbs : Int) := by
    have := Int.le_natAbs (a := f (flipBit x0 i0) - f x0)
    omega
  have hNn : (0 : Int) ≤ N := Int.natCast_nonneg N
  have hmul : (N : Int) * D ≤ ((12 * T * 2 ^ s : Nat) : Int) * D := by
    calc (N : Int) * D
        ≤ (N : Int) * (3 * ((f (flipBit x0 i0) - f x0).natAbs : Int)) :=
          Int.mul_le_mul_of_nonneg_left hgap hNn
      _ = 3 * ((N : Int) * ((f (flipBit x0 i0) - f x0).natAbs : Int)) := by poly_ring_r
      _ ≤ 3 * (4 * T * 2 ^ s * D) := Int.mul_le_mul_of_nonneg_left he (by decide)
      _ = ((12 * T * 2 ^ s : Nat) : Int) * D := by push_cast; poly_ring_r
  exact Int.ofNat_le.mp (Int.le_of_mul_le_mul_right hmul hD)

/-- Controlled phase oracle `O_d = |0⟩⟨0| ⊗ I_N + |1⟩⟨1| ⊗ diag(d)` on `Fin 2 × Fin N`
    (encoded in `Fin (2 * N)` via `encodePair`/`decodePair`). -/
def ctrlDiagOracle {N : Nat} {R : Type} [Zero R] [One R] (hN : 0 < N) (d : Fin N → R) :
    Mat (2 * N) (2 * N) R :=
  fun p q =>
    if p = q then
      if (decodePair hN p).1.val = 0 then 1 else d (decodePair hN p).2
    else 0

/-- Clean initial state `|ψ⟩ ⊗ |0^m⟩` on `Fin 2 × Fin N` (`0^m` represented by `⟨0, hN⟩`). -/
def cleanZeroVec {N : Nat} {R : Type} [Zero R] (hN : 0 < N) (ψ : Fin 2 → R) :
    Fin (2 * N) → R :=
  fun q => if (decodePair hN q).2 = ⟨0, hN⟩ then ψ (decodePair hN q).1 else 0

/-- Orthogonality of `ctrlDiagOracle` for **every** total phase table `d ∈ {-1, 1}^N`. -/
theorem ctrlDiagOracle_orthogonal {N : Nat} {R : Type} [CommRingOps R]
    (hN : 0 < N) {d : Fin N → R} (hd : ∀ a : Fin N, d a * d a = 1) :
    matMul (transpose (ctrlDiagOracle hN d)) (ctrlDiagOracle hN d) = matId (2 * N) := by
  funext i j
  unfold matMul transpose ctrlDiagOracle matId
  rcases Decidable.em (i = j) with hij | hij
  · subst hij
    simp only [↓reduceIte]
    rw [finSum_eq_single i (fun l hli => by simp [hli, zero_mul])]
    simp only [↓reduceIte]
    rcases Decidable.em ((decodePair hN i).1.val = 0) with hz | hnz
    · simp only [hz, ↓reduceIte]; exact one_mul 1
    · simp only [hnz, ↓reduceIte]; exact hd (decodePair hN i).2
  · simp only [hij, ↓reduceIte]
    refine finSum_eq_zero (fun l => ?_)
    rcases Decidable.em (l = i) with hli | hli
    · subst hli; simp [hij, mul_zero]
    · simp [hli, zero_mul]

/-- **1-Query Exact Clean Restoration for Total Dictator (`ctrlDiag_clean_zero_exact`)**:
    For **every** `d : Fin N → R` (total, no promise) and **every** 1-qubit input vector
    `ψ : Fin 2 → R`, one application of `ctrlDiagOracle hN d` to `|ψ⟩ ⊗ |0^m⟩` produces
    `(diag(1, d₀) |ψ⟩) ⊗ |0^m⟩` with **zero ancilla garbage** (`δ = 0`) and **zero non-oracle gates**. -/
theorem ctrlDiag_clean_zero_exact {N : Nat} {R : Type} [CommRingOps R]
    (hN : 0 < N) (d : Fin N → R) (ψ : Fin 2 → R) :
    (∀ (b b' : Fin 2) (a' : Fin N),
      ctrlDiagOracle hN d (encodePair (b', a')) (encodePair (b, ⟨0, hN⟩)) =
        if b' = b ∧ a' = ⟨0, hN⟩ then (if b.val = 0 then 1 else d ⟨0, hN⟩) else 0) ∧
    (fun p : Fin (2 * N) =>
      finSum (fun q : Fin (2 * N) => ctrlDiagOracle hN d p q * cleanZeroVec hN ψ q)) =
      cleanZeroVec hN (fun b : Fin 2 => if b.val = 0 then ψ 0 else d ⟨0, hN⟩ * ψ 1) := by
  refine ⟨?_, ?_⟩
  · intro b b' a'
    unfold ctrlDiagOracle
    rcases Decidable.em ((b', a') = (b, (⟨0, hN⟩ : Fin N))) with hpair | hpair
    · injection hpair with hb ha
      subst hb; subst ha
      simp only [and_self, ↓reduceIte, decodePair_encodePair hN]
    · have henc : encodePair (b', a') ≠ encodePair (b, ⟨0, hN⟩) :=
        fun h => hpair (encodePair_injective hN h)
      have hand : ¬ (b' = b ∧ a' = ⟨0, hN⟩) :=
        fun ⟨hb, ha⟩ => hpair (Prod.ext hb ha)
      simp only [henc, hand, ↓reduceIte]
  · funext p
    rw [finSum_eq_single p (fun q hqp => by
      unfold ctrlDiagOracle
      simp [Ne.symm hqp, zero_mul])]
    unfold ctrlDiagOracle cleanZeroVec
    simp only [↓reduceIte]
    rcases Decidable.em ((decodePair hN p).2 = ⟨0, hN⟩) with ha | ha
    · simp only [ha, ↓reduceIte]
      rcases hb : (decodePair hN p).1 with ⟨bv, hbv⟩
      match bv with
      | 0 =>
          have hb0 : (⟨0, hbv⟩ : Fin 2) = 0 := rfl
          rw [hb0]
          change (1 : R) * ψ 0 = ψ 0
          exact one_mul (ψ 0)
      | 1 =>
          have hb1 : (⟨1, hbv⟩ : Fin 2) = 1 := rfl
          rw [hb1]
          rfl
      | n + 2 => exact False.elim (Nat.not_lt_zero n (Nat.lt_of_add_lt_add_right hbv))
    · simp only [ha, ↓reduceIte, mul_zero]

private theorem neg_one_pow_finSum_ite :
    ∀ {m : Nat} (g : Fin m → Bool),
      (-1 : Int) ^ finSum (fun k : Fin m => if g k then 1 else 0) =
        if boolParity g then -1 else 1
  | 0, _ => rfl
  | m + 1, g => by
      simp only [finSum, boolParity]
      rw [Int.pow_add, neg_one_pow_finSum_ite (fun j : Fin m => g j.castSucc)]
      have hstep : ∀ b1 b2 : Bool,
          (if b1 then (-1 : Int) else 1) * (-1) ^ (if b2 then 1 else 0) =
            if xor b1 b2 then -1 else 1 := by decide
      exact hstep (boolParity (fun j : Fin m => g j.castSucc)) (g (Fin.last m))

theorem walshChar_eq_if_dotBool {m : Nat} (w z : Fin m → Bool) :
    walshChar w z = if dotBool z w then -1 else 1 := by
  rw [dotBool_comm z w]
  unfold walshChar andCount dotBool
  exact neg_one_pow_finSum_ite (fun k => w k && z k)

/-- **Directional-Derivative Bent Hyperplane Vanishing (`bent_deriv_walsh_vanishes_off_hyperplane`)**:
    For **every** `f : (Fin m → Bool) → Int` and **every** shift `z` and frequency `w` with
    `dotBool z w = true` (`z · w = 1 mod 2`), the Walsh coefficient of the autocorrelation
    slice `x ↦ f(x ⊕ z) f(x)` at `w` vanishes identically:
    `∑_x (-1)^{w · x} f(x ⊕ z) f(x) = 0` (via the involution `x ↦ x ⊕ z` negating `χ_w(x)`
    while leaving `f(x ⊕ z) f(x)` invariant). -/
theorem bent_deriv_walsh_vanishes_off_hyperplane {m : Nat}
    (f : BoolCubeFn m) {z w : Fin m → Bool} (hzw : dotBool z w = true) :
    cubeSum (fun x => walshChar w x * (f (xorVec x z) * f x)) = 0 := by
  have hwz : walshChar w z = -1 := by
    rw [walshChar_eq_if_dotBool, hzw]
    rfl
  let term : BoolCubeFn m := fun x => walshChar w x * (f (xorVec x z) * f x)
  have hshift := cubeSum_xorShift term z
  have hneg : (fun x => term (xorVec x z)) = (fun x => -term x) := by
    funext x
    dsimp only [term]
    rw [walshChar_xor_right, hwz, xorVec_involutive]
    poly_ring_r
  rw [hneg, cubeSum_neg] at hshift
  have hdouble : cubeSum term + cubeSum term = 0 := by
    calc cubeSum term + cubeSum term
        = -cubeSum term + cubeSum term := by conv => lhs; arg 1; rw [← hshift]
      _ = 0 := CommRingOps.neg_add _
  exact eq_zero_of_add_self_eq_zero hdouble

/-- Diagonal `M × M` matrix `diagMat d` with diagonal entries `d : Fin M → R`. -/
def diagMat {M : Nat} {R : Type} [Zero R] (d : Fin M → R) : Mat M M R :=
  fun i j => if i = j then d i else 0

section DQC1FourQueryTrace

variable {R : Type} [CommRingOps R]

/-- Cyclicity of matrix trace over any `CommRingOps R`: `Tr(A B) = Tr(B A)`. -/
theorem matTrace_mul_comm {M K : Nat} (A : Mat M K R) (B : Mat K M R) :
    matTrace (matMul A B) = matTrace (matMul B A) := by
  unfold matTrace matMul
  rw [finSum_comm]
  exact finSum_congr (fun l => finSum_congr (fun i => mul_comm (A i l) (B l i)))

private theorem matTrace_scale {M : Nat} (c : R) (A : Mat M M R) :
    matTrace (matScale c A) = c * matTrace A := by
  unfold matTrace matScale
  exact finSum_mul_left c (fun i => A i i)

private theorem diagMat_mul_left {M K : Nat} (d : Fin M → R) (A : Mat M K R) :
    matMul (diagMat d) A = fun i j => d i * A i j := by
  funext i j
  unfold matMul diagMat
  rw [finSum_eq_single i (fun l hli => by simp [Ne.symm hli, zero_mul])]
  simp

private theorem diagMat_mul_right {M K : Nat} (A : Mat M K R) (d : Fin K → R) :
    matMul A (diagMat d) = fun i j => A i j * d j := by
  funext i j
  unfold matMul diagMat
  rw [finSum_eq_single j (fun l hlj => by simp [hlj, mul_zero])]
  simp

/-- **4-Query `DQC₁` Self-Dual Bent Trace Identity (`dqc1_four_query_self_dual_trace`)**:
    Over **any** `CommRingOps R` and for **any** `M : Nat`, if `H : Mat M M R` satisfies
    `H² = cN · I_M` and has flat off/on-diagonal entry products `H_{i,j} H_{j,i} = h_sq`
    (e.g. `cN = 2^m, h_sq = 1` for unnormalized `±1` Walsh-Hadamard, or `cN = 1, h_sq = 2^{-m}`
    for normalized `W = H^{⊗m}`), then for `V = H D_g H D_f H`, the 4-query trace `Tr(V²)` equals
    `(cN² · h_sq) · (∑_i f_i g_i)²`. -/
theorem dqc1_four_query_self_dual_trace {M : Nat}
    (H : Mat M M R) (cN h_sq : R)
    (hH2 : matMul H H = matScale cN (matId M))
    (hflat : ∀ i j : Fin M, H i j * H j i = h_sq)
    (f g : Fin M → R) :
    let V : Mat M M R := matMul H (matMul (diagMat g) (matMul H (matMul (diagMat f) H)))
    matTrace (matMul V V) =
      (cN * cN * h_sq) * (finSum (fun i => f i * g i) * finSum (fun i => f i * g i)) := by
  intro V
  let X : Mat M M R := matMul (diagMat g) (matMul H (matMul (diagMat f) H))
  have hcyc : matTrace (matMul V V) = matTrace (matMul (matMul X V) H) := by
    change matTrace (matMul (matMul H X) V) = _
    rw [matMul_assoc H X V]
    exact matTrace_mul_comm H (matMul X V)
  have hXVH : matMul (matMul X V) H =
      matScale cN (matScale cN
        (matMul (diagMat g) (matMul H (matMul (diagMat f)
          (matMul (diagMat g) (matMul H (diagMat f))))))) := by
    simp only [X, V, matMul_assoc]
    rw [← matMul_assoc H H (matMul (diagMat g) _), hH2]
    simp only [matMul_scale_left, matMul_scale_right, matMul_id_left, matMul_id_right]
  rw [hcyc, hXVH, matTrace_scale, matTrace_scale]
  let Core : Mat M M R :=
    matMul (diagMat g) (matMul H (matMul (diagMat f)
      (matMul (diagMat g) (matMul H (diagMat f)))))
  have hcore_trace : matTrace Core =
      h_sq * (finSum (fun i => f i * g i) * finSum (fun j => f j * g j)) := by
    dsimp only [Core]
    rw [diagMat_mul_right H f, diagMat_mul_left g, diagMat_mul_left f, diagMat_mul_left g]
    unfold matTrace matMul
    have hinner : ∀ i : Fin M,
        g i * finSum (fun j : Fin M => H i j * (f j * (g j * (H j i * f i)))) =
          h_sq * ((f i * g i) * finSum (fun j : Fin M => f j * g j)) := by
      intro i
      rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_mul_left]
      apply finSum_congr
      intro j
      calc g i * (H i j * (f j * (g j * (H j i * f i))))
          = (H i j * H j i) * ((f i * g i) * (f j * g j)) := by poly_ring_r
        _ = h_sq * ((f i * g i) * (f j * g j)) := by rw [hflat i j]
    rw [finSum_congr hinner, finSum_mul_left, ← finSum_mul_right]
  change cN * (cN * matTrace Core) = _
  rw [hcore_trace]
  poly_ring_r

end DQC1FourQueryTrace

/-- **Self-Dual Bent-Shift Leak (`dqc1_self_dual_bent_shift_leak`)**:
    When a bent function is self-dual (`f_hat = f`, with `f(x)² = 1`), the squared correlation
    `(∑_x f(x) g_s(x))²` governing `Tr(V_{f, g_s}²)` equals `(2^m)²` on YES (`s = 0^m`,
    normalized `2^{-m} Tr(V²) = 1`) and `0` on every NO shift (`s ≠ 0^m`), certifying why
    unmasked self-dual seeds admit a 4-query `DQC₁` distinguisher unless masked by contragredient
    `(A, A⁻ᵀ) ∈ GL(m, F₂)`. -/
theorem dqc1_self_dual_bent_shift_leak {m : Nat} (f : BoolCubeFn m)
    (hbent : ∀ x : Fin m → Bool, f x * f x = 1) :
    (cubeSum (fun x => f x * bentShiftDual f (fun _ => false) x) *
      cubeSum (fun x => f x * bentShiftDual f (fun _ => false) x) = (2 ^ m) * (2 ^ m)) ∧
    (∀ s : Fin m → Bool, s ≠ (fun _ => false) →
      cubeSum (fun x => f x * bentShiftDual f s x) *
        cubeSum (fun x => f x * bentShiftDual f s x) = 0) := by
  refine ⟨?_, ?_⟩
  · rw [bent_shift_forrelation_yes f hbent]
  · intro s hs
    rw [bent_shift_forrelation_zero f hbent hs, Int.zero_mul]

end DictatorAndSelfDualTrap

end PvPCore
