/-
  PvPCore/ExactSpaceCollapse.lean
  Exact (`δ = 0`) clean oracle synthesis primitives, Wiener-Khinchin bent-shift orthogonality,
  exact catalytic basis-state convexity & degree-1 matrix-polynomial obstructions, literature
  character-table histogram / moment-formula evaluations, and 4-query `DQC₁` self-dual trace
  separation over `walshMat`.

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
     `walshCoeff (fun x => f (vecXor x t)) y = walshChar y t * walshCoeff f y`.
  3. Exact-to-Exact (`δ = 0, δ' = 0`) Catalytic Convexity & Degree-1 Matrix-Polynomial Obstruction:
     Over any `LinearOrderedCommRing R`, if `0 ≤ p_τ ≤ 1` for all `τ : Fin M`, then
     `∑_τ p_τ = M ↔ ∀ τ, p_τ = 1` and `∑_τ p_τ = 0 ↔ ∀ τ, p_τ = 0`; moreover no degree-1
     matrix polynomial `M(x) = C₀ + (∑_i signR (x i)) • C₁ : Mat (2 * d) (2 * d) R` (`0 < d`)
     can equal `Z ⊗ I_d` on a balanced input while equaling scalar multiples `s_+ I` and `s_- I`
     on the all-`false` and all-`true` inputs.
  4. Literature Character-Table Histograms & Stabilizer Moment-Formula Checks:
     Exact integer and `Z[φ]` arithmetic evaluations of literature character-table power sums
     and Kueng–Gross / Haar closed-form moment formulas (no finite matrix groups or Haar
     integrals are constructed in this section).
  5. Clean Controlled-Diagonal Restoration, Bent Hyperplane Vanishing, & 4-Query `DQC₁` Trace:
     - 1-query exact (`δ = 0`) clean ancilla restoration `ctrlDiag_clean_zero_exact` on all
       `{-1, 1}^N`.
     - Directional-derivative bent Walsh hyperplane vanishing `bent_deriv_walsh_vanishes_off_hyperplane`:
       whenever `bitVecDot z w = true`, `∑_x χ_w(x) f(x ⊕ z) f(x) = 0`.
     - 4-query `DQC₁` self-dual trace identity `dqc1_four_query_self_dual_trace` composed with
       `walshMat m` in `dqc1_self_dual_bent_shift_leak`: for `V_s = W_m D_{g_s} W_m D_f W_m`,
       `matTrace (matMul (V_s) (V_s))` equals `(2^m)^4` at `s = 0^m` and `0` for every `s ≠ 0^m`.
-/

import PvPCore.CubicPhase
import PvPCore.CatalyticMonogamy
import PvPCore.ZPhi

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

/-- Exact column-0 decomposition of `Q = -W R₀ Wᵀ R₀ W`: whenever `α² + β² = 1`,
    `Q |0^m⟩ = ((3 - 4α²)α) |0^m⟩ + ((1 - 4α²)β) |⊥⟩`. -/
theorem chebyshevT3Mat_col0_decomp {α β : R} (hunit : α * α + β * β = 1) :
    chebyshevT3Mat α β 0 0 = chebyshev_T3_amp_coeff α ∧
      chebyshevT3Mat α β 1 0 = chebyshev_T3_orth_coeff α β := by
  have hβ : β * β = 1 - α * α := by rw [← hunit]; poly_ring_r
  unfold chebyshevT3Mat chebyshev_T3_amp_coeff chebyshev_T3_orth_coeff
  simp only [matNeg, matMul, transpose, finSum2_eq, wSubMat, r0SubMat, Fin.val_zero, Fin.val_one]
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
  funext i j
  rcases (show i = 0 ∨ i = 1 by simp only [Fin.ext_iff]; omega) with rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 by simp only [Fin.ext_iff]; omega) with rfl | rfl <;>
    (simp only [matMul, transpose, matId, finSum2_eq, r0SubMat, Fin.val_zero, Fin.val_one,
      show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]; poly_ring_r)

theorem wSubMat_orthogonal {α β : R} (hunit : α * α + β * β = 1) :
    matMul (transpose (wSubMat α β)) (wSubMat α β) = matId 2 := by
  funext i j
  rcases (show i = 0 ∨ i = 1 by simp only [Fin.ext_iff]; omega) with rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 by simp only [Fin.ext_iff]; omega) with rfl | rfl <;>
    simp only [matMul, transpose, matId, finSum2_eq, wSubMat, Fin.val_zero, Fin.val_one,
      show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
  · exact hunit
  · poly_ring_r
  · poly_ring_r
  · rw [show -β * -β + α * α = α * α + β * β by poly_ring_r]; exact hunit

theorem wSubMat_transpose_orthogonal {α β : R} (hunit : α * α + β * β = 1) :
    matMul (wSubMat α β) (transpose (wSubMat α β)) = matId 2 := by
  funext i j
  rcases (show i = 0 ∨ i = 1 by simp only [Fin.ext_iff]; omega) with rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 by simp only [Fin.ext_iff]; omega) with rfl | rfl <;>
    simp only [matMul, transpose, matId, finSum2_eq, wSubMat, Fin.val_zero, Fin.val_one,
      show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
  · rw [show α * α + -β * -β = α * α + β * β by poly_ring_r]; exact hunit
  · poly_ring_r
  · poly_ring_r
  · rw [show β * β + α * α = α * α + β * β by poly_ring_r]; exact hunit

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

private theorem kronId2Left_eq_rectMatKron (U : Mat 2 2 R) :
    kronId2Left U = rectMatKron (matId 2) U := by
  refine mat_prod_ext (mA := 2) (nA := 2) (mB := 2) (nB := 2) (fun i r j s => ?_)
  simp only [rectMatKron, finPairSplit_encode, matId]
  rcases (show i = 0 ∨ i = 1 by simp only [Fin.ext_iff]; omega) with rfl | rfl <;>
    rcases (show r = 0 ∨ r = 1 by simp only [Fin.ext_iff]; omega) with rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 by simp only [Fin.ext_iff]; omega) with rfl | rfl <;>
    rcases (show s = 0 ∨ s = 1 by simp only [Fin.ext_iff]; omega) with rfl | rfl <;>
    (simp only [kronId2Left, finPairEncode, Fin.val_zero, Fin.val_one,
      show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte];
     poly_ring_r)

private theorem ctrlZeroZ4_eq_block :
    (ctrlZeroZ4 : Mat 4 4 R) =
      matAdd (rectMatKron (diagMat (fun i : Fin 2 => if i.val = 0 then (1 : R) else 0)) (matId 2))
             (rectMatKron (diagMat (fun i : Fin 2 => if i.val = 1 then (1 : R) else 0))
               (matNeg r0SubMat)) := by
  refine mat_prod_ext (mA := 2) (nA := 2) (mB := 2) (nB := 2) (fun i r j s => ?_)
  simp only [matAdd, rectMatKron, finPairSplit_encode, diagMat, matId, matNeg, r0SubMat]
  rcases (show i = 0 ∨ i = 1 by simp only [Fin.ext_iff]; omega) with rfl | rfl <;>
    rcases (show r = 0 ∨ r = 1 by simp only [Fin.ext_iff]; omega) with rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 by simp only [Fin.ext_iff]; omega) with rfl | rfl <;>
    rcases (show s = 0 ∨ s = 1 by simp only [Fin.ext_iff]; omega) with rfl | rfl <;>
    (simp only [ctrlZeroZ4, finPairEncode, Fin.val_zero, Fin.val_one,
      show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
      show (0 : Nat) ≠ 1 by decide, show (1 : Nat) ≠ 0 by decide, ↓reduceIte];
     poly_ring_r)

private theorem cleanConjZ4_eq_block (U : Mat 2 2 R) :
    cleanConjZ4 U =
      matAdd (rectMatKron (diagMat (fun i : Fin 2 => if i.val = 0 then (1 : R) else 0))
                (matMul (transpose U) U))
             (rectMatKron (diagMat (fun i : Fin 2 => if i.val = 1 then (1 : R) else 0))
                (matMul (transpose U) (matMul (matNeg r0SubMat) U))) := by
  unfold cleanConjZ4
  rw [kronId2Left_eq_rectMatKron, kronId2Left_eq_rectMatKron, ctrlZeroZ4_eq_block,
    matMul_add_left, matMul_add_right,
    rectMatKron_mul, rectMatKron_mul, rectMatKron_mul, rectMatKron_mul,
    matMul_id_left, matMul_id_right, matMul_id_left, matMul_id_left, matMul_id_right]

private theorem cleanConjZ4_col0_col2 (U : Mat 2 2 R) :
    let A := matMul (transpose U) U
    let B := matMul (transpose U) (matMul (matNeg r0SubMat) U)
    cleanConjZ4 U 0 0 = A 0 0 ∧ cleanConjZ4 U 1 0 = A 1 0 ∧
      cleanConjZ4 U 2 0 = 0 ∧ cleanConjZ4 U 3 0 = 0 ∧
      cleanConjZ4 U 0 2 = 0 ∧ cleanConjZ4 U 1 2 = 0 ∧
      cleanConjZ4 U 2 2 = B 0 0 ∧ cleanConjZ4 U 3 2 = B 1 0 := by
  have hentry : ∀ (i r j s : Fin 2),
      cleanConjZ4 U (finPairEncode (i, r)) (finPairEncode (j, s)) =
        (if i = j then if i.val = 0 then (1 : R) else 0 else 0) * matMul (transpose U) U r s +
        (if i = j then if i.val = 1 then (1 : R) else 0 else 0) *
          matMul (transpose U) (matMul (matNeg r0SubMat) U) r s := by
    intro i r j s
    rw [cleanConjZ4_eq_block]
    simp only [matAdd, rectMatKron, finPairSplit_encode, diagMat]
  have h0 : (0 : Fin 4) = finPairEncode ((0 : Fin 2), (0 : Fin 2)) := rfl
  have h1 : (1 : Fin 4) = finPairEncode ((0 : Fin 2), (1 : Fin 2)) := rfl
  have h2 : (2 : Fin 4) = finPairEncode ((1 : Fin 2), (0 : Fin 2)) := rfl
  have h3 : (3 : Fin 4) = finPairEncode ((1 : Fin 2), (1 : Fin 2)) := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h0, hentry]; simp only [Fin.val_zero, show (0 : Nat) ≠ 1 by decide, ↓reduceIte]; poly_ring_r
  · rw [h1, h0, hentry]; simp only [Fin.val_zero, show (0 : Nat) ≠ 1 by decide, ↓reduceIte]; poly_ring_r
  · rw [h2, h0, hentry]; simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]; poly_ring_r
  · rw [h3, h0, hentry]; simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]; poly_ring_r
  · rw [h0, h2, hentry]; simp only [show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte]; poly_ring_r
  · rw [h1, h2, hentry]; simp only [show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte]; poly_ring_r
  · rw [h2, hentry]; simp only [Fin.val_one, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]; poly_ring_r
  · rw [h3, h2, hentry]; simp only [Fin.val_one, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]; poly_ring_r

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
  obtain ⟨c00, c10, c20, c30, c02, c12, c22, c32⟩ := cleanConjZ4_col0_col2 U
  simp only [matMul, transpose, finSum2_eq, horth] at hunit01
  refine ⟨?_, ?_, c20, c30, c02, c12, ?_, ?_⟩
  · rw [c00]; simp only [matMul, transpose, finSum2_eq, horth]
    rw [show U 0 0 * U 0 0 + 0 * 0 = U 0 0 * U 0 0 by poly_ring_r]; exact hsq
  · rw [c10]; simp only [matMul, transpose, finSum2_eq, horth]
    rw [show U 0 1 * U 0 0 + U 1 1 * 0 = U 0 0 * U 0 1 + 0 * U 1 1 by poly_ring_r]; exact hunit01
  · rw [c22]; simp only [matMul, transpose, finSum2_eq, matNeg, r0SubMat, horth,
      Fin.val_zero, Fin.val_one]
    rw [show U 0 0 * (-1 * U 0 0 + -0 * 0) + 0 * (-0 * U 0 0 + -(-1) * 0) =
      -(U 0 0 * U 0 0) by poly_ring_r, hsq]
  · rw [c32]; simp only [matMul, transpose, finSum2_eq, matNeg, r0SubMat, horth,
      Fin.val_zero, Fin.val_one]
    rw [show U 0 1 * (-1 * U 0 0 + -0 * 0) + U 1 1 * (-0 * U 0 0 + -(-1) * 0) =
      -(U 0 0 * U 0 1 + 0 * U 1 1) by poly_ring_r, hunit01]; poly_ring_r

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
  obtain ⟨c00, c10, c20, c30, c02, c12, c22, c32⟩ := cleanConjZ4_col0_col2 U
  refine ⟨c00.trans hunit00, c10.trans hunit10, c20, c30, c02, c12, ?_, ?_⟩
  · rw [c22]; simp only [matMul, transpose, finSum2_eq, matNeg, r0SubMat, hz,
      Fin.val_zero, Fin.val_one] at hunit00 ⊢
    rw [show 0 * (-1 * 0 + -0 * U 1 0) + U 1 0 * (-0 * 0 + -(-1) * U 1 0) =
      0 * 0 + U 1 0 * U 1 0 by poly_ring_r]; exact hunit00
  · rw [c32]; simp only [matMul, transpose, finSum2_eq, matNeg, r0SubMat, hz,
      Fin.val_zero, Fin.val_one] at hunit10 ⊢
    rw [show U 0 1 * (-1 * 0 + -0 * U 1 0) + U 1 1 * (-0 * 0 + -(-1) * U 1 0) =
      U 0 1 * 0 + U 1 1 * U 1 0 by poly_ring_r]; exact hunit10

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

theorem walshChar_zero_left {m : Nat} (y : Fin m → Bool) :
    walshChar (fun _ => false) y = 1 := by
  unfold walshChar andCount
  have hz : finSum (fun k : Fin m => if (false && y k) then 1 else 0) = 0 :=
    finSum_nat_zero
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

theorem andCount_symm {m : Nat} (S x : Fin m → Bool) :
    andCount S x = andCount x S := by
  unfold andCount
  exact finSum_nat_congr (fun k => by rw [Bool.and_comm])

theorem walshChar_symm {m : Nat} (S x : Fin m → Bool) :
    walshChar S x = walshChar x S := by
  unfold walshChar; rw [andCount_symm]

theorem walshChar_xor_right {m : Nat} (y x t : Fin m → Bool) :
    walshChar y (vecXor x t) = walshChar y x * walshChar y t := by
  rw [walshChar_symm y (vecXor x t), walshChar_symm y x, walshChar_symm y t]
  exact (walshChar_mul x t y).symm

/-- **Translation-Phase Duality**: translating a Boolean function `f` by `t` multiplies its
    Walsh-Fourier transform by `(-1)^{y · t}`, turning `(F_t, F̂_t) = (F_t, G_t)` YES instances
    into `(F_0, G_t)` NO instances by an input translation on `F` alone. -/
theorem walshCoeff_xorShift {m : Nat} (f : BoolCubeFn m) (t y : Fin m → Bool) :
    walshCoeff (fun x => f (vecXor x t)) y = walshChar y t * walshCoeff f y := by
  unfold walshCoeff
  dsimp only
  have h := cubeSum_vecXor_right (fun u => walshChar y (vecXor u t) * f u) t
  simp only [vecXor_cancel_right] at h
  rw [h, ← cubeSum_mul_left]
  congr 1
  funext u
  rw [walshChar_xor_right]
  poly_ring_r

end BentShift

/-! ### Part 3: Exact Catalytic Convexity & Degree-1 Matrix-Polynomial DJ Obstruction -/

section ExactCatalyticConvexity

open CommRingOps LinearOrderedCommRing

variable {R : Type} [LinearOrderedCommRing R]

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
      rw [finSum_sub, finSum_one, hsum, sub_self]
    have hτ := hzero_iff.mp hsub τ
    exact ((sub_eq_zero_iff 1 (p τ)).mp hτ).symm
  · intro hall
    rw [finSum_congr hall, finSum_one]

/-- **Degree-1 Symmetric Matrix-Polynomial Obstruction on Deutsch–Jozsa**:
    For any `d > 0` and any degree-1 symmetric matrix polynomial
    `M (x : Fin N → Bool) : Mat (2 * d) (2 * d) R := matAdd C0 (matScale (finSum (fun i => signR (x i))) C1)`,
    if `x_bal` is balanced (`∑_i signR (x_bal i) = 0`) and `M x_bal` reproduces the complementary
    `±1` block diagonal of `Z ⊗ I_d` (`rectMatKron r0SubMat (matId d)`), then `M` cannot
    simultaneously equal scalar multiples `s_pos • I` on the all-`false` input and `s_neg • I`
    on the all-`true` input (since `M (all-false) + M (all-true) = 2 C0` forces `+2 = s_pos + s_neg = -2`). -/
theorem no_degree1_sym_matrix_dj {N d : Nat} (hd : 0 < d)
    (C0 C1 : Mat (2 * d) (2 * d) R) (s_pos s_neg : R)
    (x_bal : Fin N → Bool) (hbal : finSum (fun i : Fin N => (signR (x_bal i) : R)) = 0)
    (hbal_mat :
      let M : (Fin N → Bool) → Mat (2 * d) (2 * d) R :=
        fun x => matAdd C0 (matScale (finSum (fun i => signR (x i))) C1)
      M x_bal = rectMatKron (r0SubMat (R := R)) (matId d))
    (hfalse_mat :
      let M : (Fin N → Bool) → Mat (2 * d) (2 * d) R :=
        fun x => matAdd C0 (matScale (finSum (fun i => signR (x i))) C1)
      M (fun _ => false) = matScale s_pos (matId (2 * d)))
    (htrue_mat :
      let M : (Fin N → Bool) → Mat (2 * d) (2 * d) R :=
        fun x => matAdd C0 (matScale (finSum (fun i => signR (x i))) C1)
      M (fun _ => true) = matScale s_neg (matId (2 * d))) : False := by
  let k0 : Fin d := ⟨0, hd⟩
  let topIdx : Fin (2 * d) := finPairEncode ((0 : Fin 2), k0)
  let botIdx : Fin (2 * d) := finPairEncode ((1 : Fin 2), k0)
  have hC0 : C0 = rectMatKron (r0SubMat (R := R)) (matId d) := by
    funext i j
    have h := congrFun (congrFun hbal_mat i) j
    dsimp only [matAdd, matScale] at h
    rw [hbal, zero_mul, add_zero] at h
    exact h
  have hS_true : finSum (fun _ : Fin N => (signR true : R)) =
      -finSum (fun _ : Fin N => (signR false : R)) := by
    rw [← finSum_neg]
    exact finSum_congr (fun _ => rfl)
  have hsum_entry : ∀ idx : Fin (2 * d), C0 idx idx + C0 idx idx = s_pos + s_neg := by
    intro idx
    have hf := congrFun (congrFun hfalse_mat idx) idx
    have ht := congrFun (congrFun htrue_mat idx) idx
    dsimp only [matAdd, matScale, matId] at hf ht
    simp only [↓reduceIte, mul_one] at hf ht
    rw [hS_true] at ht
    calc C0 idx idx + C0 idx idx
        = (C0 idx idx + finSum (fun _ : Fin N => (signR false : R)) * C1 idx idx) +
          (C0 idx idx + -finSum (fun _ : Fin N => (signR false : R)) * C1 idx idx) := by poly_ring_r
      _ = s_pos + s_neg := by rw [hf, ht]
  have hC0_top : C0 topIdx topIdx = 1 := by
    rw [hC0]
    unfold rectMatKron topIdx
    rw [finPairSplit_encode]
    simp [r0SubMat, matId, mul_one]
  have hC0_bot : C0 botIdx botIdx = -1 := by
    rw [hC0]
    unfold rectMatKron botIdx
    rw [finPairSplit_encode]
    simp [r0SubMat, matId, mul_one]
  have hsum_top : (1 : R) + 1 = s_pos + s_neg := by
    rw [← hC0_top]; exact hsum_entry topIdx
  have hsum_bot : (-1 : R) + -1 = s_pos + s_neg := by
    rw [← hC0_bot]; exact hsum_entry botIdx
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

/-! ### Part 4: Character-Table Histogram & Moment-Formula Arithmetic Checks

Note on scope: this section evaluates closed-form integer and `Z[φ]` character-table
histograms and Kueng–Gross / Haar moment recurrences from the finite-group design literature.
No finite matrix groups, matrix traces, or Haar integrals are constructed in this section. -/

section CharacterHistogramMoments

/-- Character-table power sum `(2^n)^{2k}` for the `n`-qubit projective Pauli histogram
    (`1` term of squared trace `4^n` and `4^n - 1` terms of trace `0`). -/
def pauliCharHistogram (n k : Nat) : Nat := (2 ^ n) ^ (2 * k)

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

/-- At `k = 1`, `pauliCharHistogram n 1 = 1 * 4^n`. -/
theorem pauliCharHistogram_k1_eq_four_pow (n : Nat) : pauliCharHistogram n 1 = 1 * 4 ^ n := by
  unfold pauliCharHistogram
  rw [Nat.mul_one, Nat.one_mul, two_pow_sq_eq_four_pow]

/-- At `k = 2` with `1 ≤ n`, `pauliCharHistogram n 2 = 4^n * 4^n > 2 * 4^n`. -/
theorem pauliCharHistogram_k2_exceeds_two_mul_four_pow {n : Nat} (hn : 1 ≤ n) :
    pauliCharHistogram n 2 = 4 ^ n * 4 ^ n ∧ 2 * 4 ^ n < pauliCharHistogram n 2 ∧ 2 < 2 ^ n + 1 := by
  unfold pauliCharHistogram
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

/-- Literature character-table histogram polynomial for the order-`216` single-qutrit
    projective Clifford conjugacy counts (`1` at `9`, `24` at `3`, `135` at `1`, `56` at `0`). -/
def qutritCl1CharHistogram (k : Nat) : Nat :=
  9 ^ k + 24 * 3 ^ k + 135 * 1 ^ k + 56 * 0 ^ k

/-- Arithmetic evaluation of `qutritCl1CharHistogram` at `k = 1, 2, 3, 4` (`216 * {1, 2, 7, 40}`). -/
theorem qutritCl1CharHistogram_moments :
    1 + 24 + 135 + 56 = 216 ∧
      qutritCl1CharHistogram 1 = 216 * 1 ∧
      qutritCl1CharHistogram 2 = 216 * 2 ∧
      qutritCl1CharHistogram 3 = 216 * 7 ∧
      qutritCl1CharHistogram 4 = 216 * 40 := by
  decide

/-- Closed-form Kueng–Gross stabilizer moment numerator `∏_{i=0}^{k-2}(2^i + 1)` and denominator
    `2^n ∏_{i=0}^{k-2}(2^n + 2^i)` compared against the Haar formula `k! / ∏_{j=0}^{k-1}(2^n + j)`. -/
def stabMomentFormulaNum : Nat → Nat
  | 0 => 1
  | 1 => 1
  | k + 2 => stabMomentFormulaNum (k + 1) * (2 ^ k + 1)

def stabMomentFormulaDen (n : Nat) : Nat → Nat
  | 0 => 1
  | 1 => 2 ^ n
  | k + 2 => stabMomentFormulaDen n (k + 1) * (2 ^ n + 2 ^ k)

def haarStateMomentFormulaNum : Nat → Nat
  | 0 => 1
  | k + 1 => haarStateMomentFormulaNum k * (k + 1)

def haarStateMomentFormulaDen (n : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => haarStateMomentFormulaDen n k * (2 ^ n + k)

/-- Cross-multiplied equality of the closed-form stabilizer and Haar state-moment formulas at
    `k = 1, 2, 3` for every `n : Nat`. -/
theorem stabMomentFormula_eq_haar_k1_to_k3 (n : Nat) :
    stabMomentFormulaNum 1 * haarStateMomentFormulaDen n 1 =
        haarStateMomentFormulaNum 1 * stabMomentFormulaDen n 1 ∧
      stabMomentFormulaNum 2 * haarStateMomentFormulaDen n 2 =
        haarStateMomentFormulaNum 2 * stabMomentFormulaDen n 2 ∧
      stabMomentFormulaNum 3 * haarStateMomentFormulaDen n 3 =
        haarStateMomentFormulaNum 3 * stabMomentFormulaDen n 3 := by
  simp only [stabMomentFormulaNum, stabMomentFormulaDen,
    haarStateMomentFormulaNum, haarStateMomentFormulaDen,
    Nat.one_mul, Nat.add_zero]
  exact ⟨by omega, trivial, trivial⟩

/-- Exact `k = 4` cross-multiplied difference between the closed-form stabilizer and Haar
    4th-moment formulas: `6 * 2^n * (2^n + 1) * (2^n + 2) * (2^n - 1) > 0` for all `n ≥ 1`. -/
theorem stabMomentFormula_exceeds_haar_k4 {n : Nat} (hn : 1 ≤ n) :
    (stabMomentFormulaNum 4 : Int) * haarStateMomentFormulaDen n 4 -
        (haarStateMomentFormulaNum 4 : Int) * stabMomentFormulaDen n 4 =
      6 * (2 ^ n : Int) * ((2 ^ n : Int) + 1) * ((2 ^ n : Int) + 2) * ((2 ^ n : Int) - 1) ∧
      haarStateMomentFormulaNum 4 * stabMomentFormulaDen n 4 <
        stabMomentFormulaNum 4 * haarStateMomentFormulaDen n 4 := by
  have hdiff :
      (stabMomentFormulaNum 4 : Int) * haarStateMomentFormulaDen n 4 -
          (haarStateMomentFormulaNum 4 : Int) * stabMomentFormulaDen n 4 =
        6 * (2 ^ n : Int) * ((2 ^ n : Int) + 1) * ((2 ^ n : Int) + 2) * ((2 ^ n : Int) - 1) := by
    simp only [stabMomentFormulaNum, stabMomentFormulaDen,
      haarStateMomentFormulaNum, haarStateMomentFormulaDen]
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
  have hlt_int : (haarStateMomentFormulaNum 4 * stabMomentFormulaDen n 4 : Nat) <
      ((stabMomentFormulaNum 4 * haarStateMomentFormulaDen n 4 : Nat) : Int) := by
    push_cast at hprod_pos ⊢; omega
  exact Int.ofNat_lt.mp hlt_int

/-- Literature character-table `|Tr|²` histograms for the order-`11,520` 2-qubit projective
    Clifford group and the order-`25,920` Witting group `PSp(4, F₃)` in dimension `4`. -/
def qubitCl2CharHistogram (k : Nat) : Nat :=
  3825 * 0 ^ k + 4864 * 1 ^ k + 2400 * 2 ^ k + 400 * 4 ^ k + 30 * 8 ^ k + 1 * 16 ^ k

def wittingPSp43CharHistogram (k : Nat) : Nat :=
  7155 * 0 ^ k + 15744 * 1 ^ k + 2160 * 3 ^ k + 780 * 4 ^ k + 80 * 7 ^ k + 1 * 16 ^ k

/-- Arithmetic evaluation of `qubitCl2CharHistogram` and `wittingPSp43CharHistogram` at
    `k = 1, 2, 3, 4` (`{1, 2, 6, 29}` and `{1, 2, 6, 25}`). -/
theorem d4_charHistogram_moments :
    3825 + 4864 + 2400 + 400 + 30 + 1 = 11520 ∧
      qubitCl2CharHistogram 1 = 11520 * 1 ∧
      qubitCl2CharHistogram 2 = 11520 * 2 ∧
      qubitCl2CharHistogram 3 = 11520 * 6 ∧
      qubitCl2CharHistogram 4 = 11520 * 29 ∧
      7155 + 15744 + 2160 + 780 + 80 + 1 = 25920 ∧
      wittingPSp43CharHistogram 1 = 25920 * 1 ∧
      wittingPSp43CharHistogram 2 = 25920 * 2 ∧
      wittingPSp43CharHistogram 3 = 25920 * 6 ∧
      wittingPSp43CharHistogram 4 = 25920 * 25 := by
  decide

/-- Lookup table of Catalan numbers `C₁..₆ = 1, 2, 5, 14, 42, 132` (the `SU(2)` Haar frame
    moments in dimension `2`), alongside literature character-table histograms for `S₄ = 2O/{±I}`
    and `A₅ = 2I/{±I}` over `Int` and `Z[φ]`. -/
def catalanMomentTable : Nat → Int
  | 1 => 1 | 2 => 2 | 3 => 5 | 4 => 14 | 5 => 42 | 6 => 132 | _ => 0

def twoOCharHistogram (k : Nat) : Int :=
  4 ^ k + 8 * 1 ^ k + 6 * 2 ^ k

/-- Arithmetic evaluation of `twoOCharHistogram` against `catalanMomentTable` at `k = 1..4`
    (`24 * {1, 2, 5, 15}`, with `14 < 15`). -/
theorem twoOCharHistogram_moments :
    1 + 9 + 8 + 6 = 24 ∧
      twoOCharHistogram 1 = 24 * catalanMomentTable 1 ∧
      twoOCharHistogram 2 = 24 * catalanMomentTable 2 ∧
      twoOCharHistogram 3 = 24 * catalanMomentTable 3 ∧
      twoOCharHistogram 4 = 24 * 15 ∧ catalanMomentTable 4 < 15 := by
  decide

/-- Character-table histogram sum in `Z[φ]` for the `A₅ = 2I / {±I}` squared-trace table:
    `1 · 4^k + 15 · 0^k + 20 · 1^k + 12 · ((φ²)^k + (φ̄²)^k)`. -/
def twoICharHistogramZPhi (k : Nat) : ZPhi :=
  ZPhi.add (ZPhi.ofInt ((4 : Int) ^ k + 20 * (1 : Int) ^ k + 15 * (0 : Int) ^ k))
    (ZPhi.mul (ZPhi.ofInt 12)
      (ZPhi.add (ZPhi.pow ZPhi.phiSq k) (ZPhi.pow (ZPhi.conj ZPhi.phiSq) k)))

/-- Exact `Z[φ]` evaluation of `twoICharHistogramZPhi` at `k = 1..6`: the irrational `φ`
    components cancel, matching `60 * catalanMomentTable k` for `k = 1..5` and giving
    `60 * 133` (`132 < 133`) at `k = 6`. -/
theorem twoICharHistogramZPhi_moments :
    1 + 15 + 20 + 12 + 12 = 60 ∧
      twoICharHistogramZPhi 1 = ZPhi.ofInt (60 * catalanMomentTable 1) ∧
      twoICharHistogramZPhi 2 = ZPhi.ofInt (60 * catalanMomentTable 2) ∧
      twoICharHistogramZPhi 3 = ZPhi.ofInt (60 * catalanMomentTable 3) ∧
      twoICharHistogramZPhi 4 = ZPhi.ofInt (60 * catalanMomentTable 4) ∧
      twoICharHistogramZPhi 5 = ZPhi.ofInt (60 * catalanMomentTable 5) ∧
      twoICharHistogramZPhi 6 = ZPhi.ofInt (60 * 133) ∧
      catalanMomentTable 6 < 133 := by
  decide

end CharacterHistogramMoments

/-! ### Part 5: Clean Controlled-Diagonal Restoration, Bent Hyperplane Vanishing, & 4-Query `DQC₁` Trace -/

section DictatorAndSelfDualTrap

open CommRingOps

/-- Controlled phase oracle `O_d = |0⟩⟨0| ⊗ I_N + |1⟩⟨1| ⊗ diag(d)` on `Fin 2 × Fin N`
    (encoded in `Fin (2 * N)` via `finPairEncode`/`finPairDecode`). -/
def ctrlDiagOracle {N : Nat} {R : Type} [Zero R] [One R] (hN : 0 < N) (d : Fin N → R) :
    Mat (2 * N) (2 * N) R :=
  fun p q =>
    if p = q then
      if (finPairDecode hN p).1.val = 0 then 1 else d (finPairDecode hN p).2
    else 0

/-- Clean initial state `|ψ⟩ ⊗ |0^m⟩` on `Fin 2 × Fin N` (`0^m` represented by `⟨0, hN⟩`). -/
def cleanZeroVec {N : Nat} {R : Type} [Zero R] (hN : 0 < N) (ψ : Fin 2 → R) :
    Fin (2 * N) → R :=
  fun q => if (finPairDecode hN q).2 = ⟨0, hN⟩ then ψ (finPairDecode hN q).1 else 0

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
    rcases Decidable.em ((finPairDecode hN i).1.val = 0) with hz | hnz
    · simp only [hz, ↓reduceIte]; exact one_mul 1
    · simp only [hnz, ↓reduceIte]; exact hd (finPairDecode hN i).2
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
      ctrlDiagOracle hN d (finPairEncode (b', a')) (finPairEncode (b, ⟨0, hN⟩)) =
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
      simp only [and_self, ↓reduceIte, finPairDecode_encode hN]
    · have henc : finPairEncode (b', a') ≠ finPairEncode (b, ⟨0, hN⟩) :=
        fun h => hpair (finPairEncode_injective h)
      have hand : ¬ (b' = b ∧ a' = ⟨0, hN⟩) :=
        fun ⟨hb, ha⟩ => hpair (Prod.ext hb ha)
      simp only [henc, hand, ↓reduceIte]
  · funext p
    rw [finSum_eq_single p (fun q hqp => by
      unfold ctrlDiagOracle
      simp [Ne.symm hqp, zero_mul])]
    unfold ctrlDiagOracle cleanZeroVec
    simp only [↓reduceIte]
    rcases Decidable.em ((finPairDecode hN p).2 = ⟨0, hN⟩) with ha | ha
    · simp only [ha, ↓reduceIte]
      rcases hb : (finPairDecode hN p).1 with ⟨bv, hbv⟩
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
        if finXor g then -1 else 1
  | 0, _ => rfl
  | m + 1, g => by
      simp only [finSum, finXor]
      rw [Int.pow_add, neg_one_pow_finSum_ite (fun j : Fin m => g j.castSucc)]
      have hstep : ∀ b1 b2 : Bool,
          (if b1 then (-1 : Int) else 1) * (-1) ^ (if b2 then 1 else 0) =
            if xor b1 b2 then -1 else 1 := by decide
      exact hstep (finXor (fun j : Fin m => g j.castSucc)) (g (Fin.last m))

theorem walshChar_eq_if_bitVecDot {m : Nat} (w z : Fin m → Bool) :
    walshChar w z = if bitVecDot z w then -1 else 1 := by
  rw [bitVecDot_comm z w]
  unfold walshChar andCount bitVecDot
  exact neg_one_pow_finSum_ite (fun k => w k && z k)

/-- **Directional-Derivative Bent Hyperplane Vanishing (`bent_deriv_walsh_vanishes_off_hyperplane`)**:
    For **every** `f : (Fin m → Bool) → Int` and **every** shift `z` and frequency `w` with
    `bitVecDot z w = true` (`z · w = 1 mod 2`), the Walsh coefficient of the autocorrelation
    slice `x ↦ f(x ⊕ z) f(x)` at `w` vanishes identically:
    `∑_x (-1)^{w · x} f(x ⊕ z) f(x) = 0` (via the involution `x ↦ x ⊕ z` negating `χ_w(x)`
    while leaving `f(x ⊕ z) f(x)` invariant). -/
theorem bent_deriv_walsh_vanishes_off_hyperplane {m : Nat}
    (f : BoolCubeFn m) {z w : Fin m → Bool} (hzw : bitVecDot z w = true) :
    cubeSum (fun x => walshChar w x * (f (vecXor x z) * f x)) = 0 := by
  have hwz : walshChar w z = -1 := by
    rw [walshChar_eq_if_bitVecDot, hzw]
    rfl
  let term : BoolCubeFn m := fun x => walshChar w x * (f (vecXor x z) * f x)
  have hshift := cubeSum_vecXor_right term z
  have hneg : (fun x => term (vecXor x z)) = (fun x => -term x) := by
    funext x
    dsimp only [term]
    rw [walshChar_xor_right, hwz, vecXor_cancel_right]
    poly_ring_r
  rw [hneg, cubeSum_neg] at hshift
  have hdouble : cubeSum term + cubeSum term = 0 := by
    calc cubeSum term + cubeSum term
        = -cubeSum term + cubeSum term := by conv => lhs; arg 1; rw [← hshift]
      _ = 0 := CommRingOps.neg_add _
  exact eq_zero_of_add_self_eq_zero hdouble

section DQC1FourQueryTrace

variable {R : Type} [CommRingOps R]

/-- Cyclicity of matrix trace over any `CommRingOps R`: `Tr(A B) = Tr(B A)`. -/
theorem matTrace_mul_comm {M K : Nat} (A : Mat M K R) (B : Mat K M R) :
    matTrace (matMul A B) = matTrace (matMul B A) := by
  unfold matTrace matMul
  rw [finSum_comm]
  exact finSum_congr (fun l => finSum_congr (fun i => mul_comm (A i l) (B l i)))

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

/-- **4-Query `DQC₁` Self-Dual Bent-Shift Trace Separation (`dqc1_self_dual_bent_shift_leak`)**:
    Composing `dqc1_four_query_self_dual_trace` with the unnormalized Walsh–Hadamard matrix
    `W = walshMat m` (`W² = 2^m I`, `W_{i,j} W_{j,i} = 1`), for any `±1`-valued function
    `f : BoolCubeFn m` (`f(x)² = 1`) and shift `s : Fin m → Bool`, let
    `V s = W · diag(g_s) · W · diag(f) · W` where `g_s = bentShiftDual f s`. Then:
    - at `s = 0^m` (YES), `matTrace (matMul (V 0^m) (V 0^m)) = (2^m)^2 * (2^m)^2`
      (normalized `2^{-m} Tr(V_norm²) = 1`);
    - at every `s ≠ 0^m` (NO), `matTrace (matMul (V s) (V s)) = 0`. -/
theorem dqc1_self_dual_bent_shift_leak {m : Nat} (f : BoolCubeFn m)
    (hbent : ∀ x : Fin m → Bool, f x * f x = 1) :
    let W : Mat (2 ^ m) (2 ^ m) Int := walshMat m
    let V : (Fin m → Bool) → Mat (2 ^ m) (2 ^ m) Int := fun s =>
      matMul W (matMul (diagMat (fun i => bentShiftDual f s (decodeBits i)))
        (matMul W (matMul (diagMat (fun i => f (decodeBits i))) W)))
    matTrace (matMul (V (fun _ => false)) (V (fun _ => false))) =
        ((2 ^ m : Int) * (2 ^ m)) * ((2 ^ m : Int) * (2 ^ m)) ∧
      (∀ s : Fin m → Bool, s ≠ (fun _ => false) →
        matTrace (matMul (V s) (V s)) = 0) := by
  intro W V
  have hW2 : matMul W W = matScale (natCast (2 ^ m)) (matId (2 ^ m)) :=
    walshMat_mul_self (R := Int) m
  have hflat : ∀ i j : Fin (2 ^ m), W i j * W j i = 1 := by
    intro i j
    dsimp only [W, walshMat]
    rw [bitVecDot_comm (decodeBits j) (decodeBits i)]
    exact signR_sq _
  have htrace : ∀ s : Fin m → Bool,
      matTrace (matMul (V s) (V s)) =
        ((2 ^ m : Int) * (2 ^ m)) *
          (cubeSum (fun x => f x * bentShiftDual f s x) *
            cubeSum (fun x => f x * bentShiftDual f s x)) := by
    intro s
    have htr := dqc1_four_query_self_dual_trace W (natCast (2 ^ m)) 1 hW2 hflat
      (fun i => f (decodeBits i)) (fun i => bentShiftDual f s (decodeBits i))
    dsimp only at htr
    rw [htr, ← cubeSum_eq_finSum (fun x => f x * bentShiftDual f s x)]
    have hcast : (natCast (2 ^ m) : Int) = (2 : Int) ^ m := by
      have hnat : ∀ k : Nat, (natCast k : Int) = (k : Int) := fun k => by
        induction k with
        | zero => rfl
        | succ k ih =>
            show (natCast k : Int) + 1 = ((k + 1 : Nat) : Int)
            rw [ih]; omega
      rw [hnat, Int.natCast_pow]
      rfl
    rw [hcast]
    poly_ring_r
  refine ⟨?_, ?_⟩
  · rw [htrace (fun _ => false), bent_shift_forrelation_yes f hbent]
  · intro s hs
    rw [htrace s, bent_shift_forrelation_zero f hbent hs, Int.zero_mul, Int.mul_zero]

end DictatorAndSelfDualTrap

end PvPCore
