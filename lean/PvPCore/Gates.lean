/-
  PvPCore/Gates.lean
  Choice-free polymorphic standard quantum gates and their exact algebraic laws.
-/

import PvPCore.Algebra
import PvPCore.FinProd

namespace PvPCore

/-- One-qubit Pauli `X`. -/
def pauliXMat {R : Type} [Zero R] [One R] : Mat 2 2 R :=
  fun i j => if i.val + j.val = 1 then 1 else 0

/-- One-qubit Pauli `Z`. -/
def pauliZMat {R : Type} [Zero R] [One R] [Neg R] : Mat 2 2 R :=
  fun i j => match i.val, j.val with
    | 0, 0 => 1
    | 1, 1 => -1
    | _, _ => 0

/-- Computational-basis projector `|0⟩⟨0|`. -/
def proj0Mat {R : Type} [Zero R] [One R] : Mat 2 2 R :=
  fun i j => if i.val = 0 ∧ j.val = 0 then 1 else 0

/-- Computational-basis projector `|1⟩⟨1|`. -/
def proj1Mat {R : Type} [Zero R] [One R] : Mat 2 2 R :=
  fun i j => if i.val = 1 ∧ j.val = 1 then 1 else 0

/-- Symbolic one-qubit Hadamard `[[h, h], [h, -h]]`. -/
def symHadamard2Mat {R : Type} [Neg R] (h : R) : Mat 2 2 R :=
  Fin.cases
    (Fin.cases h (Fin.cases h (fun x => Fin.elim0 x)))
    (Fin.cases (Fin.cases h (Fin.cases (-h) (fun x => Fin.elim0 x))) (fun x => Fin.elim0 x))

/-- Two-qubit SWAP. -/
def swap4Mat {R : Type} [Zero R] [One R] : Mat 4 4 R := fun i j =>
  let target : Nat :=
    match j.val with
    | 1 => 2
    | 2 => 1
    | k => k
  if i.val = target then 1 else 0

/-- Two-qubit controlled-`Z`. -/
def cz4Mat {R : Type} [Zero R] [One R] [Neg R] : Mat 4 4 R := fun i j =>
  if i = j then (if i.val = 3 then -1 else 1) else 0

/-- Ancilla-zero controlled-`Z`, with diagonal `(1, 1, -1, 1)`. -/
def ctrlZeroZ4Mat {R : Type} [Zero R] [One R] [Neg R] : Mat 4 4 R :=
  fun i j => match i.val, j.val with
    | 0, 0 => 1
    | 1, 1 => 1
    | 2, 2 => -1
    | 3, 3 => 1
    | _, _ => 0

/-- Two-qubit CNOT with the high wire controlling the low wire. -/
def cnot4Mat {R : Type} [Zero R] [One R] : Mat 4 4 R := fun i j =>
  let target : Nat :=
    match j.val with
    | 2 => 3
    | 3 => 2
    | k => k
  if i.val = target then 1 else 0

/-- Three-qubit Toffoli, exchanging basis states six and seven. -/
def toffoli8Mat {R : Type} [Zero R] [One R] : Mat 8 8 R := fun i j =>
  let target : Nat :=
    match j.val with
    | 6 => 7
    | 7 => 6
    | k => k
  if i.val = target then 1 else 0

section GateAlgebra

open CommRingOps

variable {R : Type} [CommRingOps R]

theorem symHadamard2Mat_eq_match (h : R) :
    symHadamard2Mat h = fun i j => match i.val, j.val with
      | 1, 1 => -h
      | _, _ => h := by
  funext i j
  refine Fin.cases ?_ (fun a => ?_) i
  · refine Fin.cases ?_ (fun b => ?_) j
    · rfl
    · refine Fin.cases ?_ (fun b => Fin.elim0 b) b
      rfl
  · refine Fin.cases ?_ (fun a => Fin.elim0 a) a
    refine Fin.cases ?_ (fun b => ?_) j
    · rfl
    · refine Fin.cases ?_ (fun b => Fin.elim0 b) b
      rfl

theorem pauliXMat_transpose : transpose (pauliXMat : Mat 2 2 R) = pauliXMat := by
  funext ⟨i, hi⟩ ⟨j, hj⟩
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> rfl

theorem pauliZMat_transpose : transpose (pauliZMat : Mat 2 2 R) = pauliZMat := by
  funext ⟨i, hi⟩ ⟨j, hj⟩
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> rfl

theorem proj0Mat_transpose : transpose (proj0Mat : Mat 2 2 R) = proj0Mat := by
  funext ⟨i, hi⟩ ⟨j, hj⟩
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> rfl

theorem proj1Mat_transpose : transpose (proj1Mat : Mat 2 2 R) = proj1Mat := by
  funext ⟨i, hi⟩ ⟨j, hj⟩
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> rfl

theorem symHadamard2Mat_transpose (h : R) :
    transpose (symHadamard2Mat h) = symHadamard2Mat h := by
  simp only [symHadamard2Mat_eq_match]
  funext ⟨i, hi⟩ ⟨j, hj⟩
  rcases (show i = 0 ∨ i = Fin.last 1 by simp only [Fin.val_last]; omega) with rfl | rfl <;>
    rcases (show j = 0 ∨ j = Fin.last 1 by simp only [Fin.val_last]; omega) with rfl | rfl <;> rfl

theorem pauliXMat_mul_self : matMul (pauliXMat : Mat 2 2 R) pauliXMat = matId 2 := by
  funext ⟨i, hi⟩ ⟨j, hj⟩
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;>
    simp (config := { decide := true }) [matMul, finSum, pauliXMat, matId] <;> poly_ring_r

theorem pauliZMat_mul_self : matMul (pauliZMat : Mat 2 2 R) pauliZMat = matId 2 := by
  funext ⟨i, hi⟩ ⟨j, hj⟩
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;>
    simp (config := { decide := true }) [matMul, finSum, pauliZMat, matId] <;> poly_ring_r

theorem proj0Mat_mul_self : matMul (proj0Mat : Mat 2 2 R) proj0Mat = proj0Mat := by
  funext ⟨i, hi⟩ ⟨j, hj⟩
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;>
    simp (config := { decide := true }) [matMul, finSum, proj0Mat] <;> poly_ring_r

theorem proj1Mat_mul_self : matMul (proj1Mat : Mat 2 2 R) proj1Mat = proj1Mat := by
  funext ⟨i, hi⟩ ⟨j, hj⟩
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;>
    simp (config := { decide := true }) [matMul, finSum, proj1Mat] <;> poly_ring_r

theorem proj0Mat_mul_proj1Mat : matMul (proj0Mat : Mat 2 2 R) proj1Mat = matZero 2 2 := by
  funext ⟨i, hi⟩ ⟨j, hj⟩
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;>
    simp (config := { decide := true }) [matMul, finSum, proj0Mat, proj1Mat, matZero] <;> poly_ring_r

theorem proj1Mat_mul_proj0Mat : matMul (proj1Mat : Mat 2 2 R) proj0Mat = matZero 2 2 := by
  funext ⟨i, hi⟩ ⟨j, hj⟩
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;>
    simp (config := { decide := true }) [matMul, finSum, proj0Mat, proj1Mat, matZero] <;> poly_ring_r

theorem proj0Mat_add_proj1Mat : matAdd (proj0Mat : Mat 2 2 R) proj1Mat = matId 2 := by
  funext ⟨i, hi⟩ ⟨j, hj⟩
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;>
    simp [matAdd, proj0Mat, proj1Mat, matId] <;> poly_ring_r

theorem symHadamard2Mat_mul_self (h : R) (hh : h * h + h * h = 1) :
    matMul (symHadamard2Mat h) (symHadamard2Mat h) = matId 2 := by
  simp only [symHadamard2Mat_eq_match]
  funext ⟨i, hi⟩ ⟨j, hj⟩
  rcases (show i = 0 ∨ i = Fin.last 1 by simp only [Fin.val_last]; omega) with rfl | rfl <;>
    rcases (show j = 0 ∨ j = Fin.last 1 by simp only [Fin.val_last]; omega) with rfl | rfl <;>
    simp (config := { decide := true }) [matMul, finSum, matId] <;>
    (rw [zero_add]; first | exact hh | (rw [neg_mul_neg]; exact hh) | poly_ring_r)

theorem pauliXMat_orthogonal :
    matMul (transpose (pauliXMat : Mat 2 2 R)) pauliXMat = matId 2 ∧
      matMul (pauliXMat : Mat 2 2 R) (transpose pauliXMat) = matId 2 := by
  constructor <;> rw [pauliXMat_transpose, pauliXMat_mul_self]

theorem pauliZMat_transpose_mul : matMul (transpose (pauliZMat : Mat 2 2 R)) pauliZMat = matId 2 := by
  rw [pauliZMat_transpose, pauliZMat_mul_self]

theorem pauliZMat_orthogonal :
    matMul (transpose (pauliZMat : Mat 2 2 R)) pauliZMat = matId 2 ∧
      matMul (pauliZMat : Mat 2 2 R) (transpose pauliZMat) = matId 2 := by
  constructor <;> rw [pauliZMat_transpose, pauliZMat_mul_self]

theorem symHadamard2Mat_orthogonal (h : R) (hh : h * h + h * h = 1) :
    matMul (transpose (symHadamard2Mat h)) (symHadamard2Mat h) = matId 2 ∧
      matMul (symHadamard2Mat h) (transpose (symHadamard2Mat h)) = matId 2 := by
  rw [symHadamard2Mat_transpose]
  exact ⟨symHadamard2Mat_mul_self h hh, symHadamard2Mat_mul_self h hh⟩

theorem ctrlZeroZ4Mat_eq_if :
    (ctrlZeroZ4Mat : Mat 4 4 R) = fun i j =>
      if i = j then (if i.val = 2 then -1 else 1) else 0 := by
  funext ⟨i, hi⟩ ⟨j, hj⟩
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl

theorem swap4Mat_eq_flip :
    (swap4Mat : Mat 4 4 R) = fun p q =>
      if q.val = (p.val % 2) * 2 + p.val / 2 then 1 else 0 := by
  funext ⟨i, hi⟩ ⟨j, hj⟩
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;>
    simp (config := { decide := true }) [swap4Mat]

theorem swap4Mat_transpose : transpose (swap4Mat : Mat 4 4 R) = swap4Mat := by
  funext ⟨i, hi⟩ ⟨j, hj⟩
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl

theorem cz4Mat_transpose : transpose (cz4Mat : Mat 4 4 R) = cz4Mat := by
  funext ⟨i, hi⟩ ⟨j, hj⟩
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl

theorem ctrlZeroZ4Mat_transpose : transpose (ctrlZeroZ4Mat : Mat 4 4 R) = ctrlZeroZ4Mat := by
  funext ⟨i, hi⟩ ⟨j, hj⟩
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl

theorem cnot4Mat_transpose : transpose (cnot4Mat : Mat 4 4 R) = cnot4Mat := by
  funext ⟨i, hi⟩ ⟨j, hj⟩
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl

theorem toffoli8Mat_transpose : transpose (toffoli8Mat : Mat 8 8 R) = toffoli8Mat := by
  funext ⟨i, hi⟩ ⟨j, hj⟩
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem swap4Mat_mul_self : matMul (swap4Mat : Mat 4 4 R) swap4Mat = matId 4 := by
  funext ⟨i, hi⟩ ⟨j, hj⟩
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;>
    simp (config := { decide := true }) [matMul, finSum, swap4Mat, matId] <;> poly_ring_r

theorem cz4Mat_mul_self : matMul (cz4Mat : Mat 4 4 R) cz4Mat = matId 4 := by
  funext ⟨i, hi⟩ ⟨j, hj⟩
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;>
    simp (config := { decide := true }) [matMul, finSum, cz4Mat, matId] <;> poly_ring_r

theorem ctrlZeroZ4Mat_mul_self : matMul (ctrlZeroZ4Mat : Mat 4 4 R) ctrlZeroZ4Mat = matId 4 := by
  simp only [ctrlZeroZ4Mat_eq_if]
  funext ⟨i, hi⟩ ⟨j, hj⟩
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;>
    simp (config := { decide := true }) [matMul, finSum, matId] <;>
      poly_ring_r

theorem cnot4Mat_mul_self : matMul (cnot4Mat : Mat 4 4 R) cnot4Mat = matId 4 := by
  funext ⟨i, hi⟩ ⟨j, hj⟩
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;>
    simp (config := { decide := true }) [matMul, finSum, cnot4Mat, matId] <;> poly_ring_r

theorem toffoli8Mat_mul_self : matMul (toffoli8Mat : Mat 8 8 R) toffoli8Mat = matId 8 := by
  funext ⟨i, hi⟩ ⟨j, hj⟩
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp (config := { decide := true }) [matMul, finSum, toffoli8Mat, matId] <;> poly_ring_r

theorem swap4Mat_orthogonal :
    matMul (transpose (swap4Mat : Mat 4 4 R)) swap4Mat = matId 4 ∧
      matMul (swap4Mat : Mat 4 4 R) (transpose swap4Mat) = matId 4 := by
  constructor <;> rw [swap4Mat_transpose, swap4Mat_mul_self]

theorem cz4Mat_orthogonal :
    matMul (transpose (cz4Mat : Mat 4 4 R)) cz4Mat = matId 4 ∧
      matMul (cz4Mat : Mat 4 4 R) (transpose cz4Mat) = matId 4 := by
  constructor <;> rw [cz4Mat_transpose, cz4Mat_mul_self]

theorem ctrlZeroZ4Mat_orthogonal :
    matMul (transpose (ctrlZeroZ4Mat : Mat 4 4 R)) ctrlZeroZ4Mat = matId 4 ∧
      matMul (ctrlZeroZ4Mat : Mat 4 4 R) (transpose ctrlZeroZ4Mat) = matId 4 := by
  constructor <;> rw [ctrlZeroZ4Mat_transpose, ctrlZeroZ4Mat_mul_self]

theorem cnot4Mat_orthogonal :
    matMul (transpose (cnot4Mat : Mat 4 4 R)) cnot4Mat = matId 4 ∧
      matMul (cnot4Mat : Mat 4 4 R) (transpose cnot4Mat) = matId 4 := by
  constructor <;> rw [cnot4Mat_transpose, cnot4Mat_mul_self]

theorem toffoli8Mat_orthogonal :
    matMul (transpose (toffoli8Mat : Mat 8 8 R)) toffoli8Mat = matId 8 ∧
      matMul (toffoli8Mat : Mat 8 8 R) (transpose toffoli8Mat) = matId 8 := by
  constructor <;> rw [toffoli8Mat_transpose, toffoli8Mat_mul_self]

end GateAlgebra

end PvPCore
