/-
  PvPCore/KoszulGoI.lean
  Z_2-graded fermionic super-algebra, symmetric monoidal Koszul braiding (Yang-Baxter & hexagon),
  fermion-parity superselection closure under causal FinGoI feedback, 4-Majorana Clifford algebra
  and logical qubit encoding, and the 1D planar matchgate Wick/Pfaffian identity vs. 2D fSWAP /
  bosonic SWAP crossing obstruction.
  100% `Classical.choice`-free, `sorryAx`-free, and `Lean.ofReduceBool`-free.
-/

import PvPCore.PositivMonotone
import PvPCore.ComplexPair

namespace PvPCore

open CommRingOps

/-! ### Section 1: `Z_2`-Graded Super-Matrices, Parity Involution, Supercommutator, & Supertrace -/

/-- Parity-even, parity-odd, and `Z_2`-homogeneous rectangular and square super-matrices. -/
def IsEvenHom {m n : Nat} {R : Type} [Zero R] (π1 : Fin m → Bool) (π2 : Fin n → Bool) (A : Mat m n R) : Prop :=
  ∀ i : Fin m, ∀ j : Fin n, π1 i ≠ π2 j → A i j = 0
def IsOddHom {m n : Nat} {R : Type} [Zero R] (π1 : Fin m → Bool) (π2 : Fin n → Bool) (A : Mat m n R) : Prop :=
  ∀ i : Fin m, ∀ j : Fin n, π1 i = π2 j → A i j = 0
def IsHomogHom {m n : Nat} {R : Type} [Zero R]
    (π1 : Fin m → Bool) (π2 : Fin n → Bool) (deg : Bool) (A : Mat m n R) : Prop :=
  ∀ i : Fin m, ∀ j : Fin n, xor (π1 i) (π2 j) ≠ deg → A i j = 0
abbrev IsEvenMat {m : Nat} {R : Type} [Zero R] (π : Fin m → Bool) (A : Mat m m R) : Prop := IsEvenHom π π A
abbrev IsOddMat {m : Nat} {R : Type} [Zero R] (π : Fin m → Bool) (A : Mat m m R) : Prop := IsOddHom π π A
abbrev IsHomogMat {m : Nat} {R : Type} [Zero R] (π : Fin m → Bool) (deg : Bool) (A : Mat m m R) : Prop :=
  IsHomogHom π π deg A

instance {m n : Nat} {R : Type} [Zero R] [DecidableEq R] (π1 : Fin m → Bool) (π2 : Fin n → Bool)
    (A : Mat m n R) : Decidable (IsEvenHom π1 π2 A) := by unfold IsEvenHom; infer_instance
instance {m n : Nat} {R : Type} [Zero R] [DecidableEq R] (π1 : Fin m → Bool) (π2 : Fin n → Bool)
    (A : Mat m n R) : Decidable (IsOddHom π1 π2 A) := by unfold IsOddHom; infer_instance
instance {m n : Nat} {R : Type} [Zero R] [DecidableEq R] (π1 : Fin m → Bool) (π2 : Fin n → Bool)
    (deg : Bool) (A : Mat m n R) : Decidable (IsHomogHom π1 π2 deg A) := by unfold IsHomogHom; infer_instance

theorem isHomogHom_false_iff {m n : Nat} {R : Type} [Zero R]
    (π1 : Fin m → Bool) (π2 : Fin n → Bool) (A : Mat m n R) :
    IsHomogHom π1 π2 false A ↔ IsEvenHom π1 π2 A := by
  refine ⟨fun h i j hne => h i j ?_, fun h i j hxor => h i j (fun heq => ?_)⟩
  · cases h1 : π1 i <;> cases h2 : π2 j <;> first | exact absurd (h1.trans h2.symm) hne | decide
  · rw [heq] at hxor; cases h2 : π2 j <;> rw [h2] at hxor <;> exact hxor rfl

theorem isHomogHom_true_iff {m n : Nat} {R : Type} [Zero R]
    (π1 : Fin m → Bool) (π2 : Fin n → Bool) (A : Mat m n R) :
    IsHomogHom π1 π2 true A ↔ IsOddHom π1 π2 A := by
  refine ⟨fun h i j heq => h i j (by rw [heq]; cases π2 j <;> decide), fun h i j hxor => h i j ?_⟩
  cases h1 : π1 i <;> cases h2 : π2 j <;> first | rfl | (rw [h1, h2] at hxor; exact absurd rfl hxor)

/-- Diagonal fermion-parity involution `P = diag((-1)^{π(i)})`. -/
def parityDiag {m : Nat} {R : Type} [Zero R] [One R] [Neg R] (π : Fin m → Bool) : Mat m m R :=
  fun i j => if i = j then signR (π i) else 0

section GradedMatrixAlgebra
variable {R : Type} [CommRingOps R]

theorem matMul_parityDiag_left {m n : Nat} (π : Fin m → Bool) (A : Mat m n R) (i : Fin m) (j : Fin n) :
    matMul (parityDiag π) A i j = signR (π i) * A i j := by
  simp only [matMul, parityDiag]
  rw [finSum_congr (g := fun l => if i = l then signR (π i) * A i j else 0)
    (fun l => by by_cases h : i = l <;> simp [h, zero_mul])]
  exact finSum_single_right i _

theorem matMul_parityDiag_right {m n : Nat} (π : Fin n → Bool) (A : Mat m n R) (i : Fin m) (j : Fin n) :
    matMul A (parityDiag π) i j = A i j * signR (π j) := by
  simp only [matMul, parityDiag]
  rw [finSum_congr (g := fun l => if l = j then A i j * signR (π j) else 0)
    (fun l => by by_cases h : l = j <;> simp [h, mul_zero])]
  exact finSum_single j _

theorem IsEvenHom.comm_parityDiag {m n : Nat} {π1 : Fin m → Bool} {π2 : Fin n → Bool}
    {A : Mat m n R} (hA : IsEvenHom π1 π2 A) : matMul (parityDiag π1) A = matMul A (parityDiag π2) := by
  funext i j; rw [matMul_parityDiag_left, matMul_parityDiag_right]
  by_cases hp : π1 i = π2 j
  · rw [hp, mul_comm]
  · rw [hA i j hp, mul_zero, zero_mul]

theorem IsOddHom.anticomm_parityDiag {m n : Nat} {π1 : Fin m → Bool} {π2 : Fin n → Bool}
    {A : Mat m n R} (hA : IsOddHom π1 π2 A) : matMul (parityDiag π1) A = matNeg (matMul A (parityDiag π2)) := by
  funext i j; simp only [matNeg]; rw [matMul_parityDiag_left, matMul_parityDiag_right]
  by_cases hp : π1 i = π2 j
  · rw [hA i j hp]; poly_ring_r
  · rw [signR_ne hp]; poly_ring_r

private theorem two_mul_zero_of_sign_flip (h2 : ∀ x : R, x + x = 0 → x = 0)
    (b : Bool) (x : R) (h : x * signR b = -(signR b * x)) : x = 0 :=
  h2 x (by
    calc x + x = (x + x) * (signR b * signR b) := by rw [signR_sq]; poly_ring_r
      _ = (x * signR b - (-(signR b * x))) * signR b := by poly_ring_r
      _ = 0 := by rw [← h]; poly_ring_r)

/-- Over any 2-torsion-free `CommRingOps R`, `IsEvenMat π A ↔ P A = A P`. -/
theorem isEvenMat_iff_comm_parityDiag_of_noTwoTorsion {m : Nat}
    (h2 : ∀ x : R, x + x = 0 → x = 0) (π : Fin m → Bool) (A : Mat m m R) :
    IsEvenMat π A ↔ matMul (parityDiag π) A = matMul A (parityDiag π) := by
  refine ⟨IsEvenHom.comm_parityDiag, fun hcomm i j hne => ?_⟩
  have hij := congrFun (congrFun hcomm i) j
  rw [matMul_parityDiag_left, matMul_parityDiag_right, signR_ne hne] at hij
  exact two_mul_zero_of_sign_flip h2 (π j) (A i j) (by rw [← hij]; poly_ring_r)

/-- Over any 2-torsion-free `CommRingOps R`, `IsOddMat π A ↔ P A = -A P`. -/
theorem isOddMat_iff_anticomm_parityDiag_of_noTwoTorsion {m : Nat}
    (h2 : ∀ x : R, x + x = 0 → x = 0) (π : Fin m → Bool) (A : Mat m m R) :
    IsOddMat π A ↔ matMul (parityDiag π) A = matNeg (matMul A (parityDiag π)) := by
  refine ⟨IsOddHom.anticomm_parityDiag, fun hanti i j heq => ?_⟩
  have hij := congrFun (congrFun hanti i) j
  simp only [matNeg] at hij; rw [matMul_parityDiag_left, matMul_parityDiag_right, heq] at hij
  exact two_mul_zero_of_sign_flip h2 (π j) (A i j) (by
    calc A i j * signR (π j) = signR (π j) * A i j := mul_comm _ _
      _ = -(A i j * signR (π j)) := hij
      _ = -(signR (π j) * A i j) := by poly_ring_r)
end GradedMatrixAlgebra

section OrderedParityIff
variable {R : Type} [LinearOrderedCommRing R]

/-- Exact parity-involution characterization `IsEvenMat π A ↔ P A = A P` over any `LinearOrderedCommRing`. -/
theorem isEvenMat_iff_comm_parityDiag {m : Nat} (π : Fin m → Bool) (A : Mat m m R) :
    IsEvenMat π A ↔ matMul (parityDiag π) A = matMul A (parityDiag π) :=
  isEvenMat_iff_comm_parityDiag_of_noTwoTorsion (fun _ => eq_zero_of_add_self_eq_zero) π A

/-- Exact parity-involution characterization `IsOddMat π A ↔ P A = -A P` over any `LinearOrderedCommRing`. -/
theorem isOddMat_iff_anticomm_parityDiag {m : Nat} (π : Fin m → Bool) (A : Mat m m R) :
    IsOddMat π A ↔ matMul (parityDiag π) A = matNeg (matMul A (parityDiag π)) :=
  isOddMat_iff_anticomm_parityDiag_of_noTwoTorsion (fun _ => eq_zero_of_add_self_eq_zero) π A
end OrderedParityIff

section GradingClosureAndSuperTrace
variable {R : Type} [CommRingOps R]
theorem IsEvenHom.zero {m n : Nat} (π1 : Fin m → Bool) (π2 : Fin n → Bool) :
    IsEvenHom π1 π2 (matZero m n : Mat m n R) := fun _ _ _ => rfl
theorem IsOddHom.zero {m n : Nat} (π1 : Fin m → Bool) (π2 : Fin n → Bool) :
    IsOddHom π1 π2 (matZero m n : Mat m n R) := fun _ _ _ => rfl
theorem IsEvenMat.id {m : Nat} (π : Fin m → Bool) : IsEvenMat π (matId m : Mat m m R) :=
  fun i j hne => by have hij : i ≠ j := fun h => hne (congrArg π h); simp [matId, hij]
theorem IsEvenHom.add {m n : Nat} {π1 : Fin m → Bool} {π2 : Fin n → Bool} {A B : Mat m n R}
    (hA : IsEvenHom π1 π2 A) (hB : IsEvenHom π1 π2 B) : IsEvenHom π1 π2 (matAdd A B) :=
  fun i j h => by simp [matAdd, hA i j h, hB i j h, add_zero]
theorem IsEvenHom.scale {m n : Nat} {π1 : Fin m → Bool} {π2 : Fin n → Bool} (c : R) {A : Mat m n R}
    (hA : IsEvenHom π1 π2 A) : IsEvenHom π1 π2 (matScale c A) :=
  fun i j h => by simp [matScale, hA i j h, mul_zero]

/-- Universal `Z_2`-graded composition law: degree `d1` composed with degree `d2` has degree `xor d1 d2`. -/
theorem IsHomogHom.mul {m k n : Nat} {π1 : Fin m → Bool} {π2 : Fin k → Bool} {π3 : Fin n → Bool}
    {d1 d2 : Bool} {A : Mat m k R} {B : Mat k n R}
    (hA : IsHomogHom π1 π2 d1 A) (hB : IsHomogHom π2 π3 d2 B) :
    IsHomogHom π1 π3 (xor d1 d2) (matMul A B) := by
  intro i j hne; apply finSum_eq_zero; intro l
  by_cases hl : xor (π1 i) (π2 l) = d1
  · have h2 : xor (π2 l) (π3 j) ≠ d2 := fun h2eq => hne (by
      rw [← hl, ← h2eq]; cases π1 i <;> cases π2 l <;> cases π3 j <;> rfl)
    rw [hB l j h2, mul_zero]
  · rw [hA i l hl, zero_mul]

theorem IsEvenHom.mul {m k n : Nat} {π1 : Fin m → Bool} {π2 : Fin k → Bool} {π3 : Fin n → Bool}
    {A : Mat m k R} {B : Mat k n R} (hA : IsEvenHom π1 π2 A) (hB : IsEvenHom π2 π3 B) :
    IsEvenHom π1 π3 (matMul A B) := by rw [← isHomogHom_false_iff] at hA hB ⊢; exact IsHomogHom.mul hA hB

theorem IsEvenMat.mul_even {m : Nat} {π : Fin m → Bool} {A B : Mat m m R}
    (hA : IsEvenMat π A) (hB : IsEvenMat π B) : IsEvenMat π (matMul A B) := IsEvenHom.mul hA hB

theorem IsOddMat.mul_odd_is_even {m : Nat} {π : Fin m → Bool} {A B : Mat m m R}
    (hA : IsOddMat π A) (hB : IsOddMat π B) : IsEvenMat π (matMul A B) := by
  unfold IsOddMat IsEvenMat at *; rw [← isHomogHom_true_iff] at hA hB; rw [← isHomogHom_false_iff]
  exact IsHomogHom.mul hA hB

theorem IsEvenMat.mul_odd_is_odd {m : Nat} {π : Fin m → Bool} {A B : Mat m m R}
    (hA : IsEvenMat π A) (hB : IsOddMat π B) : IsOddMat π (matMul A B) := by
  unfold IsOddMat IsEvenMat at *; rw [← isHomogHom_false_iff] at hA; rw [← isHomogHom_true_iff] at hB ⊢
  exact IsHomogHom.mul hA hB

theorem IsOddMat.mul_even_is_odd {m : Nat} {π : Fin m → Bool} {A B : Mat m m R}
    (hA : IsOddMat π A) (hB : IsEvenMat π B) : IsOddMat π (matMul A B) := by
  unfold IsOddMat IsEvenMat at *; rw [← isHomogHom_true_iff] at hA ⊢; rw [← isHomogHom_false_iff] at hB
  exact IsHomogHom.mul hA hB

theorem IsEvenMat.pow {m : Nat} {π : Fin m → Bool} {A : Mat m m R} (hA : IsEvenMat π A) :
    ∀ k : Nat, IsEvenMat π (matPow A k)
  | 0 => IsEvenMat.id π
  | k + 1 => (IsEvenMat.pow hA k).mul_even hA

/-- Fermionic supertrace `STr(A) = sum_i (-1)^{π(i)} A_{i,i}` and supercommutator `[A, B]_s`. -/
def superTrace {m : Nat} (π : Fin m → Bool) (A : Mat m m R) : R :=
  finSum (fun i : Fin m => signR (π i) * A i i)
def superComm {m : Nat} (degA degB : Bool) (A B : Mat m m R) : Mat m m R :=
  if degA && degB then matAdd (matMul A B) (matMul B A) else matSub (matMul A B) (matMul B A)

theorem superTrace_add {m : Nat} (π : Fin m → Bool) (A B : Mat m m R) :
    superTrace π (matAdd A B) = superTrace π A + superTrace π B := by
  unfold superTrace matAdd; rw [← finSum_add]; exact finSum_congr (fun _ => left_distrib _ _ _)
theorem superTrace_sub {m : Nat} (π : Fin m → Bool) (A B : Mat m m R) :
    superTrace π (matSub A B) = superTrace π A - superTrace π B := by
  unfold superTrace matSub; rw [← finSum_sub]; exact finSum_congr (fun _ => mul_sub _ _ _)

theorem superTrace_mul_comm_of_even_left {m : Nat} {π : Fin m → Bool}
    {A : Mat m m R} (hA : IsEvenMat π A) (B : Mat m m R) :
    superTrace π (matMul A B) = superTrace π (matMul B A) := by
  unfold superTrace matMul
  calc finSum (fun i : Fin m => signR (π i) * finSum (fun j : Fin m => A i j * B j i))
      = finSum (fun j : Fin m => finSum (fun i : Fin m => signR (π i) * (A i j * B j i))) := by
        rw [finSum_congr (fun i => (finSum_mul_left _ _).symm), finSum_comm]
    _ = finSum (fun j : Fin m => finSum (fun i : Fin m => signR (π j) * (B j i * A i j))) :=
        finSum_congr (fun j => finSum_congr (fun i => by
          by_cases hp : π i = π j
          · rw [hp]; poly_ring_r
          · rw [hA i j hp]; poly_ring_r))
    _ = finSum (fun j : Fin m => signR (π j) * finSum (fun i : Fin m => B j i * A i j)) :=
        finSum_congr (fun j => finSum_mul_left _ _)

/-- **Supertrace Commutator Vanishing (`superTrace_even_comm_zero`)**:
    Over any `CommRingOps R`, `STr(A B - B A) = 0` whenever `A` or `B` is parity-even. -/
theorem superTrace_even_comm_zero {m : Nat} {π : Fin m → Bool} {A B : Mat m m R}
    (h : IsEvenMat π A ∨ IsEvenMat π B) : superTrace π (matSub (matMul A B) (matMul B A)) = 0 := by
  rw [superTrace_sub]; rcases h with hA | hB
  · rw [superTrace_mul_comm_of_even_left hA B, sub_self]
  · rw [(superTrace_mul_comm_of_even_left hB A).symm, sub_self]

theorem superTrace_mul_anticomm_of_odd_left {m : Nat} {π : Fin m → Bool}
    {A : Mat m m R} (hA : IsOddMat π A) (B : Mat m m R) :
    superTrace π (matMul A B) = -superTrace π (matMul B A) := by
  unfold superTrace matMul
  calc finSum (fun i : Fin m => signR (π i) * finSum (fun j : Fin m => A i j * B j i))
      = finSum (fun j : Fin m => finSum (fun i : Fin m => signR (π i) * (A i j * B j i))) := by
        rw [finSum_congr (fun i => (finSum_mul_left _ _).symm), finSum_comm]
    _ = finSum (fun j : Fin m => finSum (fun i : Fin m => -(signR (π j) * (B j i * A i j)))) :=
        finSum_congr (fun j => finSum_congr (fun i => by
          by_cases hp : π i = π j
          · rw [hA i j hp]; poly_ring_r
          · rw [signR_ne hp]; poly_ring_r))
    _ = -finSum (fun j : Fin m => signR (π j) * finSum (fun i : Fin m => B j i * A i j)) := by
        rw [finSum_congr (fun j => finSum_neg _), finSum_neg]
        exact congrArg Neg.neg (finSum_congr (fun j => finSum_mul_left _ _))

/-- **Supertrace Odd-Anticommutator Vanishing (`superTrace_odd_anticomm_zero`)**:
    holds for every odd matrix `A` and arbitrary matrix `B` (no parity hypothesis on `B` needed). -/
theorem superTrace_odd_anticomm_zero {m : Nat} {π : Fin m → Bool}
    {A B : Mat m m R} (hA : IsOddMat π A) :
    superTrace π (matAdd (matMul A B) (matMul B A)) = 0 := by
  rw [superTrace_add, superTrace_mul_anticomm_of_odd_left hA B, neg_add]

/-- **Master Supertrace-Supercommutator Theorem (`superTrace_superComm_zero`)**. -/
theorem superTrace_superComm_zero {m : Nat} {π : Fin m → Bool} {degA degB : Bool} {A B : Mat m m R}
    (hA : IsHomogMat π degA A) (hB : IsHomogMat π degB B) : superTrace π (superComm degA degB A B) = 0 := by
  unfold superComm; cases degA <;> cases degB <;> first
    | exact superTrace_even_comm_zero (Or.inl ((isHomogHom_false_iff _ _ _).mp hA))
    | exact superTrace_even_comm_zero (Or.inr ((isHomogHom_false_iff _ _ _).mp hB))
    | exact superTrace_odd_anticomm_zero ((isHomogHom_true_iff _ _ _).mp hA)
end GradingClosureAndSuperTrace

def singleModeParity : Fin 2 → Bool := fun i => i.val == 1
def fermionAnnihil2 : Mat 2 2 Int := fun i j => if i.val = 0 ∧ j.val = 1 then 1 else 0
def fermionCreate2 : Mat 2 2 Int := fun i j => if i.val = 1 ∧ j.val = 0 then 1 else 0

theorem fermion_create_annihil_superTrace_witness :
    IsOddMat singleModeParity fermionAnnihil2 ∧ IsOddMat singleModeParity fermionCreate2 ∧
      superTrace singleModeParity
        (matSub (matMul fermionAnnihil2 fermionCreate2) (matMul fermionCreate2 fermionAnnihil2)) = 2 ∧
      superTrace singleModeParity
        (matAdd (matMul fermionAnnihil2 fermionCreate2) (matMul fermionCreate2 fermionAnnihil2)) = 0 := by
  decide

/-! ### Section 2: Symmetric Monoidal Koszul Braiding (`koszulSwap`) & Yang-Baxter Braid Relation -/

def tensorParity {m1 m2 : Nat} (π1 : Fin m1 → Bool) (π2 : Fin m2 → Bool) (idx : Fin (m1 * m2)) : Bool :=
  let p := finPairSplit idx; xor (π1 p.1) (π2 p.2)
@[simp] theorem tensorParity_finPairEncode {m1 m2 : Nat}
    (π1 : Fin m1 → Bool) (π2 : Fin m2 → Bool) (i : Fin m1) (j : Fin m2) :
    tensorParity π1 π2 (finPairEncode (i, j)) = xor (π1 i) (π2 j) := by
  unfold tensorParity; rw [finPairSplit_encode]

/-- Koszul `Z_2`-graded tensor product `(A ⊗_s B)_{(i,j), (i',j')} = (-1)^{degB && π1_in(i')} A_{i, i'} B_{j, j'}`. -/
def koszulTensor {m1 n1 m2 n2 : Nat} {R : Type} [CommRingOps R]
    (π1_in : Fin n1 → Bool) (degB : Bool) (A : Mat m1 n1 R) (B : Mat m2 n2 R) : Mat (m1 * m2) (n1 * n2) R :=
  fun row col =>
    let r := finPairSplit row; let c := finPairSplit col
    signR (degB && π1_in c.1) * A r.1 c.1 * B r.2 c.2

@[simp] theorem koszulTensor_encodePair {m1 n1 m2 n2 : Nat} {R : Type} [CommRingOps R]
    (π1_in : Fin n1 → Bool) (degB : Bool) (A : Mat m1 n1 R) (B : Mat m2 n2 R)
    (i : Fin m1) (j : Fin m2) (i' : Fin n1) (j' : Fin n2) :
    koszulTensor π1_in degB A B (finPairEncode (i, j)) (finPairEncode (i', j')) =
      signR (degB && π1_in i') * A i i' * B j j' := by
  unfold koszulTensor; rw [finPairSplit_encode, finPairSplit_encode]

section KoszulTensorAlgebra
variable {R : Type} [CommRingOps R]

theorem koszulTensor_id {m1 m2 : Nat} (π1 : Fin m1 → Bool) :
    koszulTensor (R := R) π1 false (matId m1) (matId m2) = matId (m1 * m2) := by
  apply mat_prod_ext; intro i j i' j'
  simp only [koszulTensor_encodePair, Bool.false_and, signR_false, matId, finPairEncode_eq_iff]
  by_cases hi : i = i' <;> by_cases hj : j = j' <;>
    simp only [hi, hj, and_self, and_false, false_and, ↓reduceIte] <;> poly_ring_r

theorem koszulTensor_zero_left {m1 n1 m2 n2 : Nat} (π1 : Fin n1 → Bool) (degB : Bool) (B : Mat m2 n2 R) :
    koszulTensor π1 degB (matZero m1 n1) B = matZero (m1 * m2) (n1 * n2) := by
  funext _ _; unfold koszulTensor matZero; poly_ring_r
theorem koszulTensor_zero_right {m1 n1 m2 n2 : Nat} (π1 : Fin n1 → Bool) (degB : Bool) (A : Mat m1 n1 R) :
    koszulTensor π1 degB A (matZero m2 n2) = matZero (m1 * m2) (n1 * n2) := by
  funext _ _; unfold koszulTensor matZero; poly_ring_r
theorem koszulTensor_add_left {m1 n1 m2 n2 : Nat} (π1 : Fin n1 → Bool) (degB : Bool)
    (A1 A2 : Mat m1 n1 R) (B : Mat m2 n2 R) :
    koszulTensor π1 degB (matAdd A1 A2) B = matAdd (koszulTensor π1 degB A1 B) (koszulTensor π1 degB A2 B) := by
  funext _ _; unfold koszulTensor matAdd; poly_ring_r
theorem koszulTensor_add_right {m1 n1 m2 n2 : Nat} (π1 : Fin n1 → Bool) (degB : Bool)
    (A : Mat m1 n1 R) (B1 B2 : Mat m2 n2 R) :
    koszulTensor π1 degB A (matAdd B1 B2) = matAdd (koszulTensor π1 degB A B1) (koszulTensor π1 degB A B2) := by
  funext _ _; unfold koszulTensor matAdd; poly_ring_r

theorem koszulTensor_homog {m1 n1 m2 n2 : Nat}
    {π1_out : Fin m1 → Bool} {π1_in : Fin n1 → Bool} {π2_out : Fin m2 → Bool} {π2_in : Fin n2 → Bool}
    {degA degB : Bool} {A : Mat m1 n1 R} {B : Mat m2 n2 R}
    (hA : IsHomogHom π1_out π1_in degA A) (hB : IsHomogHom π2_out π2_in degB B) :
    IsHomogHom (tensorParity π1_out π2_out) (tensorParity π1_in π2_in)
      (xor degA degB) (koszulTensor π1_in degB A B) := by
  intro row col hne
  rcases hpr : finPairSplit row with ⟨i, j⟩; rcases hpc : finPairSplit col with ⟨i', j'⟩
  rw [show row = finPairEncode (i, j) by rw [← finPairEncode_split row, hpr],
      show col = finPairEncode (i', j') by rw [← finPairEncode_split col, hpc]] at hne ⊢
  rw [tensorParity_finPairEncode, tensorParity_finPairEncode] at hne; rw [koszulTensor_encodePair]
  by_cases ha : xor (π1_out i) (π1_in i') = degA
  · have hb : xor (π2_out j) (π2_in j') ≠ degB := fun hbeq => hne (by
      rw [← ha, ← hbeq]; cases π1_out i <;> cases π1_in i' <;> cases π2_out j <;> cases π2_in j' <;> rfl)
    rw [hB j j' hb, mul_zero]
  · rw [hA i i' ha, mul_zero, zero_mul]

/-- **Koszul Super-Interchange Law (`koszulTensor_interchange`)**:
    `(A1 ⊗_s B1)(A2 ⊗_s B2) = (-1)^{degB1 && degA2} ((A1 A2) ⊗_s (B1 B2))`. -/
theorem koszulTensor_interchange {m1 k1 n1 m2 k2 n2 : Nat}
    {π1_mid : Fin k1 → Bool} {π1_in : Fin n1 → Bool} (degB1 degA2 degB2 : Bool)
    (A1 : Mat m1 k1 R) (B1 : Mat m2 k2 R) (A2 : Mat k1 n1 R) (B2 : Mat k2 n2 R)
    (hA2 : IsHomogHom π1_mid π1_in degA2 A2) :
    matMul (koszulTensor π1_mid degB1 A1 B1) (koszulTensor π1_in degB2 A2 B2) =
      matScale (signR (degB1 && degA2))
        (koszulTensor π1_in (xor degB1 degB2) (matMul A1 A2) (matMul B1 B2)) := by
  apply mat_prod_ext; intro i j i'' j''
  simp only [matMul, matScale, koszulTensor_encodePair]; rw [finSum_prod_finPairEncode]
  have hinner : ∀ i' : Fin k1,
      finSum (fun j' : Fin k2 =>
        koszulTensor π1_mid degB1 A1 B1 (finPairEncode (i, j)) (finPairEncode (i', j')) *
          koszulTensor π1_in degB2 A2 B2 (finPairEncode (i', j')) (finPairEncode (i'', j''))) =
      (signR (degB1 && degA2) * signR (xor degB1 degB2 && π1_in i'')) *
        ((A1 i i' * A2 i' i'') * finSum (fun j' : Fin k2 => B1 j j' * B2 j' j'')) := by
    intro i'; rw [← finSum_mul_left, ← finSum_mul_left]; apply finSum_congr; intro j'
    rw [koszulTensor_encodePair, koszulTensor_encodePair]
    by_cases ha : xor (π1_mid i') (π1_in i'') = degA2
    · have hsign : (signR (degB1 && π1_mid i') : R) * signR (degB2 && π1_in i'') =
          signR (degB1 && degA2) * signR (xor degB1 degB2 && π1_in i'') := by
        rw [← signR_xor, ← signR_xor]; congr 1; rw [← ha]
        cases degB1 <;> cases degB2 <;> cases π1_mid i' <;> cases π1_in i'' <;> rfl
      calc (signR (degB1 && π1_mid i') * A1 i i' * B1 j j') *
              (signR (degB2 && π1_in i'') * A2 i' i'' * B2 j' j'')
          = (signR (degB1 && π1_mid i') * signR (degB2 && π1_in i'')) *
              ((A1 i i' * A2 i' i'') * (B1 j j' * B2 j' j'')) := by poly_ring_r
        _ = _ := by rw [hsign]
    · rw [hA2 i' i'' ha]; poly_ring_r
  rw [finSum_congr hinner, finSum_mul_left, finSum_mul_right]; poly_ring_r

/-- **Spatially Separated Graded Operators (`koszulTensor_distant_exchange`)**:
    `(A1 ⊗_s I_{m2})(I_{m1} ⊗_s B2) = (-1)^{degA1 && degB2} (I_{m1} ⊗_s B2)(A1 ⊗_s I_{m2})`. -/
theorem koszulTensor_distant_exchange {m1 m2 : Nat} {π1 : Fin m1 → Bool} {degA1 : Bool} (degB2 : Bool)
    {A1 : Mat m1 m1 R} (hA1 : IsHomogMat π1 degA1 A1) (B2 : Mat m2 m2 R) :
    matMul (koszulTensor π1 false A1 (matId m2)) (koszulTensor π1 degB2 (matId m1) B2) =
      matScale (signR (degA1 && degB2))
        (matMul (koszulTensor π1 degB2 (matId m1) B2) (koszulTensor π1 false A1 (matId m2))) := by
  have hId : IsHomogMat π1 false (matId m1 : Mat m1 m1 R) := (isHomogHom_false_iff π1 π1 _).mpr (IsEvenMat.id π1)
  rw [koszulTensor_interchange false false degB2 A1 (matId m2) (matId m1) B2 hId,
      koszulTensor_interchange degB2 degA1 false (matId m1) B2 A1 (matId m2) hA1,
      matMul_id_right, matMul_id_left, matMul_id_left, matMul_id_right]
  funext row col; simp only [matScale, Bool.false_and, signR_false, one_mul]
  have hxor : xor false degB2 = xor degB2 false := by cases degB2 <;> rfl
  rw [hxor, Bool.and_comm degB2 degA1]
  calc koszulTensor π1 (xor degB2 false) A1 B2 row col
      = (signR (degA1 && degB2) * signR (degA1 && degB2)) *
          koszulTensor π1 (xor degB2 false) A1 B2 row col := by rw [signR_sq]; poly_ring_r
    _ = _ := by poly_ring_r

/-- **Spatially Separated Odd Fermionic Operators Anticommute (`koszulTensor_distant_odd_anticommute`)**. -/
theorem koszulTensor_distant_odd_anticommute {m1 m2 : Nat} {π1 : Fin m1 → Bool}
    {A1 : Mat m1 m1 R} (hA1 : IsOddMat π1 A1) (B2 : Mat m2 m2 R) :
    matAdd (matMul (koszulTensor π1 false A1 (matId m2)) (koszulTensor π1 true (matId m1) B2))
           (matMul (koszulTensor π1 true (matId m1) B2) (koszulTensor π1 false A1 (matId m2))) =
      matZero (m1 * m2) (m1 * m2) := by
  rw [koszulTensor_distant_exchange true ((isHomogHom_true_iff π1 π1 A1).mpr hA1) B2]
  funext row col; simp only [matAdd, matScale, matZero, Bool.and_self, signR_true]; poly_ring_r
end KoszulTensorAlgebra

def signedMapMat {m n : Nat} {R : Type} [Zero R] (f : Fin n → Fin m) (sgn : Fin n → R) : Mat m n R :=
  fun row col => if row = f col then sgn col else 0

section SignedMapAlgebra
variable {R : Type} [CommRingOps R]
theorem matMul_signedMapMat {m k n : Nat}
    (f : Fin k → Fin m) (s1 : Fin k → R) (g : Fin n → Fin k) (s2 : Fin n → R) :
    matMul (signedMapMat f s1) (signedMapMat g s2) =
      signedMapMat (fun col => f (g col)) (fun col => s1 (g col) * s2 col) := by
  funext row col; simp only [matMul, signedMapMat]
  rw [finSum_eq_single (g col) (fun mid hne => by simp [hne, mul_zero])]
  by_cases hr : row = f (g col) <;> simp [hr, zero_mul]

theorem signedMapMat_id_eq_matId (n : Nat) :
    signedMapMat (fun x : Fin n => x) (fun _ => (1 : R)) = matId n := rfl
end SignedMapAlgebra

def swapFinProd {m1 m2 : Nat} (col : Fin (m1 * m2)) : Fin (m2 * m1) :=
  let p := finPairSplit col; finPairEncode (p.2, p.1)
theorem swapFinProd_involutive {m1 m2 : Nat} (col : Fin (m1 * m2)) :
    swapFinProd (swapFinProd col) = col := by
  unfold swapFinProd; rw [finPairSplit_encode]; exact finPairEncode_split col

/-- **Koszul Braided Swap (`koszulSwap`)**: maps `|i, j⟩ ↦ (-1)^{π1(i) && π2(j)} |j, i⟩`. -/
def koszulSwap {m1 m2 : Nat} {R : Type} [Zero R] [One R] [Neg R]
    (π1 : Fin m1 → Bool) (π2 : Fin m2 → Bool) : Mat (m2 * m1) (m1 * m2) R :=
  signedMapMat swapFinProd (fun col => let p := finPairSplit col; signR (π1 p.1 && π2 p.2))

@[simp] theorem koszulSwap_encodePair {m1 m2 : Nat} {R : Type} [Zero R] [One R] [Neg R]
    (π1 : Fin m1 → Bool) (π2 : Fin m2 → Bool) (j : Fin m2) (i i' : Fin m1) (j' : Fin m2) :
    koszulSwap (R := R) π1 π2 (finPairEncode (j, i)) (finPairEncode (i', j')) =
      if j = j' ∧ i = i' then signR (π1 i' && π2 j') else 0 := by
  simp only [koszulSwap, signedMapMat, swapFinProd, finPairSplit_encode, finPairEncode_eq_iff]

section KoszulBraidingTheorems
variable {R : Type} [CommRingOps R]

/-- **`koszulSwap_involutive`**: `S_{21} S_{12} = I_{m1 * m2}`. -/
theorem koszulSwap_involutive {m1 m2 : Nat} (π1 : Fin m1 → Bool) (π2 : Fin m2 → Bool) :
    matMul (koszulSwap (R := R) π2 π1) (koszulSwap π1 π2) = matId (m1 * m2) := by
  unfold koszulSwap; rw [matMul_signedMapMat]
  have hf : (fun col : Fin (m1 * m2) => swapFinProd (swapFinProd col)) = (fun col => col) :=
    funext swapFinProd_involutive
  have hs : (fun col : Fin (m1 * m2) =>
      (let p := finPairSplit (swapFinProd col); (signR (π2 p.1 && π1 p.2) : R)) *
      (let p := finPairSplit col; signR (π1 p.1 && π2 p.2))) = (fun _ => (1 : R)) := by
    funext col; dsimp only [swapFinProd]; rw [finPairSplit_encode, Bool.and_comm (π2 _) (π1 _), signR_sq]
  rw [hf, hs, signedMapMat_id_eq_matId]

theorem transpose_koszulSwap {m1 m2 : Nat} (π1 : Fin m1 → Bool) (π2 : Fin m2 → Bool) :
    transpose (koszulSwap (R := R) π1 π2) = koszulSwap π2 π1 := by
  funext col row; simp only [transpose, koszulSwap, signedMapMat]
  by_cases h : row = swapFinProd col
  · subst h; rw [swapFinProd_involutive]; simp only [↓reduceIte, swapFinProd]
    rw [finPairSplit_encode, Bool.and_comm]
  · have h' : col ≠ swapFinProd row := fun heq => h (by rw [heq, swapFinProd_involutive]); simp [h, h']

/-- **`koszulSwap_orthogonal`**: `koszulSwap π1 π2` is orthogonal over any `CommRingOps R`. -/
theorem koszulSwap_orthogonal {m1 m2 : Nat} (π1 : Fin m1 → Bool) (π2 : Fin m2 → Bool) :
    matMul (transpose (koszulSwap (R := R) π1 π2)) (koszulSwap π1 π2) = matId (m1 * m2) ∧
      matMul (koszulSwap (R := R) π1 π2) (transpose (koszulSwap π1 π2)) = matId (m2 * m1) := by
  rw [transpose_koszulSwap]; exact ⟨koszulSwap_involutive π1 π2, koszulSwap_involutive π2 π1⟩

/-- **`koszulSwap_even`**: `koszulSwap` is parity-even with respect to `tensorParity`. -/
theorem koszulSwap_even {m1 m2 : Nat} (π1 : Fin m1 → Bool) (π2 : Fin m2 → Bool) :
    IsEvenHom (tensorParity π2 π1) (tensorParity π1 π2) (koszulSwap (R := R) π1 π2) := by
  intro row col hne; unfold koszulSwap signedMapMat
  by_cases hr : row = swapFinProd col
  · exfalso; subst hr; unfold tensorParity swapFinProd at hne; rw [finPairSplit_encode] at hne
    dsimp only at hne; exact hne (by cases π1 (finPairSplit col).1 <;> cases π2 (finPairSplit col).2 <;> rfl)
  · simp [hr]
end KoszulBraidingTheorems

def encodeTriple {m1 m2 m3 : Nat} (i : Fin m1) (j : Fin m2) (k : Fin m3) : Fin (m1 * m2 * m3) :=
  finPairEncode (finPairEncode (i, j), k)
def splitFinTriple {m1 m2 m3 : Nat} (idx : Fin (m1 * m2 * m3)) : Fin m1 × Fin m2 × Fin m3 :=
  let p12_3 := finPairSplit idx; let p12 := finPairSplit p12_3.1; (p12.1, p12.2, p12_3.2)
theorem splitFinTriple_encodeTriple {m1 m2 m3 : Nat} (i : Fin m1) (j : Fin m2) (k : Fin m3) :
    splitFinTriple (encodeTriple i j k) = (i, j, k) := by
  unfold splitFinTriple encodeTriple; rw [finPairSplit_encode]; dsimp only; rw [finPairSplit_encode]
def swapTriple12 {m1 m2 m3 : Nat} (col : Fin (m1 * m2 * m3)) : Fin (m2 * m1 * m3) :=
  let t := splitFinTriple col; encodeTriple t.2.1 t.1 t.2.2
def swapTriple23 {m1 m2 m3 : Nat} (col : Fin (m1 * m2 * m3)) : Fin (m1 * m3 * m2) :=
  let t := splitFinTriple col; encodeTriple t.1 t.2.2 t.2.1

/-- Adjacent Koszul braid generators `S_{12} ⊗_s I_3` and `I_1 ⊗_s S_{23}` on `Fin (m1 * m2 * m3)`. -/
def koszulBraid12 {m1 m2 m3 : Nat} {R : Type} [Zero R] [One R] [Neg R]
    (π1 : Fin m1 → Bool) (π2 : Fin m2 → Bool) (_π3 : Fin m3 → Bool) : Mat (m2 * m1 * m3) (m1 * m2 * m3) R :=
  signedMapMat swapTriple12 (fun col => let t := splitFinTriple col; signR (π1 t.1 && π2 t.2.1))
def koszulBraid23 {m1 m2 m3 : Nat} {R : Type} [Zero R] [One R] [Neg R]
    (_π1 : Fin m1 → Bool) (π2 : Fin m2 → Bool) (π3 : Fin m3 → Bool) : Mat (m1 * m3 * m2) (m1 * m2 * m3) R :=
  signedMapMat swapTriple23 (fun col => let t := splitFinTriple col; signR (π2 t.2.1 && π3 t.2.2))

section YangBaxterAndHexagon
variable {R : Type} [CommRingOps R]

/-- **Colored / Heterogeneous Koszul Yang-Baxter Braid Theorem (`koszulSwap_yang_baxter_hetero`)**:
    `(S_{23} ⊗ I_1)(I_2 ⊗ S_{13})(S_{12} ⊗ I_3) = (I_3 ⊗ S_{12})(S_{13} ⊗ I_2)(I_1 ⊗ S_{23})`. -/
theorem koszulSwap_yang_baxter_hetero {m1 m2 m3 : Nat}
    (π1 : Fin m1 → Bool) (π2 : Fin m2 → Bool) (π3 : Fin m3 → Bool) :
    matMul (koszulBraid12 (R := R) π2 π3 π1) (matMul (koszulBraid23 π2 π1 π3) (koszulBraid12 π1 π2 π3)) =
      matMul (koszulBraid23 (R := R) π3 π1 π2) (matMul (koszulBraid12 π1 π3 π2) (koszulBraid23 π1 π2 π3)) := by
  unfold koszulBraid12 koszulBraid23
  rw [matMul_signedMapMat, matMul_signedMapMat, matMul_signedMapMat, matMul_signedMapMat]
  congr 1
  · funext col; dsimp only [swapTriple12, swapTriple23]; simp only [splitFinTriple_encodeTriple]
  · funext col; dsimp only [swapTriple12, swapTriple23]; simp only [splitFinTriple_encodeTriple]
    rw [← signR_xor, ← signR_xor, ← signR_xor, ← signR_xor]; congr 1
    cases π1 (splitFinTriple col).1 <;> cases π2 (splitFinTriple col).2.1 <;>
      cases π3 (splitFinTriple col).2.2 <;> rfl

/-- **Yang-Baxter Braid Theorem (`koszulSwap_yang_baxter`)**:
    `(S_{12} ⊗ I)(I ⊗ S_{23})(S_{12} ⊗ I) = (I ⊗ S_{23})(S_{12} ⊗ I)(I ⊗ S_{23})` over any `CommRingOps R`. -/
theorem koszulSwap_yang_baxter {m : Nat} (π : Fin m → Bool) :
    let σ1 := koszulBraid12 (R := R) π π π; let σ2 := koszulBraid23 (R := R) π π π
    matMul σ1 (matMul σ2 σ1) = matMul σ2 (matMul σ1 σ2) :=
  koszulSwap_yang_baxter_hetero π π π

/-- **Symmetric Monoidal Hexagon Identity (`koszulSwap_hexagon`)**:
    `koszulSwap (tensorParity π1 π2) π3` factors as `(S_{13} ⊗ I_2) ∘ (I_1 ⊗ S_{23})`. -/
theorem koszulSwap_hexagon {m1 m2 m3 : Nat}
    (π1 : Fin m1 → Bool) (π2 : Fin m2 → Bool) (π3 : Fin m3 → Bool) (i : Fin m1) (j : Fin m2) (k : Fin m3) :
    koszulSwap (R := R) (tensorParity π1 π2) π3
      (finPairEncode (k, finPairEncode (i, j))) (finPairEncode (finPairEncode (i, j), k)) =
    matMul (koszulBraid12 (R := R) π1 π3 π2) (koszulBraid23 π1 π2 π3)
      (encodeTriple k i j) (encodeTriple i j k) := by
  rw [koszulSwap_encodePair]; simp only [and_self, ↓reduceIte, tensorParity_finPairEncode]
  unfold koszulBraid12 koszulBraid23; rw [matMul_signedMapMat]
  unfold signedMapMat swapTriple12 swapTriple23; simp only [splitFinTriple_encodeTriple, ↓reduceIte]
  rw [← signR_xor]; congr 1; cases π1 i <;> cases π2 j <;> cases π3 k <;> rfl
end YangBaxterAndHexagon

/-! ### Section 3: Fermion-Parity Superselection Closure Under Causal `FinGoI` Feedback -/

section SuperselectionGoI
variable {R : Type} [CommRingOps R]
/-- **Single-Wire Superselection Closure (`contractWire0_preserves_even`)**. -/
theorem contractWire0_preserves_even {k : Nat}
    {π : Fin (k + 1) → Bool} {U : Mat (k + 1) (k + 1) R} (hU : IsEvenMat π U) :
    IsEvenMat (fun i : Fin k => π i.succ) (contractWire0 U) := by
  intro i j hne; unfold contractWire0; rw [hU i.succ j.succ hne, zero_add]
  by_cases h0 : π i.succ = π 0
  · rw [hU 0 j.succ (fun heq => hne (h0.trans heq)), mul_zero]
  · rw [hU i.succ 0 h0, zero_mul]

/-- **Nonzero Self-Loop Redheffer Superselection Closure (`contractWire0Loop_preserves_even`)**. -/
theorem contractWire0Loop_preserves_even {k : Nat}
    (u_inv : R) {π : Fin (k + 1) → Bool} {U : Mat (k + 1) (k + 1) R} (hU : IsEvenMat π U) :
    IsEvenMat (fun i : Fin k => π i.succ) (contractWire0Loop u_inv U) := by
  intro i j hne; unfold contractWire0Loop; rw [hU i.succ j.succ hne, zero_add]
  by_cases h0 : π i.succ = π 0
  · rw [hU 0 j.succ (fun heq => hne (h0.trans heq)), mul_zero]
  · rw [hU i.succ 0 h0, mul_zero, zero_mul]

theorem isEvenMat_block_iff {d e : Nat} (π : Fin (d + e) → Bool) (U : Mat (d + e) (d + e) R) :
    let π_int : Fin d → Bool := fun i => π (Fin.castAdd e i)
    let π_ext : Fin e → Bool := fun j => π (Fin.natAdd d j)
    IsEvenMat π U ↔
      IsEvenMat π_int (block11 U) ∧ IsEvenHom π_int π_ext (block12 U) ∧
      IsEvenHom π_ext π_int (block21 U) ∧ IsEvenMat π_ext (block22 U) := by
  refine ⟨fun hU => ⟨fun _ _ h => hU _ _ h, fun _ _ h => hU _ _ h,
      fun _ _ h => hU _ _ h, fun _ _ h => hU _ _ h⟩, ?_⟩
  rintro ⟨h11, h12, h21, h22⟩ i j hne
  by_cases hi : i.val < d <;> by_cases hj : j.val < d
  · rw [show i = Fin.castAdd e ⟨i.val, hi⟩ by ext; rfl,
        show j = Fin.castAdd e ⟨j.val, hj⟩ by ext; rfl] at hne ⊢; exact h11 _ _ hne
  · rw [show i = Fin.castAdd e ⟨i.val, hi⟩ by ext; rfl,
        show j = Fin.natAdd d ⟨j.val - d, by omega⟩ by ext; simp [Fin.natAdd]; omega] at hne ⊢
    exact h12 _ _ hne
  · rw [show i = Fin.natAdd d ⟨i.val - d, by omega⟩ by ext; simp [Fin.natAdd]; omega,
        show j = Fin.castAdd e ⟨j.val, hj⟩ by ext; rfl] at hne ⊢; exact h21 _ _ hne
  · rw [show i = Fin.natAdd d ⟨i.val - d, by omega⟩ by ext; simp [Fin.natAdd]; omega,
        show j = Fin.natAdd d ⟨j.val - d, by omega⟩ by ext; simp [Fin.natAdd]; omega] at hne ⊢
    exact h22 _ _ hne

theorem neumannSumR_preserves_even {d : Nat} {π_int : Fin d → Bool} {M : Mat d d R}
    (hM : IsEvenMat π_int M) : ∀ K : Nat, IsEvenMat π_int (neumannSum M K)
  | 0 => IsEvenHom.zero π_int π_int | K + 1 => (neumannSumR_preserves_even hM K).add (hM.pow K)

/-- **Multi-Wire GoI Superselection Closure (`execGoIR_preserves_even`)**. -/
theorem execGoIR_preserves_even {d e : Nat} {π : Fin (d + e) → Bool}
    {U : Mat (d + e) (d + e) R} {A : Mat d d R}
    (hU : IsEvenMat π U) (hA : IsEvenMat (fun i : Fin d => π (Fin.castAdd e i)) A) (K : Nat) :
    IsEvenMat (fun j : Fin e => π (Fin.natAdd d j))
      (execGoI (block11 U) (block12 U) (block21 U) (block22 U) A K) := by
  obtain ⟨h11, h12, h21, h22⟩ := (isEvenMat_block_iff π U).mp hU
  exact h22.add (((h21.mul hA).mul (neumannSumR_preserves_even (h11.mul hA) K)).mul h12)
end SuperselectionGoI
private theorem matMk_neumannSum {d : Nat} (M : Mat d d Dyadic) (K : Nat) :
    DyadicQ.matMk (neumannSum M K) = neumannSum (DyadicQ.matMk M) K := by
  induction K with
  | zero => rfl
  | succ K ih =>
      have hpow : ∀ k : Nat, DyadicQ.matMk (matPow M k) = matPow (DyadicQ.matMk M) k := fun k => by
        induction k with
        | zero => exact DyadicQ.matMk_matId
        | succ k ihk => show DyadicQ.matMk (matMul (matPow M k) M) = _; rw [DyadicQ.matMk_matMul, ihk]; rfl
      funext i j; show DyadicQ.mk (Dyadic.add _ _) = _; rw [DyadicQ.mk_add]
      change DyadicQ.matMk (neumannSum M K) i j + DyadicQ.matMk (matPow M K) i j = _; rw [ih, hpow K]; rfl

/-- **`execGoI_preserves_even` (`FinGoI.execGoI` over `Dyadic` modulo `≈`)**. -/
theorem execGoI_preserves_even {d e : Nat}
    (π : Fin (d + e) → Bool) (U : Mat (d + e) (d + e) Dyadic) (A : Mat d d Dyadic)
    (hU : ∀ i j : Fin (d + e), π i ≠ π j → U i j ≈ Dyadic.zero)
    (hA : ∀ i j : Fin d, π (Fin.castAdd e i) ≠ π (Fin.castAdd e j) → A i j ≈ Dyadic.zero) (K : Nat) :
    ∀ i j : Fin e, π (Fin.natAdd d i) ≠ π (Fin.natAdd d j) →
      execGoI (block11 U) (block12 U) (block21 U) (block22 U) A K i j ≈ Dyadic.zero := by
  have hUQ : IsEvenMat π (DyadicQ.matMk U) := fun i j h => (DyadicQ.mk_eq_mk_iff _ _).mpr (hU i j h)
  have hAQ : IsEvenMat (fun i : Fin d => π (Fin.castAdd e i)) (DyadicQ.matMk A) :=
    fun i j h => (DyadicQ.mk_eq_mk_iff _ _).mpr (hA i j h)
  intro i j hne; apply (DyadicQ.mk_eq_mk_iff _ _).mp
  have hmk : DyadicQ.mk (execGoI (block11 U) (block12 U) (block21 U) (block22 U) A K i j) =
      execGoI (block11 (DyadicQ.matMk U)) (block12 (DyadicQ.matMk U))
        (block21 (DyadicQ.matMk U)) (block22 (DyadicQ.matMk U)) (DyadicQ.matMk A) K i j := by
    change DyadicQ.matMk (execGoI (block11 U) (block12 U) (block21 U) (block22 U) A K) i j = _
    unfold execGoI
    rw [show ∀ X Y : Mat e e Dyadic, DyadicQ.matMk (matAdd X Y) = matAdd (DyadicQ.matMk X) (DyadicQ.matMk Y) from
          fun _ _ => rfl, DyadicQ.matMk_matMul, DyadicQ.matMk_matMul, DyadicQ.matMk_matMul,
        matMk_neumannSum, DyadicQ.matMk_matMul]; rfl
  rw [hmk]; exact execGoIR_preserves_even hUQ hAQ K i j hne

/-! ### Section 4: `ComplexPair R`, 4-Majorana Clifford Algebra, & Matchgate Pfaffian vs. `fSWAP` -/

private theorem fin2_eq (i : Fin 2) : i = ⟨0, by decide⟩ ∨ i = ⟨1, by decide⟩ := by simp only [Fin.ext_iff]; omega
private theorem fin4_eq (i : Fin 4) :
    i = ⟨0, by decide⟩ ∨ i = ⟨1, by decide⟩ ∨ i = ⟨2, by decide⟩ ∨ i = ⟨3, by decide⟩ := by
  simp only [Fin.ext_iff]; omega
local macro "fin4_cases " x:ident : tactic => `(tactic| (rcases fin4_eq $x with h | h | h | h <;> subst h))
local macro "fin2_cases " x:ident : tactic => `(tactic| (rcases fin2_eq $x with h | h <;> subst h))
local macro "reduce_fin_ites" : tactic => `(tactic| try simp (config := { decide := true }) only [↓reduceIte])

/-! #### 2-Mode Fock Parity, 4-Majorana Jordan-Wigner Algebra, & 4-Majorana Logical Qubit -/

def fockParity2 : Fin 4 → Bool := tensorParity singleModeParity singleModeParity
def pauliXGauss {R : Type} [CommRingOps R] : Mat 2 2 (ComplexPair R) :=
  fun i j => if i.val + j.val = 1 then 1 else 0
def pauliYGauss {R : Type} [CommRingOps R] : Mat 2 2 (ComplexPair R) :=
  fun i j => if i.val = 0 ∧ j.val = 1 then -cImag else if i.val = 1 ∧ j.val = 0 then cImag else 0

/-- **4 Euclidean Jordan-Wigner Majorana Generators (`majorana4`)** over `ComplexPair R`. -/
def majorana4 {R : Type} [CommRingOps R] (a : Fin 4) : Mat 4 4 (ComplexPair R) :=
  if a.val = 0 then koszulTensor singleModeParity false pauliXGauss (matId 2)
  else if a.val = 1 then koszulTensor singleModeParity false pauliYGauss (matId 2)
  else if a.val = 2 then koszulTensor singleModeParity true (matId 2) pauliXGauss
  else koszulTensor singleModeParity true (matId 2) pauliYGauss

section MajoranaClifford
variable {R : Type} [CommRingOps R]
private theorem pauliXGauss_odd : IsOddMat singleModeParity (pauliXGauss (R := R)) := by
  intro i j heq; fin2_cases i <;> fin2_cases j <;> first | rfl | exact absurd heq (by decide)
private theorem pauliYGauss_odd : IsOddMat singleModeParity (pauliYGauss (R := R)) := by
  intro i j heq; fin2_cases i <;> fin2_cases j <;> first | rfl | exact absurd heq (by decide)
private theorem pauliXGauss_sq : matMul (pauliXGauss (R := R)) pauliXGauss = matId 2 := by
  funext i j; fin2_cases i <;> fin2_cases j <;>
    (simp only [matMul, finSum2_eq]; dsimp only [pauliXGauss, matId]; reduce_fin_ites <;> ext_ring)
private theorem pauliYGauss_sq : matMul (pauliYGauss (R := R)) pauliYGauss = matId 2 := by
  funext i j; fin2_cases i <;> fin2_cases j <;>
    (simp only [matMul, finSum2_eq]; dsimp only [pauliYGauss, matId]; reduce_fin_ites <;> ext_ring)
private theorem pauliXY_anticomm :
    matAdd (matMul (pauliXGauss (R := R)) pauliYGauss) (matMul pauliYGauss pauliXGauss) = matZero 2 2 := by
  funext i j; fin2_cases i <;> fin2_cases j <;>
    (simp only [matAdd, matMul, finSum2_eq, matZero]; dsimp only [pauliXGauss, pauliYGauss];
     reduce_fin_ites <;> ext_ring)

/-- Every Majorana generator `γ_a` (`a : Fin 4`) is parity-odd, proved directly via `koszulTensor_homog`. -/
theorem majorana4_odd (a : Fin 4) : IsOddMat fockParity2 (majorana4 (R := R) a) := by
  have hX := (isHomogHom_true_iff _ _ _).mpr (pauliXGauss_odd (R := R))
  have hY := (isHomogHom_true_iff _ _ _).mpr (pauliYGauss_odd (R := R))
  have hI := (isHomogHom_false_iff _ _ _).mpr (IsEvenMat.id (R := ComplexPair R) singleModeParity)
  unfold IsOddMat fockParity2; rw [← isHomogHom_true_iff]
  fin4_cases a <;> (dsimp only [majorana4]; reduce_fin_ites) <;> first
    | exact koszulTensor_homog hX hI | exact koszulTensor_homog hY hI
    | exact koszulTensor_homog hI hX | exact koszulTensor_homog hI hY

/-- Every Majorana generator `γ_a` (`a : Fin 4`) is Hermitian (`γ_a^† = γ_a`). -/
theorem majorana4_hermitian (a : Fin 4) : cAdjoint (majorana4 (R := R) a) = majorana4 a := by
  funext i j; fin4_cases a <;> fin4_cases i <;> fin4_cases j <;>
    (dsimp only [cAdjoint, majorana4]; reduce_fin_ites <;>
     (dsimp only [koszulTensor, signR, pauliXGauss, pauliYGauss, matId]; reduce_fin_ites <;> ext_ring))

theorem majorana4_sq (a : Fin 4) : matMul (majorana4 (R := R) a) (majorana4 a) = matId 4 := by
  have hX := (isHomogHom_true_iff _ _ _).mpr (pauliXGauss_odd (R := R))
  have hY := (isHomogHom_true_iff _ _ _).mpr (pauliYGauss_odd (R := R))
  have hI := (isHomogHom_false_iff _ _ _).mpr (IsEvenMat.id (R := ComplexPair R) singleModeParity)
  have h1 : ∀ M : Mat 4 4 (ComplexPair R), matScale (1 : ComplexPair R) M = M := by intro M; funext i j; exact one_mul (M i j)
  fin4_cases a <;>
    (dsimp only [majorana4]; reduce_fin_ites;
     first
       | rw [koszulTensor_interchange false true false _ _ _ _ hX, pauliXGauss_sq, matMul_id_left]
       | rw [koszulTensor_interchange false true false _ _ _ _ hY, pauliYGauss_sq, matMul_id_left]
       | rw [koszulTensor_interchange true false true _ _ _ _ hI, matMul_id_left, pauliXGauss_sq]
       | rw [koszulTensor_interchange true false true _ _ _ _ hI, matMul_id_left, pauliYGauss_sq];
     simp only [Bool.false_and, Bool.and_false, signR_false, h1]; exact koszulTensor_id singleModeParity)

theorem majorana4_anticomm_ne {a b : Fin 4} (hab : a ≠ b) :
    matAdd (matMul (majorana4 (R := R) a) (majorana4 b)) (matMul (majorana4 b) (majorana4 a)) = matZero 4 4 := by
  have hX := (isHomogHom_true_iff _ _ _).mpr (pauliXGauss_odd (R := R))
  have hY := (isHomogHom_true_iff _ _ _).mpr (pauliYGauss_odd (R := R))
  have hI := (isHomogHom_false_iff _ _ _).mpr (IsEvenMat.id (R := ComplexPair R) singleModeParity)
  have h1 : ∀ M : Mat 4 4 (ComplexPair R), matScale (1 : ComplexPair R) M = M := by intro M; funext i j; exact one_mul (M i j)
  have hsymm : ∀ {U V : Mat 4 4 (ComplexPair R)}, matAdd (matMul U V) (matMul V U) = matZero 4 4 →
      matAdd (matMul V U) (matMul U V) = matZero 4 4 := fun h => by rw [← h]; funext i j; exact add_comm _ _
  have h01 : matAdd (matMul (majorana4 (R := R) ⟨0, by decide⟩) (majorana4 ⟨1, by decide⟩))
                    (matMul (majorana4 ⟨1, by decide⟩) (majorana4 ⟨0, by decide⟩)) = matZero 4 4 := by
    dsimp only [majorana4]; reduce_fin_ites
    rw [koszulTensor_interchange false true false _ _ _ _ hY,
        koszulTensor_interchange false true false _ _ _ _ hX, matMul_id_left]
    simp only [Bool.false_and, signR_false, h1]
    rw [← koszulTensor_add_left, pauliXY_anticomm, koszulTensor_zero_left]
  have h23 : matAdd (matMul (majorana4 (R := R) ⟨2, by decide⟩) (majorana4 ⟨3, by decide⟩))
                    (matMul (majorana4 ⟨3, by decide⟩) (majorana4 ⟨2, by decide⟩)) = matZero 4 4 := by
    dsimp only [majorana4]; reduce_fin_ites
    rw [koszulTensor_interchange true false true _ _ _ _ hI,
        koszulTensor_interchange true false true _ _ _ _ hI, matMul_id_left]
    simp only [Bool.and_false, signR_false, h1]
    rw [← koszulTensor_add_right, pauliXY_anticomm, koszulTensor_zero_right]
  fin4_cases a <;> fin4_cases b <;> first
    | exact absurd rfl hab
    | exact h01 | exact hsymm h01 | exact h23 | exact hsymm h23
    | (dsimp only [majorana4]; reduce_fin_ites; first
        | exact koszulTensor_distant_odd_anticommute (pauliXGauss_odd (R := R)) pauliXGauss
        | exact koszulTensor_distant_odd_anticommute (pauliXGauss_odd (R := R)) pauliYGauss
        | exact koszulTensor_distant_odd_anticommute (pauliYGauss_odd (R := R)) pauliXGauss
        | exact koszulTensor_distant_odd_anticommute (pauliYGauss_odd (R := R)) pauliYGauss
        | exact hsymm (koszulTensor_distant_odd_anticommute (pauliXGauss_odd (R := R)) pauliXGauss)
        | exact hsymm (koszulTensor_distant_odd_anticommute (pauliXGauss_odd (R := R)) pauliYGauss)
        | exact hsymm (koszulTensor_distant_odd_anticommute (pauliYGauss_odd (R := R)) pauliXGauss)
        | exact hsymm (koszulTensor_distant_odd_anticommute (pauliYGauss_odd (R := R)) pauliYGauss))

/-- **Clifford-Majorana Anticommutation Theorem (`majorana4_clifford_anticomm`)**:
    Over any `CommRingOps R`, `{γ_a, γ_b} = 2 δ_{a,b} I_4` for all `a, b : Fin 4`. -/
theorem majorana4_clifford_anticomm (a b : Fin 4) :
    matAdd (matMul (majorana4 (R := R) a) (majorana4 b)) (matMul (majorana4 b) (majorana4 a)) =
      if a = b then matScale (intCast 2) (matId 4) else matZero 4 4 := by
  by_cases hab : a = b
  · subst hab; simp only [↓reduceIte, majorana4_sq]; funext i j; simp only [matAdd, matScale, matId]
    by_cases hij : i = j <;> simp only [hij, ↓reduceIte] <;> poly_ring_r
  · simp only [hab, ↓reduceIte]; exact majorana4_anticomm_ne hab

theorem majorana4_mul_ne {a b : Fin 4} (hab : a ≠ b) :
    matMul (majorana4 (R := R) b) (majorana4 a) = matNeg (matMul (majorana4 a) (majorana4 b)) := by
  have h := majorana4_anticomm_ne (R := R) hab
  funext i j; have hij := congrFun (congrFun h i) j
  simp only [matAdd, matZero] at hij; rw [add_comm] at hij; exact eq_neg_of_add_eq_zero hij

/-- **Chiral Fermion-Parity Product (`majorana4_chiral_parity`)**:
    `-γ_0 γ_1 γ_2 γ_3 = parityDiag fockParity2 = Z ⊗ Z = diag(1, -1, -1, 1)`. -/
theorem majorana4_chiral_parity :
    matNeg (matMul (matMul (matMul (majorana4 (R := R) 0) (majorana4 1)) (majorana4 2)) (majorana4 3)) =
      parityDiag fockParity2 := by
  have hY := (isHomogHom_true_iff _ _ _).mpr (pauliYGauss_odd (R := R))
  have hI := (isHomogHom_false_iff _ _ _).mpr (IsEvenMat.id (R := ComplexPair R) singleModeParity)
  have h1 : ∀ M : Mat 4 4 (ComplexPair R), matScale (1 : ComplexPair R) M = M := by intro M; funext i j; exact one_mul (M i j)
  rw [matMul_assoc (matMul (majorana4 (R := R) 0) (majorana4 1)) (majorana4 2) (majorana4 3)]
  have h01 : matMul (majorana4 (R := R) 0) (majorana4 1) =
      koszulTensor singleModeParity false (matMul pauliXGauss pauliYGauss) (matId 2) := by
    change matMul (koszulTensor singleModeParity false pauliXGauss (matId 2))
                  (koszulTensor singleModeParity false pauliYGauss (matId 2)) = _
    rw [koszulTensor_interchange false true false _ _ _ _ hY, matMul_id_left]
    simp only [Bool.false_and, signR_false, h1]; rfl
  have h23 : matMul (majorana4 (R := R) 2) (majorana4 3) =
      koszulTensor singleModeParity false (matId 2) (matMul pauliXGauss pauliYGauss) := by
    change matMul (koszulTensor singleModeParity true (matId 2) pauliXGauss)
                  (koszulTensor singleModeParity true (matId 2) pauliYGauss) = _
    rw [koszulTensor_interchange true false true _ _ _ _ hI, matMul_id_left]
    simp only [Bool.and_false, signR_false, h1]; rfl
  rw [h01, h23, koszulTensor_interchange false false false _ _ _ _ hI, matMul_id_right, matMul_id_left]
  simp only [Bool.false_and, signR_false, h1]
  funext i j; fin4_cases i <;> fin4_cases j <;>
    (simp only [matNeg, koszulTensor, matMul, finSum2_eq];
     dsimp only [parityDiag, signR, pauliXGauss, pauliYGauss]; reduce_fin_ites <;> ext_ring)

/-- Universal Clifford braid core `I_4 + γ_a γ_b` over `ComplexPair R`. -/
def majoranaBraidCore (a b : Fin 4) : Mat 4 4 (ComplexPair R) :=
  matAdd (matId 4) (matMul (majorana4 a) (majorana4 b))

private theorem bilinear_sq {a b : Fin 4} (hab : a ≠ b) :
    matMul (matMul (majorana4 (R := R) a) (majorana4 b))
           (matMul (majorana4 a) (majorana4 b)) = matNeg (matId 4) := by
  rw [← matMul_assoc, matMul_assoc (majorana4 a) (majorana4 b) (majorana4 a),
      majorana4_mul_ne hab, matMul_neg_right, ← matMul_assoc, majorana4_sq, matMul_id_left,
      matMul_neg_left, majorana4_sq]

private theorem majoranaBraidCore_adjoint {a b : Fin 4} (hab : a ≠ b) :
    cAdjoint (majoranaBraidCore (R := R) a b) = matSub (matId 4) (matMul (majorana4 a) (majorana4 b)) := by
  have hJ : cAdjoint (matMul (majorana4 (R := R) a) (majorana4 b)) =
      matNeg (matMul (majorana4 a) (majorana4 b)) := by
    rw [cAdjoint_matMul, majorana4_hermitian, majorana4_hermitian, majorana4_mul_ne hab]
  funext i j; simp only [majoranaBraidCore, cAdjoint, matAdd, matSub, matId]
  rw [ComplexPair.conj_add]; change ComplexPair.conj (if j = i then 1 else 0) +
      cAdjoint (matMul (majorana4 a) (majorana4 b)) i j = _
  rw [hJ]; simp only [matNeg]
  by_cases h : i = j
  · subst h; simp only [↓reduceIte]; ext_ring
  · have h' : j ≠ i := fun heq => h heq.symm; simp only [h, h', ↓reduceIte]; ext_ring

theorem majoranaBraidCore_mul_adjoint {a b : Fin 4} (hab : a ≠ b) :
    matMul (cAdjoint (majoranaBraidCore (R := R) a b)) (majoranaBraidCore a b) = matScale (intCast 2) (matId 4) ∧
      matMul (majoranaBraidCore (R := R) a b) (cAdjoint (majoranaBraidCore a b)) = matScale (intCast 2) (matId 4) := by
  rw [majoranaBraidCore_adjoint hab]; unfold majoranaBraidCore
  rw [matMul_sub_left, matMul_add_right, matMul_add_right,
      matMul_add_left, matMul_sub_right, matMul_sub_right, bilinear_sq hab]
  simp only [matMul_id_left, matMul_id_right]
  constructor <;>
    (funext i j; simp only [matSub, matAdd, matNeg, matScale, matId];
     by_cases hij : i = j <;> simp only [hij, ↓reduceIte] <;> poly_ring_r)

/-- Universal Clifford Yang-Baxter identity: for any `A^2 = B^2 = -I_n` with `B A = -A B`,
    `(I + A)(I + B)(I + A) = 2 (A + B) = (I + B)(I + A)(I + B)`. -/
theorem clifford_braid_core_identity {n : Nat} {S : Type} [CommRingOps S]
    {A B : Mat n n S} (hA : matMul A A = matNeg (matId n))
    (hB : matMul B B = matNeg (matId n)) (hBA : matMul B A = matNeg (matMul A B)) :
    matMul (matAdd (matId n) A) (matMul (matAdd (matId n) B) (matAdd (matId n) A)) =
      matMul (matAdd (matId n) B) (matMul (matAdd (matId n) A) (matAdd (matId n) B)) := by
  have hAB : matMul A B = matNeg (matMul B A) := by funext i j; rw [hBA]; simp only [matNeg, neg_neg]
  have hexp : ∀ (U V : Mat n n S),
      matMul U U = matNeg (matId n) → matMul V U = matNeg (matMul U V) →
      matMul (matAdd (matId n) U) (matMul (matAdd (matId n) V) (matAdd (matId n) U)) =
        matScale (intCast 2) (matAdd U V) := by
    intro U V hU hVU
    have hUVU : matMul U (matMul V U) = V := by
      rw [hVU, matMul_neg_right, ← matMul_assoc, hU, matMul_neg_left, matMul_id_left]
      funext i j; simp only [matNeg, neg_neg]
    rw [matMul_add_left, matMul_add_right, matMul_add_right]
    simp only [matMul_id_left, matMul_id_right]
    rw [matMul_add_left, matMul_add_right, matMul_add_right, matMul_add_right]
    simp only [matMul_id_left, matMul_id_right]
    rw [hUVU, hU, hVU]; funext i j; simp only [matAdd, matNeg, matScale]; poly_ring_r
  rw [hexp A B hA hBA, hexp B A hB hAB]; funext i j; simp only [matScale, matAdd]; poly_ring_r
end MajoranaClifford

/-- Exact unitary Majorana braid gate `B_{ab} = (I_4 + γ_a γ_b) / sqrt(2)` over `ComplexPair DyadicQ`. -/
def majoranaBraid (a b : Fin 4) : Mat 4 4 (ComplexPair DyadicQ) :=
  matScale (ComplexPair.ofReal (DyadicQ.mk Dyadic.invSqrt2)) (majoranaBraidCore a b)

private theorem invSqrt2_gauss_mul_two :
    let s : ComplexPair DyadicQ := ComplexPair.ofReal (DyadicQ.mk Dyadic.invSqrt2)
    s * (s * intCast 2) = 1 := by
  have hQ : DyadicQ.mk Dyadic.invSqrt2 * (DyadicQ.mk Dyadic.invSqrt2 * (natCast 2 : DyadicQ)) = 1 := by
    change DyadicQ.mk Dyadic.invSqrt2 * (DyadicQ.mk Dyadic.invSqrt2 * (((0 : DyadicQ) + 1) + 1)) =
      DyadicQ.mk Dyadic.one
    exact (DyadicQ.mk_eq_mk_iff _ _).mpr (by decide)
  change ComplexPair.ofReal (DyadicQ.mk Dyadic.invSqrt2) *
      (ComplexPair.ofReal (DyadicQ.mk Dyadic.invSqrt2) * (natCast 2 : ComplexPair DyadicQ)) = ComplexPair.ofReal 1
  rw [← ComplexPair.ofReal_natCast 2, ← ComplexPair.ofReal_mul, ← ComplexPair.ofReal_mul, hQ]

private theorem scale_invSqrt2_two (M : Mat 4 4 (ComplexPair DyadicQ)) :
    matScale (ComplexPair.ofReal (DyadicQ.mk Dyadic.invSqrt2))
      (matScale (ComplexPair.ofReal (DyadicQ.mk Dyadic.invSqrt2)) (matScale (intCast 2) M)) = M := by
  funext i j; simp only [matScale]
  calc _ = (ComplexPair.ofReal (DyadicQ.mk Dyadic.invSqrt2) *
            (ComplexPair.ofReal (DyadicQ.mk Dyadic.invSqrt2) * intCast 2)) * M i j := by poly_ring_r
    _ = 1 * M i j := by rw [invSqrt2_gauss_mul_two]
    _ = M i j := one_mul _

theorem majoranaBraid_even (a b : Fin 4) : IsEvenMat fockParity2 (majoranaBraid a b) :=
  IsEvenHom.scale _ ((IsEvenMat.id fockParity2).add ((majorana4_odd a).mul_odd_is_even (majorana4_odd b)))

private theorem matAdjoint_majoranaBraid (a b : Fin 4) :
    cAdjoint (majoranaBraid a b) =
      matScale (ComplexPair.ofReal (DyadicQ.mk Dyadic.invSqrt2)) (cAdjoint (majoranaBraidCore a b)) := by
  funext i j; simp only [cAdjoint, majoranaBraid, matScale]; ext_ring

/-- **`majoranaBraid_unitary`**: For all `a ≠ b : Fin 4`, `B_{ab}^† B_{ab} = I_4 = B_{ab} B_{ab}^†`. -/
theorem majoranaBraid_unitary (a b : Fin 4) (hab : a ≠ b) :
    matMul (cAdjoint (majoranaBraid a b)) (majoranaBraid a b) = matId 4 ∧
      matMul (majoranaBraid a b) (cAdjoint (majoranaBraid a b)) = matId 4 := by
  obtain ⟨h1, h2⟩ := majoranaBraidCore_mul_adjoint (R := DyadicQ) hab
  rw [matAdjoint_majoranaBraid]; unfold majoranaBraid
  rw [matMul_scale_left, matMul_scale_right, h1, matMul_scale_left, matMul_scale_right, h2]
  exact ⟨scale_invSqrt2_two _, scale_invSqrt2_two _⟩

/-- **Ivanov Anyonic Exchange Law (`majoranaBraid_ivanov_exchange`)**:
    `B_{ab} γ_a B_{ab}^† = -γ_b`, `B_{ab} γ_b B_{ab}^† = γ_a`, and `B_{ab} γ_c B_{ab}^† = γ_c` (`c ∉ {a,b}`). -/
theorem majoranaBraid_ivanov_exchange (a b c : Fin 4) (hab : a ≠ b) :
    matMul (matMul (majoranaBraid a b) (majorana4 c)) (cAdjoint (majoranaBraid a b)) =
      if c = a then matNeg (majorana4 b) else if c = b then majorana4 a else majorana4 c := by
  have hcore : matMul (matMul (majoranaBraidCore (R := DyadicQ) a b) (majorana4 c))
      (cAdjoint (majoranaBraidCore a b)) =
      matScale (intCast 2)
        (if c = a then matNeg (majorana4 b) else if c = b then majorana4 a else majorana4 c) := by
    rw [majoranaBraidCore_adjoint hab]; unfold majoranaBraidCore
    rw [matMul_add_left, matMul_sub_right, matMul_add_left, matMul_add_left]
    simp only [matMul_id_left, matMul_id_right]
    by_cases hca : c = a
    · subst hca; simp only [↓reduceIte]
      have hJa : matMul (matMul (majorana4 (R := DyadicQ) c) (majorana4 b)) (majorana4 c) = matNeg (majorana4 b) := by
        rw [matMul_assoc, majorana4_mul_ne hab, matMul_neg_right, ← matMul_assoc, majorana4_sq, matMul_id_left]
      have haJ : matMul (majorana4 (R := DyadicQ) c) (matMul (majorana4 c) (majorana4 b)) = majorana4 b := by
        rw [← matMul_assoc, majorana4_sq, matMul_id_left]
      have hJaJ : matMul (matMul (matMul (majorana4 (R := DyadicQ) c) (majorana4 b)) (majorana4 c))
          (matMul (majorana4 c) (majorana4 b)) = majorana4 c := by
        rw [hJa, matMul_neg_left, ← matMul_assoc, majorana4_mul_ne hab,
            matMul_neg_left, matMul_assoc, majorana4_sq, matMul_id_right]
        funext i j; simp only [matNeg, neg_neg]
      rw [hJaJ, hJa, haJ]; funext i j; simp only [matSub, matAdd, matNeg, matScale]; poly_ring_r
    · by_cases hcb : c = b
      · subst hcb; simp only [hca, ↓reduceIte]
        have hJb : matMul (matMul (majorana4 (R := DyadicQ) a) (majorana4 c)) (majorana4 c) = majorana4 a := by
          rw [matMul_assoc, majorana4_sq, matMul_id_right]
        have hbJ : matMul (majorana4 (R := DyadicQ) c) (matMul (majorana4 a) (majorana4 c)) = matNeg (majorana4 a) := by
          rw [← matMul_assoc, majorana4_mul_ne hab, matMul_neg_left, matMul_assoc, majorana4_sq, matMul_id_right]
        have hJbJ : matMul (matMul (matMul (majorana4 (R := DyadicQ) a) (majorana4 c)) (majorana4 c))
            (matMul (majorana4 a) (majorana4 c)) = majorana4 c := by
          rw [hJb, ← matMul_assoc, majorana4_sq, matMul_id_left]
        rw [hJbJ, hJb, hbJ]; funext i j; simp only [matSub, matAdd, matNeg, matScale]; poly_ring_r
      · simp only [hca, hcb, ↓reduceIte]
        have hcommJc : matMul (matMul (majorana4 (R := DyadicQ) a) (majorana4 b)) (majorana4 c) =
            matMul (majorana4 c) (matMul (majorana4 a) (majorana4 b)) := by
          rw [matMul_assoc, majorana4_mul_ne hcb, matMul_neg_right, ← matMul_assoc,
              majorana4_mul_ne hca, matMul_neg_left, matMul_assoc]
          funext i j; simp only [matNeg, neg_neg]
        have hJcJ : matMul (matMul (matMul (majorana4 (R := DyadicQ) a) (majorana4 b)) (majorana4 c))
            (matMul (majorana4 a) (majorana4 b)) = matNeg (majorana4 c) := by
          rw [hcommJc, matMul_assoc, bilinear_sq hab, matMul_neg_right, matMul_id_right]
        rw [hJcJ, hcommJc]; funext i j; simp only [matSub, matAdd, matNeg, matScale]; poly_ring_r
  rw [matAdjoint_majoranaBraid]; unfold majoranaBraid
  rw [matMul_scale_left, matMul_scale_left, matMul_scale_right, hcore]
  exact scale_invSqrt2_two _

/-- **Majorana Vortex Artin Braid Relation (`majoranaBraid_artin`)**:
    For any pairwise distinct modes `a, b, c : Fin 4`, `B_{ab} B_{bc} B_{ab} = B_{bc} B_{ab} B_{bc}`. -/
theorem majoranaBraid_artin (a b c : Fin 4) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    matMul (majoranaBraid a b) (matMul (majoranaBraid b c) (majoranaBraid a b)) =
      matMul (majoranaBraid b c) (matMul (majoranaBraid a b) (majoranaBraid b c)) := by
  have hAB : matMul (matMul (majorana4 (R := DyadicQ) a) (majorana4 b))
      (matMul (majorana4 b) (majorana4 c)) = matMul (majorana4 a) (majorana4 c) := by
    rw [← matMul_assoc, matMul_assoc (majorana4 a) (majorana4 b) (majorana4 b), majorana4_sq, matMul_id_right]
  have hBA : matMul (matMul (majorana4 (R := DyadicQ) b) (majorana4 c)) (matMul (majorana4 a) (majorana4 b)) =
      matNeg (matMul (matMul (majorana4 a) (majorana4 b)) (matMul (majorana4 b) (majorana4 c))) := by
    rw [hAB, ← matMul_assoc (matMul (majorana4 b) (majorana4 c)) (majorana4 a) (majorana4 b),
        matMul_assoc (majorana4 b) (majorana4 c) (majorana4 a), majorana4_mul_ne hac,
        matMul_neg_right, matMul_neg_left, ← matMul_assoc (majorana4 b) (majorana4 a) (majorana4 c),
        majorana4_mul_ne hab, matMul_neg_left, matMul_neg_left,
        matMul_assoc (matMul (majorana4 a) (majorana4 b)) (majorana4 c) (majorana4 b),
        majorana4_mul_ne hbc, matMul_neg_right, hAB]
    funext i j; simp only [matNeg, neg_neg]
  unfold majoranaBraid majoranaBraidCore; simp only [matMul_scale_left, matMul_scale_right]
  exact congrArg _ (congrArg _ (congrArg _
    (clifford_braid_core_identity (bilinear_sq hab) (bilinear_sq hbc) hBA)))

/-! #### 1D Planar Matchgate Wick/Pfaffian Identity vs. 2D `fSWAP` / Bosonic `SWAP` Crossing -/

/-- Embed `A : Mat 2 2 R` on `{0 = |00⟩, 3 = |11⟩}` and `B : Mat 2 2 R` on `{1 = |01⟩, 2 = |10⟩}`. -/
def parityBlockMat {R : Type} [Zero R] (A B : Mat 2 2 R) : Mat 4 4 R :=
  fun i j =>
    if i.val = 0 ∧ j.val = 0 then A 0 0 else if i.val = 0 ∧ j.val = 3 then A 0 1
    else if i.val = 3 ∧ j.val = 0 then A 1 0 else if i.val = 3 ∧ j.val = 3 then A 1 1
    else if i.val = 1 ∧ j.val = 1 then B 0 0 else if i.val = 1 ∧ j.val = 2 then B 0 1
    else if i.val = 2 ∧ j.val = 1 then B 1 0 else if i.val = 2 ∧ j.val = 2 then B 1 1 else 0

def evenSectorBlock {R : Type} (M : Mat 4 4 R) : Mat 2 2 R :=
  fun a b => M (if a.val = 0 then 0 else 3) (if b.val = 0 then 0 else 3)
def oddSectorBlock {R : Type} (M : Mat 4 4 R) : Mat 2 2 R :=
  fun a b => M (if a.val = 0 then 1 else 2) (if b.val = 0 then 1 else 2)

/-- 4-Majorana logical qubit operators `Z_L = -i γ_0 γ_1`, `X_L = -i γ_1 γ_2` on `{|00⟩, |11⟩}`. -/
def logicalZ4 {R : Type} [CommRingOps R] : Mat 4 4 (ComplexPair R) :=
  matScale (-cImag) (matMul (majorana4 0) (majorana4 1))
def logicalX4 {R : Type} [CommRingOps R] : Mat 4 4 (ComplexPair R) :=
  matScale (-cImag) (matMul (majorana4 1) (majorana4 2))

theorem logical4_evenSector_pauli :
    IsEvenMat fockParity2 (logicalZ4 (R := Int)) ∧ IsEvenMat fockParity2 (logicalX4 (R := Int)) ∧
      evenSectorBlock (logicalZ4 (R := Int)) 0 0 = 1 ∧ evenSectorBlock (logicalZ4 (R := Int)) 1 1 = -1 ∧
      evenSectorBlock (logicalX4 (R := Int)) = pauliXGauss := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩; funext a b; revert a b; decide

/-- A `4 × 4` matrix `M` is a **1D Planar Matchgate** `G(A, B)` iff `M` is parity-even
    and `det(A_even) = det(B_odd)`. -/
def IsMatchgate {R : Type} [CommRingOps R] (M : Mat 4 4 R) : Prop :=
  IsEvenMat fockParity2 M ∧ matDet (evenSectorBlock M) = matDet (oddSectorBlock M)

/-- 4-point Wick / Pfaffian defect `det(M_{even}) - det(M_{odd})`. -/
def wickPfaffianDefect {R : Type} [CommRingOps R] (M : Mat 4 4 R) : R :=
  M 0 0 * M 3 3 - M 0 3 * M 3 0 - (M 1 1 * M 2 2 - M 1 2 * M 2 1)

section MatchgateAlgebra
variable {R : Type} [CommRingOps R]

theorem isEvenMat_fockParity2_iff_parityBlockMat (M : Mat 4 4 R) :
    IsEvenMat fockParity2 M ↔ M = parityBlockMat (evenSectorBlock M) (oddSectorBlock M) := by
  refine ⟨fun hM => funext fun i => funext fun j => ?_, fun hEq i j hne => ?_⟩
  · fin4_cases i <;> fin4_cases j <;>
      (dsimp only [parityBlockMat, evenSectorBlock, oddSectorBlock]; reduce_fin_ites <;>
       first | rfl | exact hM _ _ (by decide))
  · rw [hEq]; fin4_cases i <;> fin4_cases j <;>
      (dsimp only [parityBlockMat]; reduce_fin_ites <;> first | rfl | exact absurd hne (by decide))

theorem wickPfaffianDefect_eq_det_sub (M : Mat 4 4 R) :
    wickPfaffianDefect M = matDet (evenSectorBlock M) - matDet (oddSectorBlock M) := by
  rw [matDet_two, matDet_two]; rfl

/-- **1D Planar Matchgate Wick/Pfaffian Identity (`matchgate_pfaffian_identity`)**. -/
theorem matchgate_pfaffian_identity (M : Mat 4 4 R) :
    IsMatchgate M ↔ IsEvenMat fockParity2 M ∧ wickPfaffianDefect M = 0 := by
  unfold IsMatchgate; rw [wickPfaffianDefect_eq_det_sub, sub_eq_zero_iff]

/-- **`matchgate_wick_pfaffian_zero`**: Every matchgate has vanishing 4-point Wick/Pfaffian defect. -/
theorem matchgate_wick_pfaffian_zero {M : Mat 4 4 R} (hM : IsMatchgate M) :
    M 0 0 * M 3 3 - M 0 3 * M 3 0 - (M 1 1 * M 2 2 - M 1 2 * M 2 1) = 0 :=
  ((matchgate_pfaffian_identity M).mp hM).2

theorem IsMatchgate.scale (c : R) {M : Mat 4 4 R} (hM : IsMatchgate M) : IsMatchgate (matScale c M) := by
  rw [matchgate_pfaffian_identity] at hM ⊢; refine ⟨hM.1.scale c, ?_⟩
  rw [show wickPfaffianDefect (matScale c M) = (c * c) * wickPfaffianDefect M by
    unfold wickPfaffianDefect matScale; poly_ring_r, hM.2, mul_zero]

theorem parityBlockMat_mul (A1 B1 A2 B2 : Mat 2 2 R) :
    matMul (parityBlockMat A1 B1) (parityBlockMat A2 B2) = parityBlockMat (matMul A1 A2) (matMul B1 B2) := by
  funext i j; fin4_cases i <;> fin4_cases j <;>
    (simp only [matMul, finSum4_eq]; dsimp only [parityBlockMat]; reduce_fin_ites <;>
     ((try simp only [matMul, finSum2_eq]); poly_ring_r))

theorem matDet_two_mul (X Y : Mat 2 2 R) : matDet (matMul X Y) = matDet X * matDet Y := by
  rw [matDet_two, matDet_two, matDet_two]; simp only [matMul, finSum2_eq]; poly_ring_r

/-- **Matchgate Group Closure (`matchgate_group_closure`)**:
    `G(A1, B1) * G(A2, B2) = G(A1 * A2, B1 * B2)` with `det(A1 * A2) = det(B1 * B2)`. -/
theorem matchgate_group_closure {M1 M2 : Mat 4 4 R} (h1 : IsMatchgate M1) (h2 : IsMatchgate M2) :
    IsMatchgate (matMul M1 M2) := by
  have hProd : matMul M1 M2 =
      parityBlockMat (matMul (evenSectorBlock M1) (evenSectorBlock M2))
                     (matMul (oddSectorBlock M1) (oddSectorBlock M2)) := by
    conv => lhs; rw [(isEvenMat_fockParity2_iff_parityBlockMat M1).mp h1.1,
                     (isEvenMat_fockParity2_iff_parityBlockMat M2).mp h2.1]
    exact parityBlockMat_mul _ _ _ _
  have hev : evenSectorBlock (matMul M1 M2) = matMul (evenSectorBlock M1) (evenSectorBlock M2) := by
    rw [hProd]; funext a b; fin2_cases a <;> fin2_cases b <;> rfl
  have hodd : oddSectorBlock (matMul M1 M2) = matMul (oddSectorBlock M1) (oddSectorBlock M2) := by
    rw [hProd]; funext a b; fin2_cases a <;> fin2_cases b <;> rfl
  refine ⟨h1.1.mul_even h2.1, ?_⟩; rw [hev, hodd, matDet_two_mul, matDet_two_mul, h1.2, h2.2]
end MatchgateAlgebra

/-- **Majorana Braiding Non-Universality (`majoranaBraid_isMatchgate`)**. -/
theorem majoranaBraid_isMatchgate (a b : Fin 4) (hab : a ≠ b) : IsMatchgate (majoranaBraid a b) := by
  apply IsMatchgate.scale; rw [matchgate_pfaffian_identity]
  refine ⟨(IsEvenMat.id fockParity2).add ((majorana4_odd a).mul_odd_is_even (majorana4_odd b)), ?_⟩
  fin4_cases a <;> fin4_cases b <;>
    first | exact absurd rfl hab |
      (simp only [wickPfaffianDefect, majoranaBraidCore, matAdd, matMul, finSum4_eq];
       dsimp only [majorana4]; reduce_fin_ites <;>
       (dsimp only [koszulTensor, signR, pauliXGauss, pauliYGauss, matId]; reduce_fin_ites <;> ext_ring))

def fSWAP {R : Type} [Zero R] [One R] [Neg R] : Mat 4 4 R := koszulSwap singleModeParity singleModeParity
def bosonicSWAP {R : Type} [Zero R] [One R] [Neg R] : Mat 4 4 R :=
  koszulSwap (fun _ : Fin 2 => false) (fun _ : Fin 2 => false)
def czGate4 {R : Type} [Zero R] [One R] [Neg R] : Mat 4 4 R :=
  fun i j => if i = j then (if i.val = 3 then -1 else 1) else 0

section CrossingObstruction
variable {R : Type} [CommRingOps R]
/-- **`fswap_is_matchgate`**: `fSWAP` has `det(A_even) = -1 = det(B_odd)` and is an exact matchgate. -/
theorem fswap_is_matchgate :
    matDet (evenSectorBlock (fSWAP (R := R))) = -1 ∧
      matDet (oddSectorBlock (fSWAP (R := R))) = -1 ∧ IsMatchgate (fSWAP (R := R)) := by
  have he : matDet (evenSectorBlock (fSWAP (R := R))) = -1 := by
    rw [matDet_two]; show (1 : R) * (-1) - 0 * 0 = -1; poly_ring_r
  have ho : matDet (oddSectorBlock (fSWAP (R := R))) = -1 := by
    rw [matDet_two]; show (0 : R) * 0 - 1 * 1 = -1; poly_ring_r
  exact ⟨he, ho, koszulSwap_even singleModeParity singleModeParity, he.trans ho.symm⟩

/-- `CZ = SWAP * fSWAP = fSWAP * SWAP`: `CZ` is the Koszul sign defect between `SWAP` and `fSWAP`. -/
theorem bosonic_swap_mul_fswap_eq_cz :
    matMul (bosonicSWAP (R := R)) fSWAP = czGate4 ∧ matMul fSWAP (bosonicSWAP (R := R)) = czGate4 := by
  constructor <;>
    (funext i j; fin4_cases i <;> fin4_cases j <;>
      (simp only [matMul, finSum4_eq];
       dsimp only [bosonicSWAP, fSWAP, czGate4, koszulSwap, signedMapMat, signR];
       reduce_fin_ites <;> poly_ring_r))

/-- Ring-universal Wick/Pfaffian defect of bosonic `SWAP` (`+2`) and `CZ` (`-2`). -/
theorem bosonic_swap_and_cz_pfaffian_defect :
    IsEvenMat fockParity2 (bosonicSWAP (R := R)) ∧
      matDet (evenSectorBlock (bosonicSWAP (R := R))) = 1 ∧ matDet (oddSectorBlock (bosonicSWAP (R := R))) = -1 ∧
      wickPfaffianDefect (bosonicSWAP (R := R)) = intCast 2 ∧
      IsEvenMat fockParity2 (czGate4 (R := R)) ∧
      matDet (evenSectorBlock (czGate4 (R := R))) = -1 ∧ matDet (oddSectorBlock (czGate4 (R := R))) = 1 ∧
      wickPfaffianDefect (czGate4 (R := R)) = intCast (-2) := by
  have heS : IsEvenMat fockParity2 (bosonicSWAP (R := R)) := fun i j hne => by
    fin4_cases i <;> fin4_cases j <;>
      (dsimp only [bosonicSWAP, koszulSwap, signedMapMat]; reduce_fin_ites <;> exact absurd hne (by decide))
  have heC : IsEvenMat fockParity2 (czGate4 (R := R)) := fun i j hne => by
    fin4_cases i <;> fin4_cases j <;>
      (dsimp only [czGate4]; reduce_fin_ites <;> exact absurd hne (by decide))
  have hdSe : matDet (evenSectorBlock (bosonicSWAP (R := R))) = 1 := by
    rw [matDet_two]; show (1 : R) * 1 - 0 * 0 = 1; poly_ring_r
  have hdSo : matDet (oddSectorBlock (bosonicSWAP (R := R))) = -1 := by
    rw [matDet_two]; show (0 : R) * 0 - 1 * 1 = -1; poly_ring_r
  have hdCe : matDet (evenSectorBlock (czGate4 (R := R))) = -1 := by
    rw [matDet_two]; show (1 : R) * (-1) - 0 * 0 = -1; poly_ring_r
  have hdCo : matDet (oddSectorBlock (czGate4 (R := R))) = 1 := by
    rw [matDet_two]; show (1 : R) * 1 - 0 * 0 = 1; poly_ring_r
  exact ⟨heS, hdSe, hdSo, by rw [wickPfaffianDefect_eq_det_sub, hdSe, hdSo]; poly_ring_r,
         heC, hdCe, hdCo, by rw [wickPfaffianDefect_eq_det_sub, hdCe, hdCo]; poly_ring_r⟩
end CrossingObstruction

/-- **`bosonic_swap_breaks_matchgate`**: Over any `LinearOrderedCommRing R` (`Int`, `DyadicQ`, `ZPhi`),
    neither ungraded `bosonicSWAP` nor `czGate4` is a free-fermion matchgate. -/
theorem bosonic_swap_breaks_matchgate {R : Type} [LinearOrderedCommRing R] :
    ¬ IsMatchgate (bosonicSWAP (R := R)) ∧ ¬ IsMatchgate (czGate4 (R := R)) := by
  obtain ⟨_, _, _, hwS, _, _, _, hwC⟩ := bosonic_swap_and_cz_pfaffian_defect (R := R)
  have h1 : (0 : R) < 1 := LinearOrderedCommRing.zero_lt_one
  have h2 : (0 : R) < intCast 2 := by
    have h2eq : (intCast 2 : R) = 1 + 1 := by poly_ring_r
    rw [h2eq]; exact LinearOrderedCommRing.add_pos h1 h1
  refine ⟨fun hM => LinearOrderedCommRing.ne_of_lt h2
    (hwS.symm.trans (matchgate_wick_pfaffian_zero hM)).symm, fun hM => ?_⟩
  have h0 : (intCast (-2) : R) = 0 := hwC.symm.trans (matchgate_wick_pfaffian_zero hM)
  have hneg : (intCast 2 : R) = 0 := by
    calc (intCast 2 : R) = -intCast (-2) := by poly_ring_r
      _ = 0 := by rw [h0, neg_zero]
  exact LinearOrderedCommRing.ne_of_lt h2 hneg.symm

/-- Microscopic mechanism of the 2D crossing obstruction:
    `fSWAP` permutes linear 1-Majorana operators (`fSWAP γ_0 fSWAP = γ_2`, `fSWAP γ_1 fSWAP = γ_3`),
    whereas bosonic `SWAP` shatters a linear 1-Majorana `γ_0` into a **cubic 3-Majorana**
    non-Gaussian operator `SWAP γ_0 SWAP = -i γ_0 γ_1 γ_2`. -/
theorem fswap_linear_vs_bosonic_swap_cubic_majorana :
    matMul (matMul (fSWAP (R := ComplexPair Int)) (majorana4 0)) fSWAP = majorana4 2 ∧
      matMul (matMul (fSWAP (R := ComplexPair Int)) (majorana4 1)) fSWAP = majorana4 3 ∧
      matMul (matMul (bosonicSWAP (R := ComplexPair Int)) (majorana4 0)) bosonicSWAP =
        matScale (-cImag) (matMul (matMul (majorana4 0) (majorana4 1)) (majorana4 2)) := by
  refine ⟨?_, ?_, ?_⟩ <;> (funext i j; revert i j; decide)

end PvPCore
