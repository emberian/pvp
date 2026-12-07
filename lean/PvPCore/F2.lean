/-
  PvPCore/F2.lean
  Canonical `Classical.choice`-free `F_2` parity fold, bit-vector space `F_2^n`,
  `F_2` inner product, and `F_2` matrix algebra shared across `PvPCore`.
-/

import PvPCore.Tactics

namespace PvPCore

/-! ### Canonical `F_2` Parity Fold (`⨁_{i : Fin n} f(i)`) -/

/-- Structural `F_2` parity fold `⨁_{i : Fin n} f(i)` over `Fin n`. -/
def finXor : {n : Nat} → (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, f => xor (finXor (fun i : Fin n => f i.castSucc)) (f (Fin.last n))

/-- Compatibility alias for `finXor`. -/
abbrev f2Parity : {n : Nat} → (Fin n → Bool) → Bool := @finXor

@[simp] theorem f2Parity_zero (f : Fin 0 → Bool) : finXor f = false := rfl

theorem f2Parity_succ {n : Nat} (f : Fin (n + 1) → Bool) :
    finXor f = xor (finXor (fun i : Fin n => f i.castSucc)) (f (Fin.last n)) := rfl

theorem f2Parity_congr {n : Nat} {f g : Fin n → Bool} (h : ∀ i, f i = g i) :
    finXor f = finXor g := by
  rw [funext h]

@[simp] theorem f2Parity_false {n : Nat} : finXor (fun _ : Fin n => false) = false := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finXor, ih, Bool.xor_false]

theorem f2Parity_eq_false {n : Nat} {f : Fin n → Bool} (h : ∀ i, f i = false) :
    finXor f = false := by
  rw [f2Parity_congr h, f2Parity_false]

theorem f2Parity_xor {n : Nat} (f g : Fin n → Bool) :
    finXor (fun i => xor (f i) (g i)) = xor (finXor f) (finXor g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [finXor]
      rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
      cases finXor (fun i : Fin n => f i.castSucc) <;>
        cases finXor (fun i : Fin n => g i.castSucc) <;>
        cases f (Fin.last n) <;>
        cases g (Fin.last n) <;> rfl

theorem f2Parity_and_left {n : Nat} (a : Bool) (f : Fin n → Bool) :
    finXor (fun i => a && f i) = (a && finXor f) := by
  cases a with
  | false => exact f2Parity_eq_false (fun _ => rfl)
  | true =>
      simp only [Bool.true_and]

theorem f2Parity_and_right {n : Nat} (f : Fin n → Bool) (a : Bool) :
    finXor (fun i => f i && a) = (finXor f && a) := by
  cases a with
  | false =>
      rw [Bool.and_false]
      exact f2Parity_eq_false (fun i => Bool.and_false (f i))
  | true =>
      rw [Bool.and_true]
      exact f2Parity_congr (fun i => Bool.and_true (f i))

theorem f2Parity_comm {m n : Nat} (f : Fin m → Fin n → Bool) :
    finXor (fun i : Fin m => finXor (fun j : Fin n => f i j)) =
      finXor (fun j : Fin n => finXor (fun i : Fin m => f i j)) := by
  induction m with
  | zero => exact f2Parity_false.symm
  | succ m ih =>
      simp only [finXor]
      rw [ih (fun i j => f i.castSucc j)]
      exact (f2Parity_xor _ _).symm

theorem f2Parity_single {n : Nat} (k : Fin n) (v : Bool) :
    finXor (fun i : Fin n => if i = k then v else false) = v := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
      simp only [finXor]
      refine Fin.lastCases ?_ ?_ k
      · rw [f2Parity_eq_false (fun i => by simp [Fin.castSucc_ne_last i])]
        simp
      · intro j
        simp only [(Fin.castSucc_ne_last j).symm, ↓reduceIte, Bool.xor_false]
        rw [f2Parity_congr (g := fun i : Fin n => if i = j then v else false)
          (fun i => by simp [Fin.castSucc_inj])]
        exact ih j

theorem f2Parity_single_right {n : Nat} (k : Fin n) (v : Bool) :
    finXor (fun i : Fin n => if k = i then v else false) = v := by
  rw [f2Parity_congr (g := fun i : Fin n => if i = k then v else false) (fun i => by
    by_cases h : i = k
    · subst h; rfl
    · have h' : k ≠ i := fun e => h e.symm
      simp [h, h'])]
  exact f2Parity_single k v

/-! ### Canonical `F_2^n` Vector Space & Inner Product -/

/-- All-zero bit-vector `0 ∈ F_2^n`. -/
def zeroVec {n : Nat} : Fin n → Bool := fun _ => false
abbrev f2ZeroVec {n : Nat} : Fin n → Bool := zeroVec

/-- Coordinatewise `F_2` addition `u ⊕ w` in `F_2^n`. -/
def vecXor {n : Nat} (u w : Fin n → Bool) : Fin n → Bool :=
  fun i => xor (u i) (w i)
abbrev f2VecXor {n : Nat} (u w : Fin n → Bool) : Fin n → Bool := vecXor u w

/-- Scalar multiplication `a · u` over `F_2`. -/
def vecScaleBool {n : Nat} (a : Bool) (u : Fin n → Bool) : Fin n → Bool :=
  fun i => a && u i
abbrev f2VecScale {n : Nat} (a : Bool) (u : Fin n → Bool) : Fin n → Bool := vecScaleBool a u

/-- Standard basis vector `e_i ∈ F_2^n`. -/
def stdBasisBool {n : Nat} (i : Fin n) : Fin n → Bool :=
  fun k => decide (k = i)
abbrev f2StdBasis {n : Nat} (i : Fin n) : Fin n → Bool := stdBasisBool i

/-- Canonical `F_2` bilinear dot product `⟨u, v⟩ = ⨁_i (u_i ∧ v_i)`. -/
def bitVecDot {n : Nat} (u v : Fin n → Bool) : Bool :=
  finXor (fun i => u i && v i)
abbrev f2DotVec {n : Nat} (u v : Fin n → Bool) : Bool := bitVecDot u v

theorem f2VecXor_comm {n : Nat} (u w : Fin n → Bool) : vecXor u w = vecXor w u := by
  funext i; unfold vecXor; cases u i <;> cases w i <;> rfl

theorem f2VecXor_assoc {n : Nat} (u v w : Fin n → Bool) :
    vecXor (vecXor u v) w = vecXor u (vecXor v w) := by
  funext i; unfold vecXor; cases u i <;> cases v i <;> cases w i <;> rfl

@[simp] theorem f2VecXor_zero_right {n : Nat} (u : Fin n → Bool) : vecXor u zeroVec = u := by
  funext i; unfold vecXor zeroVec; cases u i <;> rfl

@[simp] theorem f2VecXor_zero_left {n : Nat} (u : Fin n → Bool) : vecXor zeroVec u = u := by
  funext i; unfold vecXor zeroVec; cases u i <;> rfl

@[simp] theorem f2VecXor_self {n : Nat} (u : Fin n → Bool) : vecXor u u = zeroVec := by
  funext i; unfold vecXor zeroVec; cases u i <;> rfl

theorem f2VecXor_cancel_left {n : Nat} (u w : Fin n → Bool) : vecXor u (vecXor u w) = w := by
  funext i; unfold vecXor; cases u i <;> cases w i <;> rfl

theorem f2VecXor_cancel_right {n : Nat} (u w : Fin n → Bool) : vecXor (vecXor u w) w = u := by
  funext i; unfold vecXor; cases u i <;> cases w i <;> rfl

@[simp] theorem f2VecScale_false {n : Nat} (u : Fin n → Bool) : vecScaleBool false u = zeroVec := rfl

@[simp] theorem f2VecScale_true {n : Nat} (u : Fin n → Bool) : vecScaleBool true u = u := by
  funext i; unfold vecScaleBool; cases u i <;> rfl

theorem f2DotVec_comm {n : Nat} (u v : Fin n → Bool) : bitVecDot u v = bitVecDot v u := by
  unfold bitVecDot
  exact f2Parity_congr (fun i => Bool.and_comm (u i) (v i))

@[simp] theorem f2DotVec_zero_left {n : Nat} (v : Fin n → Bool) : bitVecDot zeroVec v = false :=
  f2Parity_eq_false (fun _ => rfl)

@[simp] theorem f2DotVec_zero_right {n : Nat} (u : Fin n → Bool) : bitVecDot u zeroVec = false :=
  f2Parity_eq_false (fun i => Bool.and_false (u i))

theorem f2DotVec_xor_left {n : Nat} (u v w : Fin n → Bool) :
    bitVecDot (vecXor u v) w = xor (bitVecDot u w) (bitVecDot v w) := by
  unfold bitVecDot vecXor
  rw [← f2Parity_xor]
  exact f2Parity_congr (fun i => by cases u i <;> cases v i <;> cases w i <;> rfl)

theorem f2DotVec_xor_right {n : Nat} (u v w : Fin n → Bool) :
    bitVecDot u (vecXor v w) = xor (bitVecDot u v) (bitVecDot u w) := by
  rw [f2DotVec_comm, f2DotVec_xor_left, f2DotVec_comm v u, f2DotVec_comm w u]

theorem f2DotVec_scale_left {n : Nat} (a : Bool) (u v : Fin n → Bool) :
    bitVecDot (vecScaleBool a u) v = (a && bitVecDot u v) := by
  unfold bitVecDot vecScaleBool
  rw [← f2Parity_and_left]
  exact f2Parity_congr (fun i => Bool.and_assoc a (u i) (v i))

theorem f2DotVec_stdBasis_left {n : Nat} (k : Fin n) (v : Fin n → Bool) :
    bitVecDot (stdBasisBool k) v = v k := by
  unfold bitVecDot stdBasisBool
  rw [f2Parity_congr (g := fun i : Fin n => if i = k then v k else false) (fun i => by
    by_cases h : i = k
    · subst h; simp
    · simp [h])]
  exact f2Parity_single k (v k)

theorem f2DotVec_stdBasis_right {n : Nat} (u : Fin n → Bool) (k : Fin n) :
    bitVecDot u (stdBasisBool k) = u k := by
  rw [f2DotVec_comm, f2DotVec_stdBasis_left]

/-! ### Canonical `F_2` Matrix Algebra -/

/-- `m × n` Boolean matrix-vector multiplication over `F_2`. -/
def matVecF2 {m n : Nat} (A : Fin m → Fin n → Bool) (x : Fin n → Bool) : Fin m → Bool :=
  fun i => finXor (fun j => A i j && x j)
abbrev f2MatVec {m n : Nat} (A : Fin m → Fin n → Bool) (x : Fin n → Bool) : Fin m → Bool :=
  matVecF2 A x

/-- `m × k × n` Boolean matrix multiplication over `F_2`. -/
def matMulF2 {m k n : Nat} (A : Fin m → Fin k → Bool) (B : Fin k → Fin n → Bool) :
    Fin m → Fin n → Bool :=
  fun i j => finXor (fun l => A i l && B l j)
abbrev f2MatMul {m k n : Nat} (A : Fin m → Fin k → Bool) (B : Fin k → Fin n → Bool) :
    Fin m → Fin n → Bool :=
  matMulF2 A B

/-- `n × n` Boolean identity matrix over `F_2`. -/
def matIdF2 (n : Nat) : Fin n → Fin n → Bool :=
  fun i j => decide (i = j)
abbrev f2MatId (n : Nat) : Fin n → Fin n → Bool := matIdF2 n

@[simp] theorem f2MatVec_zero {m n : Nat} (A : Fin m → Fin n → Bool) :
    matVecF2 A zeroVec = zeroVec := by
  funext i
  exact f2Parity_eq_false (fun j => Bool.and_false (A i j))

theorem f2MatVec_xor {m n : Nat} (A : Fin m → Fin n → Bool) (x y : Fin n → Bool) :
    matVecF2 A (vecXor x y) = vecXor (matVecF2 A x) (matVecF2 A y) := by
  funext i
  unfold matVecF2 vecXor
  rw [← f2Parity_xor]
  exact f2Parity_congr (fun j => by cases A i j <;> cases x j <;> cases y j <;> rfl)

@[simp] theorem f2MatVec_id {n : Nat} (x : Fin n → Bool) : matVecF2 (matIdF2 n) x = x := by
  funext i
  unfold matVecF2 matIdF2
  rw [f2Parity_congr (g := fun j : Fin n => if j = i then x i else false) (fun j => by
    by_cases h : j = i
    · subst h; simp
    · have h' : i ≠ j := fun e => h e.symm
      simp [h, h'])]
  exact f2Parity_single i (x i)

theorem f2MatVec_comp {m k n : Nat} (A : Fin m → Fin k → Bool) (B : Fin k → Fin n → Bool)
    (x : Fin n → Bool) :
    matVecF2 A (matVecF2 B x) = matVecF2 (matMulF2 A B) x := by
  funext i
  unfold matVecF2 matMulF2
  have h1 : (fun l : Fin k => A i l && finXor (fun j : Fin n => B l j && x j)) =
      (fun l : Fin k => finXor (fun j : Fin n => (A i l && B l j) && x j)) := by
    funext l
    rw [← f2Parity_and_left]
    exact f2Parity_congr (fun j => (Bool.and_assoc (A i l) (B l j) (x j)).symm)
  rw [h1, f2Parity_comm]
  exact f2Parity_congr (fun j => f2Parity_and_right (fun l => A i l && B l j) (x j))

theorem f2MatMul_assoc {a b c d : Nat}
    (A : Fin a → Fin b → Bool) (B : Fin b → Fin c → Bool) (C : Fin c → Fin d → Bool) :
    matMulF2 (matMulF2 A B) C = matMulF2 A (matMulF2 B C) := by
  funext i l
  unfold matMulF2
  have hL : (fun k : Fin c => finXor (fun j : Fin b => A i j && B j k) && C k l) =
      (fun k : Fin c => finXor (fun j : Fin b => A i j && (B j k && C k l))) := by
    funext k
    rw [← f2Parity_and_right]
    exact f2Parity_congr (fun j => Bool.and_assoc (A i j) (B j k) (C k l))
  rw [hL, f2Parity_comm]
  exact f2Parity_congr (fun j => f2Parity_and_left (A i j) (fun k => B j k && C k l))

@[simp] theorem f2MatMul_id_left {m n : Nat} (A : Fin m → Fin n → Bool) :
    matMulF2 (matIdF2 m) A = A := by
  funext i j
  unfold matMulF2 matIdF2
  rw [f2Parity_congr (g := fun l : Fin m => if i = l then A i j else false) (fun l => by
    by_cases h : i = l
    · subst h; simp
    · simp [h])]
  exact f2Parity_single_right i (A i j)

@[simp] theorem f2MatMul_id_right {m n : Nat} (A : Fin m → Fin n → Bool) :
    matMulF2 A (matIdF2 n) = A := by
  funext i j
  unfold matMulF2 matIdF2
  rw [f2Parity_congr (g := fun l : Fin n => if l = j then A i j else false) (fun l => by
    by_cases h : l = j
    · subst h; simp
    · simp [h])]
  exact f2Parity_single j (A i j)

/-- Matrix transpose over `F_2`. -/
def transposeF2 {m n : Nat} (A : Fin m → Fin n → Bool) : Fin n → Fin m → Bool :=
  fun j i => A i j

@[simp] theorem transposeF2_transposeF2 {m n : Nat} (A : Fin m → Fin n → Bool) :
    transposeF2 (transposeF2 A) = A := rfl

theorem f2DotVec_matVec_transpose {m n : Nat} (A : Mat m n Bool)
    (u : Fin m → Bool) (v : Fin n → Bool) :
    bitVecDot u (matVecF2 A v) = bitVecDot (matVecF2 (transpose A) u) v := by
  unfold bitVecDot matVecF2 transpose
  have hL : (fun i : Fin m => u i && finXor (fun j : Fin n => A i j && v j)) =
      (fun i : Fin m => finXor (fun j : Fin n => (A i j && u i) && v j)) := by
    funext i
    rw [← f2Parity_and_left]
    exact f2Parity_congr (fun j => by cases u i <;> cases A i j <;> cases v j <;> rfl)
  rw [hL, f2Parity_comm]
  exact f2Parity_congr (fun j => f2Parity_and_right (fun i => A i j && u i) (v j))

theorem bitVecDot_matVecF2_right {m n : Nat} (A : Fin m → Fin n → Bool)
    (u : Fin m → Bool) (v : Fin n → Bool) :
    bitVecDot u (matVecF2 A v) = bitVecDot (matVecF2 (transposeF2 A) u) v :=
  f2DotVec_matVec_transpose A u v

theorem matVecF2_transpose_dot {m n : Nat} (A : Fin m → Fin n → Bool)
    (x : Fin n → Bool) (y : Fin m → Bool) :
    bitVecDot (matVecF2 A x) y = bitVecDot x (matVecF2 (transposeF2 A) y) := by
  rw [f2DotVec_comm, f2DotVec_matVec_transpose, f2DotVec_comm]
  rfl

/-! ### Canonical Boolean-Cube Extension & Polymorphic Cube Sum -/

/-- Extend a point of `{0, 1}^N` by a last coordinate `b`. -/
def bsnoc {N : Nat} (x : Fin N → Bool) (b : Bool) : Fin (N + 1) → Bool :=
  fun k => if h : k.val < N then x ⟨k.val, h⟩ else b

/-- Sum over all `2^N` points of the cube, splitting on the last coordinate. -/
def cubeSum {R : Type} [Zero R] [Add R] : {N : Nat} → ((Fin N → Bool) → R) → R
  | 0, f => f (fun k => k.elim0)
  | _ + 1, f => cubeSum (fun x => f (bsnoc x false)) + cubeSum (fun x => f (bsnoc x true))

theorem bsnoc_castSucc {N : Nat} (x : Fin N → Bool) (b : Bool) (j : Fin N) :
    bsnoc x b j.castSucc = x j :=
  dite_eq_left j.isLt

theorem bsnoc_last {N : Nat} (x : Fin N → Bool) (b : Bool) :
    bsnoc x b (Fin.last N) = b :=
  dite_eq_right (Nat.lt_irrefl N)

theorem bsnoc_eta {N : Nat} (x : Fin (N + 1) → Bool) :
    bsnoc (fun j : Fin N => x j.castSucc) (x (Fin.last N)) = x := by
  funext k
  refine Fin.lastCases ?_ (fun j => ?_) k
  · exact bsnoc_last _ _
  · exact bsnoc_castSucc _ _ j

theorem vecXor_bsnoc {N : Nat} (u w : Fin N → Bool) (a b : Bool) :
    vecXor (bsnoc u a) (bsnoc w b) = bsnoc (vecXor u w) (xor a b) := by
  funext k
  refine Fin.lastCases ?_ (fun j => ?_) k
  · change xor (bsnoc u a (Fin.last N)) (bsnoc w b (Fin.last N)) =
      bsnoc (vecXor u w) (xor a b) (Fin.last N)
    rw [bsnoc_last, bsnoc_last, bsnoc_last]
  · change xor (bsnoc u a j.castSucc) (bsnoc w b j.castSucc) =
      bsnoc (vecXor u w) (xor a b) j.castSucc
    rw [bsnoc_castSucc, bsnoc_castSucc, bsnoc_castSucc]
    rfl

theorem cubeSum_congr {R : Type} [Zero R] [Add R] {N : Nat}
    {f g : (Fin N → Bool) → R} (h : ∀ x, f x = g x) :
    cubeSum f = cubeSum g := by
  rw [funext h]

theorem cubeSum_add {R : Type} [CommRingOps R] {N : Nat} (f g : (Fin N → Bool) → R) :
    cubeSum (fun x => f x + g x) = cubeSum f + cubeSum g := by
  induction N with
  | zero => rfl
  | succ N ih =>
      simp only [cubeSum]
      rw [ih, ih, CommRingOps.add_add_add_comm]

/-! ### Constructive Integer Absolute Value (`Classical.choice`-Free) -/

/-- Constructive integer absolute value `|z| : Int`. -/
def intAbs (z : Int) : Int := if 0 ≤ z then z else -z

theorem intAbs_of_nonneg {z : Int} (h : 0 ≤ z) : intAbs z = z :=
  ite_eq_left h

private theorem intAbs_of_not_nonneg {z : Int} (h : ¬ 0 ≤ z) : intAbs z = -z :=
  ite_eq_right h

theorem intAbs_of_nonpos {z : Int} (h : z ≤ 0) : intAbs z = -z := by
  cases Decidable.em (0 ≤ z) with
  | inl h0 =>
      rw [intAbs_of_nonneg h0]
      omega
  | inr h0 =>
      exact intAbs_of_not_nonneg h0

theorem intAbs_nonneg (z : Int) : 0 ≤ intAbs z := by
  cases Decidable.em (0 ≤ z) with
  | inl h =>
      rw [intAbs_of_nonneg h]
      exact h
  | inr h =>
      rw [intAbs_of_not_nonneg h]
      omega

theorem intAbs_zero : intAbs 0 = 0 := rfl

theorem intAbs_neg (z : Int) : intAbs (-z) = intAbs z := by
  cases Decidable.em (0 ≤ z) with
  | inl hz =>
      rw [intAbs_of_nonneg hz, intAbs_of_nonpos (by omega), Int.neg_neg]
  | inr hz =>
      rw [intAbs_of_not_nonneg hz, intAbs_of_nonneg (by omega)]

theorem le_intAbs (z : Int) : z ≤ intAbs z := by
  cases Decidable.em (0 ≤ z) with
  | inl hz =>
      rw [intAbs_of_nonneg hz]
      exact Int.le_refl z
  | inr hz =>
      rw [intAbs_of_not_nonneg hz]
      omega

theorem neg_le_intAbs (z : Int) : -z ≤ intAbs z := by
  cases Decidable.em (0 ≤ z) with
  | inl hz =>
      rw [intAbs_of_nonneg hz]
      omega
  | inr hz =>
      rw [intAbs_of_not_nonneg hz]
      exact Int.le_refl (-z)

theorem intAbs_le_iff {z b : Int} : intAbs z ≤ b ↔ -b ≤ z ∧ z ≤ b := by
  cases Decidable.em (0 ≤ z) with
  | inl hz =>
      rw [intAbs_of_nonneg hz]
      exact ⟨fun h => ⟨by omega, h⟩, fun ⟨_, h⟩ => h⟩
  | inr hz =>
      rw [intAbs_of_not_nonneg hz]
      exact ⟨fun h => ⟨by omega, by omega⟩, fun ⟨h, _⟩ => by omega⟩

theorem intAbs_add_le (a b : Int) : intAbs (a + b) ≤ intAbs a + intAbs b := by
  cases Decidable.em (0 ≤ a) with
  | inl ha =>
      cases Decidable.em (0 ≤ b) with
      | inl hb =>
          rw [intAbs_of_nonneg ha, intAbs_of_nonneg hb, intAbs_of_nonneg (by omega)]
          exact Int.le_refl _
      | inr hb =>
          rw [intAbs_of_nonneg ha, intAbs_of_not_nonneg hb]
          cases Decidable.em (0 ≤ a + b) with
          | inl hab => rw [intAbs_of_nonneg hab]; omega
          | inr hab => rw [intAbs_of_not_nonneg hab]; omega
  | inr ha =>
      cases Decidable.em (0 ≤ b) with
      | inl hb =>
          rw [intAbs_of_not_nonneg ha, intAbs_of_nonneg hb]
          cases Decidable.em (0 ≤ a + b) with
          | inl hab => rw [intAbs_of_nonneg hab]; omega
          | inr hab => rw [intAbs_of_not_nonneg hab]; omega
      | inr hb =>
          rw [intAbs_of_not_nonneg ha, intAbs_of_not_nonneg hb, intAbs_of_not_nonneg (by omega)]
          omega

theorem intAbs_sub_le (a b : Int) : intAbs (a - b) ≤ intAbs a + intAbs b := by
  have h := intAbs_add_le a (-b)
  rw [Int.sub_eq_add_neg, ← intAbs_neg b]
  exact h

theorem intAbs_mul (a b : Int) : intAbs (a * b) = intAbs a * intAbs b := by
  cases Decidable.em (0 ≤ a) with
  | inl ha =>
      cases Decidable.em (0 ≤ b) with
      | inl hb =>
          rw [intAbs_of_nonneg ha, intAbs_of_nonneg hb,
              intAbs_of_nonneg (Int.mul_nonneg ha hb)]
      | inr hb =>
          have hb' : b ≤ 0 := by omega
          have hmul : a * b ≤ 0 := by
            have h0 := Int.mul_nonneg ha (show 0 ≤ -b by omega)
            rw [Int.mul_neg] at h0; omega
          rw [intAbs_of_nonneg ha, intAbs_of_nonpos hb',
              intAbs_of_nonpos hmul, Int.mul_neg]
  | inr ha =>
      have ha' : a ≤ 0 := by omega
      cases Decidable.em (0 ≤ b) with
      | inl hb =>
          have hmul : a * b ≤ 0 := by
            have h0 := Int.mul_nonneg (show 0 ≤ -a by omega) hb
            rw [Int.neg_mul] at h0; omega
          rw [intAbs_of_nonpos ha', intAbs_of_nonneg hb,
              intAbs_of_nonpos hmul, Int.neg_mul]
      | inr hb =>
          have hb' : b ≤ 0 := by omega
          have hmul : 0 ≤ a * b := by
            have h0 := Int.mul_nonneg (show 0 ≤ -a by omega) (show 0 ≤ -b by omega)
            rw [Int.neg_mul_neg] at h0; exact h0
          rw [intAbs_of_nonpos ha', intAbs_of_nonpos hb',
              intAbs_of_nonneg hmul, Int.neg_mul_neg]

theorem intAbs_sq (z : Int) : intAbs z * intAbs z = z * z := by
  cases Decidable.em (0 ≤ z) with
  | inl hz =>
      rw [intAbs_of_nonneg hz]
  | inr hz =>
      rw [intAbs_of_not_nonneg hz]
      exact Int.neg_mul_neg z z

end PvPCore
