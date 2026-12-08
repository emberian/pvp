/-
  PvPCore/F2.lean
  Canonical `Classical.choice`-free `F_2` parity fold, bit-vector space `F_2^n`,
  `F_2` inner product, `F_2` matrix algebra, hypercube `cubeSum` algebra,
  Boolean sign/phase helpers, and constructive `intAbs` shared across `PvPCore`.
-/

import PvPCore.Tactics

namespace PvPCore

/-! ### Elementary `Bool` XOR Helper -/

theorem xor_eq_false_iff (a b : Bool) : xor a b = false ↔ a = b := by
  cases a <;> cases b <;> decide

/-! ### Canonical `F_2` Parity Fold (`⨁_{i : Fin n} f(i)`) -/

/-- Structural `F_2` parity fold `⨁_{i : Fin n} f(i)` over `Fin n`. -/
def finXor : {n : Nat} → (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, f => xor (finXor (fun i : Fin n => f i.castSucc)) (f (Fin.last n))

@[simp] theorem finXor_zero (f : Fin 0 → Bool) : finXor f = false := rfl

theorem finXor_succ {n : Nat} (f : Fin (n + 1) → Bool) :
    finXor f = xor (finXor (fun i : Fin n => f i.castSucc)) (f (Fin.last n)) := rfl

theorem finXor_congr {n : Nat} {f g : Fin n → Bool} (h : ∀ i, f i = g i) :
    finXor f = finXor g := by
  rw [funext h]

/-- Split `finXor` at `0` and `Fin.succ` (matching `Fin.cases` / `basisBits`). -/
theorem finXor_succ_front : ∀ {n : Nat} (f : Fin (n + 1) → Bool),
    finXor f = xor (f 0) (finXor (fun i : Fin n => f i.succ))
  | 0, f => by
      change xor false (f (Fin.last 0)) = xor (f 0) false
      have h0 : (Fin.last 0 : Fin 1) = 0 := rfl
      rw [h0, Bool.false_xor, Bool.xor_false]
  | n + 1, f => by
      change xor (finXor (fun i : Fin (n + 1) => f i.castSucc)) (f (Fin.last (n + 1))) =
        xor (f 0) (xor (finXor (fun i : Fin n => f i.castSucc.succ)) (f (Fin.last n).succ))
      rw [finXor_succ_front (fun i : Fin (n + 1) => f i.castSucc)]
      have h0 : ((0 : Fin (n + 1)).castSucc : Fin (n + 2)) = 0 := rfl
      have hcs : ∀ i : Fin n, (i.succ.castSucc : Fin (n + 2)) = i.castSucc.succ := fun _ => rfl
      have hlast : (Fin.last (n + 1) : Fin (n + 2)) = (Fin.last n).succ := rfl
      rw [h0, hlast, Bool.xor_assoc, finXor_congr (fun i => congrArg f (hcs i))]

@[simp] theorem finXor_false {n : Nat} : finXor (fun _ : Fin n => false) = false := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finXor, ih, Bool.xor_false]

theorem finXor_eq_false {n : Nat} {f : Fin n → Bool} (h : ∀ i, f i = false) :
    finXor f = false := by
  rw [finXor_congr h, finXor_false]

theorem finXor_xor {n : Nat} (f g : Fin n → Bool) :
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

theorem finXor_and_left {n : Nat} (a : Bool) (f : Fin n → Bool) :
    finXor (fun i => a && f i) = (a && finXor f) := by
  cases a with
  | false => exact finXor_eq_false (fun _ => rfl)
  | true =>
      simp only [Bool.true_and]

theorem finXor_and_right {n : Nat} (f : Fin n → Bool) (a : Bool) :
    finXor (fun i => f i && a) = (finXor f && a) := by
  cases a with
  | false =>
      rw [Bool.and_false]
      exact finXor_eq_false (fun i => Bool.and_false (f i))
  | true =>
      rw [Bool.and_true]
      exact finXor_congr (fun i => Bool.and_true (f i))

theorem finXor_comm {m n : Nat} (f : Fin m → Fin n → Bool) :
    finXor (fun i : Fin m => finXor (fun j : Fin n => f i j)) =
      finXor (fun j : Fin n => finXor (fun i : Fin m => f i j)) := by
  induction m with
  | zero => exact finXor_false.symm
  | succ m ih =>
      simp only [finXor]
      rw [ih (fun i j => f i.castSucc j)]
      exact (finXor_xor _ _).symm

theorem finXor_single {n : Nat} (k : Fin n) (v : Bool) :
    finXor (fun i : Fin n => if i = k then v else false) = v := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
      simp only [finXor]
      refine Fin.lastCases ?_ ?_ k
      · rw [finXor_eq_false (fun i => by simp [Fin.castSucc_ne_last i])]
        simp
      · intro j
        simp only [(Fin.castSucc_ne_last j).symm, ↓reduceIte, Bool.xor_false]
        rw [finXor_congr (g := fun i : Fin n => if i = j then v else false)
          (fun i => by simp [Fin.castSucc_inj])]
        exact ih j

theorem finXor_single_right {n : Nat} (k : Fin n) (v : Bool) :
    finXor (fun i : Fin n => if k = i then v else false) = v := by
  rw [finXor_congr (g := fun i : Fin n => if i = k then v else false) (fun i => by
    by_cases h : i = k
    · subst h; rfl
    · have h' : k ≠ i := fun e => h e.symm
      simp [h, h'])]
  exact finXor_single k v

theorem finXor_eq_single {n : Nat} (k : Fin n) {f : Fin n → Bool}
    (h : ∀ i, i ≠ k → f i = false) :
    finXor f = f k := by
  rw [finXor_congr (g := fun i => if i = k then f k else false)
    (fun i => by by_cases hi : i = k <;> simp [hi, h i])]
  exact finXor_single k (f k)

/-- Invariance of `finXor` under any bijection `π` on `Fin n`. -/
theorem finXor_bijection {n : Nat} (π π_inv : Fin n → Fin n)
    (hL : ∀ i, π_inv (π i) = i) (hR : ∀ i, π (π_inv i) = i) (f : Fin n → Bool) :
    finXor (fun i => f (π i)) = finXor f := by
  have hdbl1 : finXor (fun i : Fin n => f (π i)) =
      finXor (fun i : Fin n => finXor (fun j : Fin n => if π i = j then f j else false)) := by
    apply finXor_congr; intro i
    have h := finXor_single (π i) (f (π i))
    have heq : (fun j : Fin n => if π i = j then f j else false) =
        (fun j : Fin n => if j = π i then f (π i) else false) := by
      funext j
      by_cases hj : j = π i
      · subst hj; simp
      · simp [hj, Ne.symm hj]
    rw [heq, h]
  have hdbl2 : finXor f =
      finXor (fun j : Fin n => finXor (fun i : Fin n => if π i = j then f j else false)) := by
    apply finXor_congr; intro j
    have heq : (fun i : Fin n => if π i = j then f j else false) =
        (fun i : Fin n => if i = π_inv j then f j else false) := by
      funext i
      by_cases hi : i = π_inv j
      · subst hi; simp [hR j]
      · have hne : π i ≠ j := fun h => hi (by rw [← hL i, h])
        simp [hi, hne]
    rw [heq, finXor_single]
  rw [hdbl1, hdbl2, finXor_comm]

/-! ### Canonical `F_2^n` Vector Space & Inner Product -/

/-- Constructive `DecidableEq` on `Fin n → Bool` without `Classical.choice`. -/
instance decEqBitVec {n : Nat} : DecidableEq (Fin n → Bool) := fun x y =>
  if h : ∀ i : Fin n, x i = y i then isTrue (funext h)
  else isFalse (fun heq => h (fun i => congrFun heq i))

/-- All-zero bit-vector `0 ∈ F_2^n`. -/
def zeroVec {n : Nat} : Fin n → Bool := fun _ => false

/-- Computational basis index `|0^n⟩` in `Fin (2^n)`. -/
def zeroBasis (n : Nat) : Fin (2 ^ n) := ⟨0, Nat.two_pow_pos n⟩

/-- Coordinatewise `F_2` addition `u ⊕ w` in `F_2^n`. -/
def vecXor {n : Nat} (u w : Fin n → Bool) : Fin n → Bool :=
  fun i => xor (u i) (w i)

/-- Scalar multiplication `a · u` over `F_2`. -/
def vecScaleBool {n : Nat} (a : Bool) (u : Fin n → Bool) : Fin n → Bool :=
  fun i => a && u i

/-- Standard basis vector `e_i ∈ F_2^n`. -/
def stdBasisBool {n : Nat} (i : Fin n) : Fin n → Bool :=
  fun k => decide (k = i)

/-- Flip coordinate `i` of a bit-vector `x : Fin n → Bool` (`x ⊕ e_i`). -/
def flipBit {n : Nat} (x : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  fun k => if k = i then !x k else x k

/-- Pull back a bit-vector `x : Fin n → Bool` along an index map `f : Fin m → Fin n`. -/
def reindexBits {m n : Nat} (f : Fin m → Fin n) (x : Fin n → Bool) : Fin m → Bool :=
  fun i => x (f i)

/-- Canonical `F_2` bilinear dot product `⟨u, v⟩ = ⨁_i (u_i ∧ v_i)`. -/
def bitVecDot {n : Nat} (u v : Fin n → Bool) : Bool :=
  finXor (fun i => u i && v i)

theorem flipBit_flipBit {n : Nat} (x : Fin n → Bool) (i : Fin n) :
    flipBit (flipBit x i) i = x := by
  funext k
  by_cases h : k = i <;> simp [flipBit, h]

theorem vecXor_comm {n : Nat} (u w : Fin n → Bool) : vecXor u w = vecXor w u := by
  funext i; unfold vecXor; cases u i <;> cases w i <;> rfl

theorem vecXor_assoc {n : Nat} (u v w : Fin n → Bool) :
    vecXor (vecXor u v) w = vecXor u (vecXor v w) := by
  funext i; unfold vecXor; cases u i <;> cases v i <;> cases w i <;> rfl

@[simp] theorem vecXor_zero_right {n : Nat} (u : Fin n → Bool) : vecXor u zeroVec = u := by
  funext i; unfold vecXor zeroVec; cases u i <;> rfl

@[simp] theorem vecXor_zero_left {n : Nat} (u : Fin n → Bool) : vecXor zeroVec u = u := by
  funext i; unfold vecXor zeroVec; cases u i <;> rfl

@[simp] theorem vecXor_self {n : Nat} (u : Fin n → Bool) : vecXor u u = zeroVec := by
  funext i; unfold vecXor zeroVec; cases u i <;> rfl

theorem vecXor_cancel_left {n : Nat} (u w : Fin n → Bool) : vecXor u (vecXor u w) = w := by
  funext i; unfold vecXor; cases u i <;> cases w i <;> rfl

theorem vecXor_cancel_right {n : Nat} (u w : Fin n → Bool) : vecXor (vecXor u w) w = u := by
  funext i; unfold vecXor; cases u i <;> cases w i <;> rfl

@[simp] theorem vecScaleBool_false {n : Nat} (u : Fin n → Bool) :
    vecScaleBool false u = zeroVec := rfl

@[simp] theorem vecScaleBool_true {n : Nat} (u : Fin n → Bool) : vecScaleBool true u = u := by
  funext i; unfold vecScaleBool; cases u i <;> rfl

theorem bitVecDot_comm {n : Nat} (u v : Fin n → Bool) : bitVecDot u v = bitVecDot v u := by
  unfold bitVecDot
  exact finXor_congr (fun i => Bool.and_comm (u i) (v i))

@[simp] theorem bitVecDot_zero_left {n : Nat} (v : Fin n → Bool) : bitVecDot zeroVec v = false :=
  finXor_eq_false (fun _ => rfl)

@[simp] theorem bitVecDot_zero_right {n : Nat} (u : Fin n → Bool) : bitVecDot u zeroVec = false :=
  finXor_eq_false (fun i => Bool.and_false (u i))

theorem bitVecDot_xor_left {n : Nat} (u v w : Fin n → Bool) :
    bitVecDot (vecXor u v) w = xor (bitVecDot u w) (bitVecDot v w) := by
  unfold bitVecDot vecXor
  rw [← finXor_xor]
  exact finXor_congr (fun i => by cases u i <;> cases v i <;> cases w i <;> rfl)

theorem bitVecDot_xor_right {n : Nat} (u v w : Fin n → Bool) :
    bitVecDot u (vecXor v w) = xor (bitVecDot u v) (bitVecDot u w) := by
  rw [bitVecDot_comm, bitVecDot_xor_left, bitVecDot_comm v u, bitVecDot_comm w u]

theorem bitVecDot_scale_left {n : Nat} (a : Bool) (u v : Fin n → Bool) :
    bitVecDot (vecScaleBool a u) v = (a && bitVecDot u v) := by
  unfold bitVecDot vecScaleBool
  rw [← finXor_and_left]
  exact finXor_congr (fun i => Bool.and_assoc a (u i) (v i))

theorem bitVecDot_stdBasis_left {n : Nat} (k : Fin n) (v : Fin n → Bool) :
    bitVecDot (stdBasisBool k) v = v k := by
  unfold bitVecDot stdBasisBool
  rw [finXor_congr (g := fun i : Fin n => if i = k then v k else false) (fun i => by
    by_cases h : i = k
    · subst h; simp
    · simp [h])]
  exact finXor_single k (v k)

theorem bitVecDot_stdBasis_right {n : Nat} (u : Fin n → Bool) (k : Fin n) :
    bitVecDot u (stdBasisBool k) = u k := by
  rw [bitVecDot_comm, bitVecDot_stdBasis_left]

/-! ### Canonical `F_2` Matrix Algebra -/

/-- `m × n` Boolean matrix-vector multiplication over `F_2`. -/
def matVecF2 {m n : Nat} (A : Fin m → Fin n → Bool) (x : Fin n → Bool) : Fin m → Bool :=
  fun i => finXor (fun j => A i j && x j)

/-- `m × k × n` Boolean matrix multiplication over `F_2`. -/
def matMulF2 {m k n : Nat} (A : Fin m → Fin k → Bool) (B : Fin k → Fin n → Bool) :
    Fin m → Fin n → Bool :=
  fun i j => finXor (fun l => A i l && B l j)

/-- `n × n` Boolean identity matrix over `F_2`. -/
def matIdF2 (n : Nat) : Fin n → Fin n → Bool :=
  fun i j => decide (i = j)

@[simp] theorem matVecF2_zero {m n : Nat} (A : Fin m → Fin n → Bool) :
    matVecF2 A zeroVec = zeroVec := by
  funext i
  exact finXor_eq_false (fun j => Bool.and_false (A i j))

theorem matVecF2_xor {m n : Nat} (A : Fin m → Fin n → Bool) (x y : Fin n → Bool) :
    matVecF2 A (vecXor x y) = vecXor (matVecF2 A x) (matVecF2 A y) := by
  funext i
  unfold matVecF2 vecXor
  rw [← finXor_xor]
  exact finXor_congr (fun j => by cases A i j <;> cases x j <;> cases y j <;> rfl)

@[simp] theorem matVecF2_id {n : Nat} (x : Fin n → Bool) : matVecF2 (matIdF2 n) x = x := by
  funext i
  unfold matVecF2 matIdF2
  rw [finXor_congr (g := fun j : Fin n => if j = i then x i else false) (fun j => by
    by_cases h : j = i
    · subst h; simp
    · have h' : i ≠ j := fun e => h e.symm
      simp [h, h'])]
  exact finXor_single i (x i)

theorem matVecF2_comp {m k n : Nat} (A : Fin m → Fin k → Bool) (B : Fin k → Fin n → Bool)
    (x : Fin n → Bool) :
    matVecF2 A (matVecF2 B x) = matVecF2 (matMulF2 A B) x := by
  funext i
  unfold matVecF2 matMulF2
  have h1 : (fun l : Fin k => A i l && finXor (fun j : Fin n => B l j && x j)) =
      (fun l : Fin k => finXor (fun j : Fin n => (A i l && B l j) && x j)) := by
    funext l
    rw [← finXor_and_left]
    exact finXor_congr (fun j => (Bool.and_assoc (A i l) (B l j) (x j)).symm)
  rw [h1, finXor_comm]
  exact finXor_congr (fun j => finXor_and_right (fun l => A i l && B l j) (x j))

theorem matMulF2_assoc {a b c d : Nat}
    (A : Fin a → Fin b → Bool) (B : Fin b → Fin c → Bool) (C : Fin c → Fin d → Bool) :
    matMulF2 (matMulF2 A B) C = matMulF2 A (matMulF2 B C) := by
  funext i l
  unfold matMulF2
  have hL : (fun k : Fin c => finXor (fun j : Fin b => A i j && B j k) && C k l) =
      (fun k : Fin c => finXor (fun j : Fin b => A i j && (B j k && C k l))) := by
    funext k
    rw [← finXor_and_right]
    exact finXor_congr (fun j => Bool.and_assoc (A i j) (B j k) (C k l))
  rw [hL, finXor_comm]
  exact finXor_congr (fun j => finXor_and_left (A i j) (fun k => B j k && C k l))

@[simp] theorem matMulF2_id_left {m n : Nat} (A : Fin m → Fin n → Bool) :
    matMulF2 (matIdF2 m) A = A := by
  funext i j
  unfold matMulF2 matIdF2
  rw [finXor_congr (g := fun l : Fin m => if i = l then A i j else false) (fun l => by
    by_cases h : i = l
    · subst h; simp
    · simp [h])]
  exact finXor_single_right i (A i j)

@[simp] theorem matMulF2_id_right {m n : Nat} (A : Fin m → Fin n → Bool) :
    matMulF2 A (matIdF2 n) = A := by
  funext i j
  unfold matMulF2 matIdF2
  rw [finXor_congr (g := fun l : Fin n => if l = j then A i j else false) (fun l => by
    by_cases h : l = j
    · subst h; simp
    · simp [h])]
  exact finXor_single j (A i j)

/-- Matrix transpose over `F_2`. -/
def transposeF2 {m n : Nat} (A : Fin m → Fin n → Bool) : Fin n → Fin m → Bool :=
  fun j i => A i j

@[simp] theorem transposeF2_transposeF2 {m n : Nat} (A : Fin m → Fin n → Bool) :
    transposeF2 (transposeF2 A) = A := rfl

theorem bitVecDot_matVecF2_transpose {m n : Nat} (A : Mat m n Bool)
    (u : Fin m → Bool) (v : Fin n → Bool) :
    bitVecDot u (matVecF2 A v) = bitVecDot (matVecF2 (transpose A) u) v := by
  unfold bitVecDot matVecF2 transpose
  have hL : (fun i : Fin m => u i && finXor (fun j : Fin n => A i j && v j)) =
      (fun i : Fin m => finXor (fun j : Fin n => (A i j && u i) && v j)) := by
    funext i
    rw [← finXor_and_left]
    exact finXor_congr (fun j => by cases u i <;> cases A i j <;> cases v j <;> rfl)
  rw [hL, finXor_comm]
  exact finXor_congr (fun j => finXor_and_right (fun i => A i j && u i) (v j))

theorem bitVecDot_matVecF2_right {m n : Nat} (A : Fin m → Fin n → Bool)
    (u : Fin m → Bool) (v : Fin n → Bool) :
    bitVecDot u (matVecF2 A v) = bitVecDot (matVecF2 (transposeF2 A) u) v :=
  bitVecDot_matVecF2_transpose A u v

theorem matVecF2_transpose_dot {m n : Nat} (A : Fin m → Fin n → Bool)
    (x : Fin n → Bool) (y : Fin m → Bool) :
    bitVecDot (matVecF2 A x) y = bitVecDot x (matVecF2 (transposeF2 A) y) := by
  rw [bitVecDot_comm, bitVecDot_matVecF2_transpose, bitVecDot_comm]
  rfl

/-! ### Boolean-Cube Extension, Split/Append & Sign Helpers -/

/-- Extend a point of `{0, 1}^N` by a last coordinate `b`. -/
def bsnoc {N : Nat} (x : Fin N → Bool) (b : Bool) : Fin (N + 1) → Bool :=
  fun k => if h : k.val < N then x ⟨k.val, h⟩ else b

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

theorem bsnoc_zero (v : Nat) : bsnoc (zeroVec (n := v)) false = zeroVec := by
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

theorem flipBit_bsnoc_last {N : Nat} (y : Fin N → Bool) (b : Bool) :
    flipBit (bsnoc y b) (Fin.last N) = bsnoc y (!b) := by
  funext k
  refine Fin.lastCases ?_ (fun j => ?_) k
  · simp [flipBit, bsnoc_last]
  · simp [flipBit, bsnoc_castSucc, Fin.castSucc_ne_last j]

theorem flipBit_bsnoc_castSucc {N : Nat} (y : Fin N → Bool) (b : Bool) (j : Fin N) :
    flipBit (bsnoc y b) j.castSucc = bsnoc (flipBit y j) b := by
  funext k
  refine Fin.lastCases ?_ (fun l => ?_) k
  · simp [flipBit, bsnoc_last, (Fin.castSucc_ne_last j).symm]
  · by_cases h : l = j
    · subst h; simp [flipBit, bsnoc_castSucc]
    · simp [flipBit, bsnoc_castSucc, h, Fin.castSucc_inj]

theorem bitVecDot_bsnoc {n : Nat} (x y : Fin n → Bool) (a b : Bool) :
    bitVecDot (bsnoc x a) (bsnoc y b) = xor (bitVecDot x y) (a && b) := by
  unfold bitVecDot
  simp only [finXor, bsnoc_castSucc, bsnoc_last]

/-- Concatenate `x : Fin m → Bool` and `y : Fin n → Bool` into `Fin (m + n) → Bool`. -/
def appendVec {m n : Nat} (x : Fin m → Bool) (y : Fin n → Bool) : Fin (m + n) → Bool :=
  fun k => if h : k.val < m then x ⟨k.val, h⟩ else y ⟨k.val - m, by omega⟩

/-- Left `m`-bit prefix of `z : Fin (m + n) → Bool`. -/
def splitLeft {m n : Nat} (z : Fin (m + n) → Bool) : Fin m → Bool :=
  fun i => z (Fin.castAdd n i)

/-- Right `n`-bit suffix of `z : Fin (m + n) → Bool`. -/
def splitRight {m n : Nat} (z : Fin (m + n) → Bool) : Fin n → Bool :=
  fun j => z (Fin.natAdd m j)

theorem splitLeft_appendVec {m n : Nat} (x : Fin m → Bool) (y : Fin n → Bool) :
    splitLeft (appendVec x y) = x := by
  funext i
  unfold splitLeft appendVec Fin.castAdd
  simp [i.isLt]

theorem splitRight_appendVec {m n : Nat} (x : Fin m → Bool) (y : Fin n → Bool) :
    splitRight (appendVec x y) = y := by
  funext j
  unfold splitRight appendVec Fin.natAdd
  dsimp only
  split
  · rename_i hlt; omega
  · congr 1; ext; dsimp only; omega

theorem appendVec_split {m n : Nat} (z : Fin (m + n) → Bool) :
    appendVec (splitLeft z) (splitRight z) = z := by
  funext k
  unfold appendVec splitLeft splitRight
  by_cases h : k.val < m
  · simp only [h, ↓reduceDIte]; rfl
  · simp only [h, ↓reduceDIte]; congr 1; ext; simp [Fin.natAdd]; omega

theorem appendVec_bsnoc {m n : Nat} (x : Fin m → Bool) (y : Fin n → Bool) (b : Bool) :
    bsnoc (appendVec x y) b =
      fun k : Fin (m + (n + 1)) =>
        appendVec x (bsnoc y b) ⟨k.val, by omega⟩ := by
  funext k
  unfold bsnoc appendVec
  by_cases hk1 : k.val < m + n
  · by_cases hkm : k.val < m
    · simp [hk1, hkm]
    · have hk2 : k.val - m < n := by omega
      simp [hk1, hkm, hk2]
  · have hnkm : ¬ (k.val < m) := by omega
    have hnk2 : ¬ (k.val - m < n) := by omega
    simp [hk1, hnkm, hnk2]

theorem bitVecDot_appendVec {m n : Nat} (u1 w1 : Fin m → Bool) (u2 w2 : Fin n → Bool) :
    bitVecDot (appendVec u1 u2) (appendVec w1 w2) =
      xor (bitVecDot u1 w1) (bitVecDot u2 w2) := by
  unfold bitVecDot
  induction n with
  | zero =>
      have h1 : (fun i : Fin (m + 0) => appendVec u1 u2 i && appendVec w1 w2 i) =
          (fun i : Fin m => u1 i && w1 i) := by
        funext i; unfold appendVec; simp
      rw [h1]; simp [finXor]
  | succ n ih =>
      conv => lhs; unfold finXor
      conv => rhs; rhs; unfold finXor
      have hlast : (appendVec u1 u2 (Fin.last (m + n)) && appendVec w1 w2 (Fin.last (m + n))) =
          (u2 (Fin.last n) && w2 (Fin.last n)) := by
        unfold appendVec
        have hn : ¬ ((Fin.last (m + n)).val < m) := by simp [Fin.val_last]
        simp only [hn, ↓reduceDIte]
        have heq : (⟨(Fin.last (m + n)).val - m, by simp [Fin.val_last]⟩ : Fin (n + 1)) =
            Fin.last n := by
          ext; simp [Fin.val_last]
        rw [heq]
      have hpref : (fun i : Fin (m + n) =>
            appendVec u1 u2 i.castSucc && appendVec w1 w2 i.castSucc) =
          (fun i : Fin (m + n) =>
            appendVec u1 (fun j : Fin n => u2 j.castSucc) i &&
            appendVec w1 (fun j : Fin n => w2 j.castSucc) i) := by
        funext i; unfold appendVec
        by_cases hi : i.val < m
        · simp only [Fin.val_castSucc, hi, ↓reduceDIte]
        · simp only [Fin.val_castSucc, hi, ↓reduceDIte]; rfl
      dsimp only
      change xor (finXor (fun i : Fin (m + n) =>
            appendVec u1 u2 i.castSucc && appendVec w1 w2 i.castSucc))
          (appendVec u1 u2 (Fin.last (m + n)) && appendVec w1 w2 (Fin.last (m + n))) = _
      rw [hlast, hpref, ih (fun j => u2 j.castSucc) (fun j => w2 j.castSucc)]
      cases finXor (fun i : Fin m => u1 i && w1 i) <;>
        cases finXor (fun j : Fin n => u2 j.castSucc && w2 j.castSucc) <;>
        cases u2 (Fin.last n) <;> cases w2 (Fin.last n) <;> rfl

/-- Integer sign `(-1)^b ∈ {+1, -1}` of a bit `b : Bool`. -/
def bsign (b : Bool) : Int := if b then -1 else 1

theorem bsign_not (b : Bool) : bsign (!b) = -bsign b := by
  cases b <;> rfl

theorem bsign_xor (a b : Bool) : bsign (xor a b) = bsign a * bsign b := by
  cases a <;> cases b <;> rfl

theorem bsign_mul_self (b : Bool) : bsign b * bsign b = 1 := by
  cases b <;> rfl

/-- Sign encoding `s ↦ +1` (for `0`) or `-1` (for `1`) on `Fin 2`. -/
def width2Sign (s : Fin 2) : Int :=
  if s.val = 0 then 1 else -1

/-- High bit (trace / parity coordinate) of a `Fin 4` state (`decide (2 ≤ s.val)`). -/
def state4Par (s : Fin 4) : Bool := decide (2 ≤ s.val)

/-! ### Polymorphic Hypercube Sum `cubeSum` & Phase Sum -/

/-- Sum over all `2^N` points of the cube, splitting on the last coordinate. -/
def cubeSum {R : Type} [Zero R] [Add R] : {N : Nat} → ((Fin N → Bool) → R) → R
  | 0, f => f (fun k => k.elim0)
  | _ + 1, f => cubeSum (fun x => f (bsnoc x false)) + cubeSum (fun x => f (bsnoc x true))

theorem cubeSum_congr {R : Type} [Zero R] [Add R] {N : Nat}
    {f g : (Fin N → Bool) → R} (h : ∀ x, f x = g x) :
    cubeSum f = cubeSum g := by
  rw [funext h]

section CubeSumRing

open CommRingOps

theorem cubeSum_zero_const {R : Type} [CommRingOps R] :
    {v : Nat} → cubeSum (fun _ : Fin v → Bool => (0 : R)) = 0
  | 0 => rfl
  | _ + 1 => by simp only [cubeSum]; rw [cubeSum_zero_const, add_zero]

theorem cubeSum_add {R : Type} [CommRingOps R] {N : Nat} (f g : (Fin N → Bool) → R) :
    cubeSum (fun x => f x + g x) = cubeSum f + cubeSum g := by
  induction N with
  | zero => rfl
  | succ N ih =>
      simp only [cubeSum]
      rw [ih, ih, add_add_add_comm]

theorem cubeSum_neg {R : Type} [CommRingOps R] {N : Nat} (f : (Fin N → Bool) → R) :
    cubeSum (fun x => -f x) = -cubeSum f := by
  induction N with
  | zero => rfl
  | succ N ih =>
      simp only [cubeSum]
      rw [ih, ih, neg_add_distrib]

theorem cubeSum_sub {R : Type} [CommRingOps R] {N : Nat} (f g : (Fin N → Bool) → R) :
    cubeSum (fun x => f x - g x) = cubeSum f - cubeSum g := by
  have h : (fun x => f x - g x) = (fun x => f x + -g x) := funext fun x => sub_eq_add_neg _ _
  rw [h, cubeSum_add, cubeSum_neg, sub_eq_add_neg]

theorem cubeSum_mul_left {R : Type} [CommRingOps R] {N : Nat} (c : R) (f : (Fin N → Bool) → R) :
    cubeSum (fun x => c * f x) = c * cubeSum f := by
  induction N with
  | zero => rfl
  | succ N ih =>
      simp only [cubeSum]
      rw [ih, ih, left_distrib]

theorem cubeSum_mul_right {R : Type} [CommRingOps R] :
    {v : Nat} → (f : (Fin v → Bool) → R) → (c : R) →
    cubeSum (fun x => f x * c) = cubeSum f * c
  | 0, _, _ => rfl
  | _ + 1, f, c => by
      simp only [cubeSum]
      rw [cubeSum_mul_right, cubeSum_mul_right, right_distrib]

/-- The cube sum is invariant under the coordinate-flip involution `x ↦ x ⊕ e_i`. -/
theorem cubeSum_flip {R : Type} [CommRingOps R] {N : Nat} (g : (Fin N → Bool) → R) (i : Fin N) :
    cubeSum (fun x => g (flipBit x i)) = cubeSum g := by
  induction N with
  | zero => exact i.elim0
  | succ N ih =>
      simp only [cubeSum]
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [flipBit_bsnoc_last, Bool.not_false, Bool.not_true]
        exact add_comm _ _
      · simp only [flipBit_bsnoc_castSucc]
        rw [ih (fun y => g (bsnoc y false)) j, ih (fun y => g (bsnoc y true)) j]

theorem cubeSum_comm {R : Type} [CommRingOps R] :
    {m n : Nat} → (F : (Fin m → Bool) → (Fin n → Bool) → R) →
    cubeSum (fun x => cubeSum (fun y => F x y)) =
      cubeSum (fun y => cubeSum (fun x => F x y))
  | 0, _, _ => rfl
  | _ + 1, _, F => by
      simp only [cubeSum]
      rw [cubeSum_comm (fun x y => F (bsnoc x false) y),
          cubeSum_comm (fun x y => F (bsnoc x true) y), ← cubeSum_add]

theorem cubeSum_finSum_comm {R : Type} [CommRingOps R] {m : Nat} :
    {n : Nat} → (F : (Fin n → Bool) → Fin m → R) →
    cubeSum (fun x => finSum (fun k => F x k)) = finSum (fun k => cubeSum (fun x => F x k))
  | 0, _ => rfl
  | _ + 1, F => by
      simp only [cubeSum]
      rw [cubeSum_finSum_comm (fun x k => F (bsnoc x false) k),
          cubeSum_finSum_comm (fun x k => F (bsnoc x true) k), ← finSum_add]

/-- `cubeSum` of a single delta `if y = x0 then c else 0` equals `c` over any `CommRingOps R`. -/
theorem cubeSum_single {R : Type} [CommRingOps R] :
    {v : Nat} → (x0 : Fin v → Bool) → (c : R) →
    cubeSum (fun y : Fin v → Bool => if y = x0 then c else 0) = c
  | 0, x0, c => by
      simp only [cubeSum]
      have heq : (fun k : Fin 0 => k.elim0) = x0 := funext (fun k => k.elim0)
      simp [heq]
  | v + 1, x0, c => by
      simp only [cubeSum]
      cases hx : x0 (Fin.last v)
      · have h1 : (fun y : Fin v → Bool => if bsnoc y false = x0 then c else 0) =
            (fun y => if y = (fun j => x0 j.castSucc) then c else 0) := by
          funext y
          by_cases hy : y = fun j => x0 j.castSucc
          · subst hy
            have hfull : bsnoc (fun j => x0 j.castSucc) false = x0 := by rw [← hx, bsnoc_eta]
            simp [hfull]
          · have hne : bsnoc y false ≠ x0 := fun h => hy (by
              funext j; have hj := congrFun h j.castSucc; rwa [bsnoc_castSucc] at hj)
            simp [hy, hne]
        have h2 : (fun y : Fin v → Bool => if bsnoc y true = x0 then c else 0) = (fun _ => 0) := by
          funext y
          have hne : bsnoc y true ≠ x0 := fun h => by
            have hl := congrFun h (Fin.last v); rw [bsnoc_last, hx] at hl; exact Bool.noConfusion hl
          simp [hne]
        rw [h1, h2, cubeSum_single, cubeSum_zero_const, add_zero]
      · have h1 : (fun y : Fin v → Bool => if bsnoc y false = x0 then c else 0) = (fun _ => 0) := by
          funext y
          have hne : bsnoc y false ≠ x0 := fun h => by
            have hl := congrFun h (Fin.last v); rw [bsnoc_last, hx] at hl; exact Bool.noConfusion hl
          simp [hne]
        have h2 : (fun y : Fin v → Bool => if bsnoc y true = x0 then c else 0) =
            (fun y => if y = (fun j => x0 j.castSucc) then c else 0) := by
          funext y
          by_cases hy : y = fun j => x0 j.castSucc
          · subst hy
            have hfull : bsnoc (fun j => x0 j.castSucc) true = x0 := by rw [← hx, bsnoc_eta]
            simp [hfull]
          · have hne : bsnoc y true ≠ x0 := fun h => hy (by
              funext j; have hj := congrFun h j.castSucc; rwa [bsnoc_castSucc] at hj)
            simp [hy, hne]
        rw [h1, h2, cubeSum_single, cubeSum_zero_const, zero_add]

/-- Constructive bijection invariance of `cubeSum` over any `CommRingOps R`. -/
theorem cubeSum_bijection {R : Type} [CommRingOps R] {v : Nat}
    (σ ρ : (Fin v → Bool) → (Fin v → Bool))
    (hleft : ∀ x, ρ (σ x) = x) (hright : ∀ y, σ (ρ y) = y)
    (g : (Fin v → Bool) → R) :
    cubeSum (fun x => g (σ x)) = cubeSum g := by
  have h1 : cubeSum (fun x => g (σ x)) =
      cubeSum (fun x => cubeSum (fun y => if y = σ x then g y else 0)) := by
    apply cubeSum_congr; intro x
    have hpt : (fun y : Fin v → Bool => if y = σ x then g y else 0) =
        (fun y : Fin v → Bool => if y = σ x then g (σ x) else 0) := by
      funext y
      by_cases hy : y = σ x
      · subst hy; rfl
      · simp only [hy, ↓reduceIte]
    rw [hpt, cubeSum_single]
  rw [h1, cubeSum_comm]
  apply cubeSum_congr; intro y
  have h2 : (fun x : Fin v → Bool => if y = σ x then g y else 0) =
      (fun x : Fin v → Bool => if x = ρ y then g y else 0) := by
    funext x
    by_cases hxy : x = ρ y
    · subst hxy
      simp only [hright y, ↓reduceIte]
    · have hne : y ≠ σ x := by
        intro heq; apply hxy
        rw [heq, hleft x]
      simp only [hxy, hne, ↓reduceIte]
  rw [h2, cubeSum_single]

/-- Constructive involution invariance of `cubeSum`. -/
theorem cubeSum_involution {R : Type} [CommRingOps R] {v : Nat}
    (σ : (Fin v → Bool) → (Fin v → Bool))
    (hinv : ∀ x, σ (σ x) = x)
    (g : (Fin v → Bool) → R) :
    cubeSum (fun x => g (σ x)) = cubeSum g :=
  cubeSum_bijection σ σ hinv hinv g

/-- Translation invariance of `cubeSum` under `x ↦ x ⊕ t`. -/
theorem cubeSum_vecXor_right {R : Type} [CommRingOps R] {v : Nat}
    (g : (Fin v → Bool) → R) (t : Fin v → Bool) :
    cubeSum (fun x => g (vecXor x t)) = cubeSum g :=
  cubeSum_involution (fun x => vecXor x t) (fun x => vecXor_cancel_right x t) g

private theorem finCases_bsnoc {N : Nat} (b c : Bool) (u : Fin N → Bool) :
    Fin.cases b (bsnoc u c) = bsnoc (Fin.cases b u) c := by
  funext k
  refine Fin.cases ?_ (fun j => ?_) k
  · simp only [Fin.cases_zero]
    simp [bsnoc]
  · simp only [Fin.cases_succ]
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [bsnoc_last]
      have hlast : (Fin.last N).succ = Fin.last (N + 1) := rfl
      rw [hlast, bsnoc_last]
    · rw [bsnoc_castSucc]
      have hcs : i.castSucc.succ = i.succ.castSucc := rfl
      rw [hcs, bsnoc_castSucc, Fin.cases_succ]

/-- Front-coordinate splitting of `cubeSum` via `Fin.cases`. -/
theorem cubeSum_cons {R : Type} [CommRingOps R] :
    {N : Nat} → (f : (Fin (N + 1) → Bool) → R) →
    cubeSum f = cubeSum (fun u => f (Fin.cases false u)) + cubeSum (fun u => f (Fin.cases true u))
  | 0, f => by
      have hb : ∀ b : Bool, bsnoc (fun k : Fin 0 => k.elim0) b =
          Fin.cases b (fun k : Fin 0 => k.elim0) := by
        intro b; funext i
        refine Fin.cases ?_ (fun j => j.elim0) i
        rfl
      show f (bsnoc _ false) + f (bsnoc _ true) =
        f (Fin.cases false (fun k => k.elim0)) + f (Fin.cases true (fun k => k.elim0))
      rw [hb false, hb true]
  | N + 1, f => by
      show cubeSum (fun x => f (bsnoc x false)) + cubeSum (fun x => f (bsnoc x true)) =
        (cubeSum (fun u => f (Fin.cases false (bsnoc u false))) +
          cubeSum (fun u => f (Fin.cases false (bsnoc u true)))) +
        (cubeSum (fun u => f (Fin.cases true (bsnoc u false))) +
          cubeSum (fun u => f (Fin.cases true (bsnoc u true))))
      rw [cubeSum_cons (fun x => f (bsnoc x false)),
          cubeSum_cons (fun x => f (bsnoc x true))]
      simp only [finCases_bsnoc]
      poly_ring_r

end CubeSumRing

theorem cubeSum_nonneg_ord {R : Type} [LinearOrderedCommRing R] :
    {n : Nat} → {h : (Fin n → Bool) → R} →
    (∀ z, LinearOrderedCommRing.le 0 (h z)) → LinearOrderedCommRing.le 0 (cubeSum h)
  | 0, _, hnn => hnn _
  | _ + 1, _, hnn => LinearOrderedCommRing.add_nonneg
      (cubeSum_nonneg_ord (fun z => hnn (bsnoc z false)))
      (cubeSum_nonneg_ord (fun z => hnn (bsnoc z true)))

theorem cubeSum_le_cubeSum_int : {v : Nat} → {f g : (Fin v → Bool) → Int} →
    (∀ x, f x ≤ g x) → cubeSum f ≤ cubeSum g
  | 0, _, _, h => h _
  | _ + 1, _, _, h => Int.add_le_add
      (cubeSum_le_cubeSum_int (fun x => h (bsnoc x false)))
      (cubeSum_le_cubeSum_int (fun x => h (bsnoc x true)))

/-- Exact integer phase sum `∑_{x ∈ F_2^v} (-1)^{P(x)}` of a Boolean function `P`. -/
def phaseSum {v : Nat} (P : (Fin v → Bool) → Bool) : Int :=
  cubeSum (fun x => bsign (P x))

/-- Exact support count `|p^{-1}(true)| = ∑_{x ∈ F_2^N} [p(x)]` of a Boolean predicate `p`. -/
def cubeCount {N : Nat} (p : (Fin N → Bool) → Bool) : Int :=
  cubeSum (fun x => if p x then 1 else 0)

theorem phaseSum_const_false :
    (v : Nat) → phaseSum (fun _ : Fin v → Bool => false) = (2 ^ v : Int)
  | 0 => rfl
  | v + 1 => by
      unfold phaseSum; simp only [cubeSum]
      change phaseSum (fun _ : Fin v → Bool => false) +
          phaseSum (fun _ : Fin v → Bool => false) = _
      rw [phaseSum_const_false v, Int.pow_succ]; omega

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

theorem intAbs_bsign (b : Bool) : intAbs (bsign b) = 1 := by
  cases b <;> rfl

theorem finSum_intAbs_le :
    {m : Nat} → (f : Fin m → Int) → intAbs (finSum f) ≤ finSum (fun i => intAbs (f i))
  | 0, _ => Int.le_refl 0
  | m + 1, f => by
      simp only [finSum]
      have htri := intAbs_add_le (finSum (fun i : Fin m => f i.castSucc)) (f (Fin.last m))
      have hih := finSum_intAbs_le (fun i : Fin m => f i.castSucc)
      omega

theorem intAbs_cubeSum_le :
    {v : Nat} → (f : (Fin v → Bool) → Int) → intAbs (cubeSum f) ≤ cubeSum (fun x => intAbs (f x))
  | 0, _ => Int.le_refl _
  | _ + 1, f => by
      simp only [cubeSum]
      have htri := intAbs_add_le
        (cubeSum (fun x => f (bsnoc x false))) (cubeSum (fun x => f (bsnoc x true)))
      have h0 := intAbs_cubeSum_le (fun x => f (bsnoc x false))
      have h1 := intAbs_cubeSum_le (fun x => f (bsnoc x true))
      omega

end PvPCore
