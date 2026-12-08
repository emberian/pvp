/-
  PvPCore/Dyadic.lean
  Exact Giles-Selinger dyadic ring Z[1/sqrt(2)]: representations, the quotient ring `DyadicQ`,
  the canonical form `reduce` (equality in `DyadicQ` is decided by `toQ`), smallest denominator
  exponents `sde`, the constructive real-embedding order, and orthogonality of Hadamard, CNOT,
  and Toffoli gates.
-/

import PvPCore.Tactics
import PvPCore.QuadraticOrder
import PvPCore.Gates

namespace PvPCore

/-- Exact element `(a + b * sqrt(2)) / 2^k` in the Giles-Selinger ring `Z[1/sqrt(2)]`. -/
structure Dyadic where
  a : Int
  b : Int
  k : Nat
  deriving Repr, DecidableEq

namespace Dyadic

/-- Scaling power `2^k` as an `Int`. -/
@[inline] def pow2Int (k : Nat) : Int :=
  ((2 ^ k : Nat) : Int)

theorem pow2Int_pos (k : Nat) : 0 < pow2Int k := by
  unfold pow2Int
  exact Int.natCast_pos.mpr (Nat.two_pow_pos k)

theorem pow2Int_ne_zero (k : Nat) : pow2Int k ≠ 0 :=
  Int.ne_of_gt (pow2Int_pos k)

theorem pow2Int_zero : pow2Int 0 = 1 := rfl

theorem pow2Int_add (m n : Nat) : pow2Int (m + n) = pow2Int m * pow2Int n := by
  unfold pow2Int
  rw [Nat.pow_add, Int.natCast_mul]

/-- Ring equivalence on `Dyadic`:
    `(a1 + b1 * sqrt(2)) / 2^k1 = (a2 + b2 * sqrt(2)) / 2^k2`
    iff `a1 * 2^k2 = a2 * 2^k1` and `b1 * 2^k2 = b2 * 2^k1`. -/
def equiv (x y : Dyadic) : Prop :=
  x.a * pow2Int y.k = y.a * pow2Int x.k ∧
  x.b * pow2Int y.k = y.b * pow2Int x.k

instance : DecidableRel equiv := fun x y => by
  unfold equiv
  infer_instance

theorem equiv_refl (x : Dyadic) : equiv x x :=
  ⟨rfl, rfl⟩

theorem equiv_symm {x y : Dyadic} (h : equiv x y) : equiv y x :=
  ⟨h.1.symm, h.2.symm⟩

/-- Transitivity of one cross-multiplied component, cancelling the nonzero middle scale `q`. -/
private theorem cross_trans {a b c p q r : Int} (hq : q ≠ 0)
    (h1 : a * q = b * p) (h2 : b * r = c * q) : a * r = c * p := by
  apply Int.eq_of_mul_eq_mul_right hq
  calc a * r * q = (a * q) * r := by poly_ring_r
    _ = (b * r) * p := by rw [h1]; poly_ring_r
    _ = c * p * q := by rw [h2]; poly_ring_r

theorem equiv_trans {x y z : Dyadic} (hxy : equiv x y) (hyz : equiv y z) : equiv x z :=
  ⟨cross_trans (pow2Int_ne_zero y.k) hxy.1 hyz.1, cross_trans (pow2Int_ne_zero y.k) hxy.2 hyz.2⟩

instance : Setoid Dyadic where
  r := equiv
  iseqv := ⟨equiv_refl, equiv_symm, equiv_trans⟩

instance : DecidableRel (α := Dyadic) (· ≈ ·) := fun x y =>
  inferInstanceAs (Decidable (equiv x y))

theorem equiv_iff (x y : Dyadic) : (x ≈ y) ↔ equiv x y := Iff.rfl

/-- `calc` chains for `equiv` and `≈`. -/
instance : Trans equiv equiv equiv := ⟨equiv_trans⟩
instance : @Trans Dyadic Dyadic Dyadic (· ≈ ·) (· ≈ ·) (· ≈ ·) := ⟨equiv_trans⟩

/-- Constants and embeddings. -/
def zero : Dyadic := ⟨0, 0, 0⟩
def one : Dyadic := ⟨1, 0, 0⟩
def ofInt (n : Int) : Dyadic := ⟨n, 0, 0⟩
def ofNat (n : Nat) : Dyadic := ⟨(n : Int), 0, 0⟩
def half : Dyadic := ⟨1, 0, 1⟩
def invSqrt2 : Dyadic := ⟨0, 1, 1⟩
def sqrt2 : Dyadic := ⟨0, 1, 0⟩

/-- Negation. -/
def neg (x : Dyadic) : Dyadic := ⟨-x.a, -x.b, x.k⟩

/-- Exponent-preserving addition using `max x.k y.k` to keep denominators compact. -/
def add (x y : Dyadic) : Dyadic :=
  if x.k ≤ y.k then
    let s := pow2Int (y.k - x.k)
    ⟨x.a * s + y.a, x.b * s + y.b, y.k⟩
  else
    let s := pow2Int (x.k - y.k)
    ⟨x.a + y.a * s, x.b + y.b * s, x.k⟩

/-- Subtraction. -/
def sub (x y : Dyadic) : Dyadic := add x (neg y)

/-- Multiplication: `(a1 + b1*sqrt(2))(a2 + b2*sqrt(2)) = (a1*a2 + 2*b1*b2) + (a1*b2 + b1*a2)*sqrt(2)`. -/
def mul (x y : Dyadic) : Dyadic :=
  ⟨x.a * y.a + 2 * x.b * y.b, x.a * y.b + x.b * y.a, x.k + y.k⟩

instance : Zero Dyadic := ⟨zero⟩
instance : One Dyadic := ⟨one⟩
instance : Add Dyadic := ⟨add⟩
instance : Sub Dyadic := ⟨sub⟩
instance : Neg Dyadic := ⟨neg⟩
instance : Mul Dyadic := ⟨mul⟩

/-- Helper dividing out common powers of `2` structurally on `k`. -/
def reduceLoop (a b : Int) : Nat → Dyadic
  | 0 => ⟨a, b, 0⟩
  | k + 1 =>
      if a % 2 = 0 ∧ b % 2 = 0 then
        reduceLoop (a / 2) (b / 2) k
      else
        ⟨a, b, k + 1⟩

/-- Canonical reduction dividing out common factors of `2` from `(a, b)` while `k > 0`. -/
def reduce (x : Dyadic) : Dyadic :=
  if x.a = 0 ∧ x.b = 0 then zero
  else reduceLoop x.a x.b x.k

theorem reduceLoop_equiv (a b : Int) (k : Nat) : reduceLoop a b k ≈ ⟨a, b, k⟩ := by
  induction k generalizing a b with
  | zero => exact equiv_refl _
  | succ k ih =>
      simp only [reduceLoop]
      split
      · rename_i heven
        refine equiv_trans (ih (a / 2) (b / 2)) ?_
        have hpow : pow2Int (k + 1) = pow2Int k * 2 := pow2Int_add k 1
        have ha : 2 * (a / 2) = a := by omega
        have hb : 2 * (b / 2) = b := by omega
        constructor <;> dsimp only <;> rw [hpow]
        · conv => rhs; rw [← ha]
          poly_ring_r
        · conv => rhs; rw [← hb]
          poly_ring_r
      · exact equiv_refl _

theorem reduce_equiv (x : Dyadic) : reduce x ≈ x := by
  unfold reduce
  split
  · rename_i h0
    rcases h0 with ⟨ha, hb⟩
    constructor <;> simp [zero, ha, hb]
  · exact reduceLoop_equiv x.a x.b x.k

/-- Smallest denominator exponent of `sqrt(2)` on a canonicalized `Dyadic`. -/
def sde (x : Dyadic) : Nat :=
  let r := reduce x
  if r.k = 0 then 0
  else if r.a % 2 = 0 then 2 * r.k - 1
  else 2 * r.k

/-- Cross-multiplied addition form: `add x y ≈ ⟨x.a * 2^y.k + y.a * 2^x.k, ..., x.k + y.k⟩`. -/
theorem add_spec (x y : Dyadic) :
    add x y ≈ ⟨x.a * pow2Int y.k + y.a * pow2Int x.k,
               x.b * pow2Int y.k + y.b * pow2Int x.k,
               x.k + y.k⟩ := by
  unfold add
  split
  · rename_i hle
    have hpow : pow2Int y.k = pow2Int x.k * pow2Int (y.k - x.k) := by
      rw [← pow2Int_add, Nat.add_sub_of_le hle]
    constructor <;> dsimp only <;> rw [pow2Int_add x.k y.k, hpow] <;> poly_ring_r
  · rename_i hgt
    have hpow : pow2Int x.k = pow2Int y.k * pow2Int (x.k - y.k) := by
      rw [← pow2Int_add, Nat.add_sub_of_le (Nat.le_of_not_ge hgt)]
    constructor <;> dsimp only <;> rw [pow2Int_add x.k y.k, hpow] <;> poly_ring_r

-- Congruence laws for ring operations modulo `equiv`

theorem neg_congr {x y : Dyadic} (h : x ≈ y) : neg x ≈ neg y := by
  constructor <;> dsimp [neg]
  · rw [Int.neg_mul, Int.neg_mul, h.1]
  · rw [Int.neg_mul, Int.neg_mul, h.2]

/-- Congruence of a cross-multiplied sum under component-wise cross-multiplied equalities. -/
private theorem add_cross {a1 a2 c1 c2 p1 p2 q1 q2 : Int}
    (h1 : a1 * p2 = a2 * p1) (h2 : c1 * q2 = c2 * q1) :
    (a1 * q1 + c1 * p1) * (p2 * q2) = (a2 * q2 + c2 * p2) * (p1 * q1) := by
  calc (a1 * q1 + c1 * p1) * (p2 * q2) = (a1 * p2) * (q1 * q2) + (c1 * q2) * (p1 * p2) := by
        poly_ring_r
    _ = (a2 * p1) * (q1 * q2) + (c2 * q1) * (p1 * p2) := by rw [h1, h2]
    _ = (a2 * q2 + c2 * p2) * (p1 * q1) := by poly_ring_r

theorem add_congr {x1 x2 y1 y2 : Dyadic} (hx : x1 ≈ x2) (hy : y1 ≈ y2) :
    add x1 y1 ≈ add x2 y2 := by
  refine equiv_trans (add_spec x1 y1) (equiv_trans ?_ (equiv_symm (add_spec x2 y2)))
  constructor <;> dsimp only <;> rw [pow2Int_add, pow2Int_add]
  · exact add_cross hx.1 hy.1
  · exact add_cross hx.2 hy.2

theorem sub_congr {x1 x2 y1 y2 : Dyadic} (hx : x1 ≈ x2) (hy : y1 ≈ y2) :
    sub x1 y1 ≈ sub x2 y2 :=
  add_congr hx (neg_congr hy)

theorem mul_congr {x1 x2 y1 y2 : Dyadic} (hx : x1 ≈ x2) (hy : y1 ≈ y2) :
    mul x1 y1 ≈ mul x2 y2 := by
  constructor <;> dsimp [mul] <;> rw [pow2Int_add, pow2Int_add]
  · calc (x1.a * y1.a + 2 * x1.b * y1.b) * (pow2Int x2.k * pow2Int y2.k)
          = (x1.a * pow2Int x2.k) * (y1.a * pow2Int y2.k)
            + 2 * (x1.b * pow2Int x2.k) * (y1.b * pow2Int y2.k) := by poly_ring_r
        _ = (x2.a * pow2Int x1.k) * (y2.a * pow2Int y1.k)
            + 2 * (x2.b * pow2Int x1.k) * (y2.b * pow2Int y1.k) := by
          rw [hx.1, hx.2, hy.1, hy.2]
        _ = (x2.a * y2.a + 2 * x2.b * y2.b) * (pow2Int x1.k * pow2Int y1.k) := by poly_ring_r
  · calc (x1.a * y1.b + x1.b * y1.a) * (pow2Int x2.k * pow2Int y2.k)
          = (x1.a * pow2Int x2.k) * (y1.b * pow2Int y2.k)
            + (x1.b * pow2Int x2.k) * (y1.a * pow2Int y2.k) := by poly_ring_r
        _ = (x2.a * pow2Int x1.k) * (y2.b * pow2Int y1.k)
            + (x2.b * pow2Int x1.k) * (y2.a * pow2Int y1.k) := by
          rw [hx.1, hx.2, hy.1, hy.2]
        _ = (x2.a * y2.b + x2.b * y2.a) * (pow2Int x1.k * pow2Int y1.k) := by poly_ring_r

-- Commutative ring axioms modulo `equiv`

theorem add_comm (x y : Dyadic) : add x y ≈ add y x := by
  refine equiv_trans (add_spec x y) (equiv_trans ?_ (equiv_symm (add_spec y x)))
  constructor <;> dsimp only <;> rw [pow2Int_add, pow2Int_add] <;> poly_ring_r

theorem add_assoc (x y z : Dyadic) : add (add x y) z ≈ add x (add y z) := by
  have hL := equiv_trans (add_congr (add_spec x y) (equiv_refl z)) (add_spec _ z)
  have hR := equiv_trans (add_congr (equiv_refl x) (add_spec y z)) (add_spec x _)
  refine equiv_trans hL (equiv_trans ?_ (equiv_symm hR))
  constructor <;> dsimp only <;> simp only [pow2Int_add] <;> poly_ring_r

theorem zero_add (x : Dyadic) : add zero x ≈ x := by
  refine equiv_trans (add_spec zero x) ?_
  constructor <;> dsimp [zero] <;> simp [pow2Int_zero]

theorem add_zero (x : Dyadic) : add x zero ≈ x :=
  equiv_trans (add_comm x zero) (zero_add x)

theorem add_neg (x : Dyadic) : add x (neg x) ≈ zero := by
  refine equiv_trans (add_spec x (neg x)) ?_
  constructor <;> dsimp [neg, zero] <;> simp [pow2Int_zero] <;> poly_ring_r

theorem neg_add (x : Dyadic) : add (neg x) x ≈ zero :=
  equiv_trans (add_comm (neg x) x) (add_neg x)

theorem mul_comm (x y : Dyadic) : mul x y ≈ mul y x := by
  constructor <;> dsimp [mul] <;> rw [pow2Int_add, pow2Int_add] <;> poly_ring_r

theorem mul_assoc (x y z : Dyadic) : mul (mul x y) z ≈ mul x (mul y z) := by
  constructor <;> dsimp [mul] <;> simp only [pow2Int_add] <;> poly_ring_r

theorem one_mul (x : Dyadic) : mul one x ≈ x := by
  constructor <;> dsimp [mul, one] <;> simp

theorem mul_one (x : Dyadic) : mul x one ≈ x :=
  equiv_trans (mul_comm x one) (one_mul x)

theorem zero_mul (x : Dyadic) : mul zero x ≈ zero := by
  constructor <;> dsimp [mul, zero] <;> simp [pow2Int_zero]

theorem mul_zero (x : Dyadic) : mul x zero ≈ zero :=
  equiv_trans (mul_comm x zero) (zero_mul x)

theorem left_distrib (x y z : Dyadic) :
    mul x (add y z) ≈ add (mul x y) (mul x z) := by
  have hL := mul_congr (equiv_refl x) (add_spec y z)
  have hR := add_spec (mul x y) (mul x z)
  refine equiv_trans hL (equiv_trans ?_ (equiv_symm hR))
  constructor <;> dsimp [mul] <;> simp only [pow2Int_add] <;> poly_ring_r

theorem right_distrib (x y z : Dyadic) :
    mul (add x y) z ≈ add (mul x z) (mul y z) := by
  refine equiv_trans (mul_comm (add x y) z) ?_
  refine equiv_trans (left_distrib z x y) ?_
  exact add_congr (mul_comm z x) (mul_comm z y)

-- Fundamental Giles-Selinger identities

theorem invSqrt2_sq : mul invSqrt2 invSqrt2 ≈ half := by
  decide

theorem two_mul_half : mul (ofInt 2) half ≈ one := by
  decide

theorem invSqrt2_sq_mul_two : mul (ofInt 2) (mul invSqrt2 invSqrt2) ≈ one := by
  decide

theorem sqrt2_sq : mul sqrt2 sqrt2 ≈ ofInt 2 := by
  decide

theorem sqrt2_mul_invSqrt2 : mul sqrt2 invSqrt2 ≈ one := by
  decide

-- Exact embedding lemmas for `ofInt` and `ofNat`

theorem ofInt_add (m n : Int) : add (ofInt m) (ofInt n) = ofInt (m + n) := by
  simp [add, ofInt, pow2Int]

theorem ofInt_mul (m n : Int) : mul (ofInt m) (ofInt n) = ofInt (m * n) := by
  simp [mul, ofInt]

theorem ofInt_neg (m : Int) : neg (ofInt m) = ofInt (-m) := by
  simp [neg, ofInt]

theorem ofInt_sub (m n : Int) : sub (ofInt m) (ofInt n) = ofInt (m - n) := by
  simp [sub, add, neg, ofInt, pow2Int, Int.sub_eq_add_neg]

theorem ofNat_zero : ofNat 0 = zero := rfl
theorem ofNat_one : ofNat 1 = one := rfl

theorem ofNat_add (m n : Nat) : add (ofNat m) (ofNat n) = ofNat (m + n) := by
  simp [add, ofNat, pow2Int]

theorem ofNat_mul (m n : Nat) : mul (ofNat m) (ofNat n) = ofNat (m * n) := by
  simp [mul, ofNat]

theorem equiv_ofInt_iff (m n : Int) : (ofInt m ≈ ofInt n) ↔ m = n := by
  simp [equiv_iff, equiv, ofInt, pow2Int]

theorem equiv_ofNat_iff (m n : Nat) : (ofNat m ≈ ofNat n) ↔ m = n := by
  simp [equiv_iff, equiv, ofNat, pow2Int, Int.ofNat_inj]

theorem equiv_ofNat_half_false (m : Nat) : ¬ (ofNat m ≈ half) := by
  intro h
  have h1 := h.1
  dsimp [ofNat, half, pow2Int] at h1
  omega

theorem sub_of_equiv_zero {x y : Dyadic} (h : sub x y ≈ zero) : x ≈ y := by
  have h1 : add (sub x y) y ≈ add zero y := add_congr h (equiv_refl y)
  have h2 : add (sub x y) y ≈ x := by
    unfold sub
    refine equiv_trans (add_assoc x (neg y) y) ?_
    refine equiv_trans (add_congr (equiv_refl x) (neg_add y)) ?_
    exact add_zero x
  exact equiv_trans (equiv_symm h2) (equiv_trans h1 (zero_add y))

end Dyadic

/-- Entrywise equivalence on `Dyadic` matrices. -/
def MatEquiv {m n : Nat} (A B : Mat m n Dyadic) : Prop :=
  ∀ i : Fin m, ∀ j : Fin n, A i j ≈ B i j

instance {m n : Nat} (A B : Mat m n Dyadic) : Decidable (MatEquiv A B) := by
  unfold MatEquiv
  infer_instance

theorem MatEquiv.refl {m n : Nat} (A : Mat m n Dyadic) : MatEquiv A A :=
  fun i j => Dyadic.equiv_refl (A i j)

theorem MatEquiv.symm {m n : Nat} {A B : Mat m n Dyadic} (h : MatEquiv A B) : MatEquiv B A :=
  fun i j => Dyadic.equiv_symm (h i j)

theorem MatEquiv.trans {m n : Nat} {A B C : Mat m n Dyadic}
    (h1 : MatEquiv A B) (h2 : MatEquiv B C) : MatEquiv A C :=
  fun i j => Dyadic.equiv_trans (h1 i j) (h2 i j)

/-- `calc` chains for `MatEquiv`. -/
instance {m n : Nat} : Trans (@MatEquiv m n) (@MatEquiv m n) (@MatEquiv m n) := ⟨MatEquiv.trans⟩

/-! ### Matrix Algebra Lemmas over `Nat` and `Dyadic` -/

-- Matrix algebra lemmas over `Nat`

theorem matMul_assoc_nat {a b c d : Nat}
    (A : Mat a b Nat) (B : Mat b c Nat) (C : Mat c d Nat) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  simp only [matMul]
  calc finSum (fun l : Fin c => finSum (fun k : Fin b => A i k * B k l) * C l j)
      = finSum (fun l : Fin c => finSum (fun k : Fin b => (A i k * B k l) * C l j)) := by
          apply finSum_nat_congr; intro l
          rw [← finSum_nat_mul_right]
    _ = finSum (fun k : Fin b => finSum (fun l : Fin c => (A i k * B k l) * C l j)) := by
          exact finSum_nat_comm _
    _ = finSum (fun k : Fin b => finSum (fun l : Fin c => A i k * (B k l * C l j))) := by
          apply finSum_nat_congr; intro k
          apply finSum_nat_congr; intro l
          exact Nat.mul_assoc _ _ _
    _ = finSum (fun k : Fin b => A i k * finSum (fun l : Fin c => B k l * C l j)) := by
          apply finSum_nat_congr; intro k
          rw [finSum_nat_mul_left]

theorem matMul_id_left_nat {m n : Nat} (A : Mat m n Nat) :
    matMul (matId m) A = A := by
  funext i j
  simp only [matMul, matId]
  have h : (fun l : Fin m => (if i = l then 1 else 0) * A l j) =
      (fun l : Fin m => if i = l then A i j else 0) := by
    funext l
    by_cases hil : i = l
    · subst hil; simp
    · simp [hil]
  rw [h]
  exact finSum_nat_single_right i (A i j)

theorem matMul_id_right_nat {m n : Nat} (A : Mat m n Nat) :
    matMul A (matId n) = A := by
  funext i j
  simp only [matMul, matId]
  have h : (fun l : Fin n => A i l * (if l = j then 1 else 0)) =
      (fun l : Fin n => if l = j then A i j else 0) := by
    funext l
    by_cases hlj : l = j
    · subst hlj; simp
    · simp [hlj]
  rw [h]
  exact finSum_nat_single j (A i j)

theorem matMul_zero_left_nat {m k n : Nat} (B : Mat k n Nat) :
    matMul (matZero m k) B = matZero m n := by
  funext i j
  simp only [matMul, matZero, Nat.zero_mul]
  exact finSum_nat_zero

theorem matMul_zero_right_nat {m k n : Nat} (A : Mat m k Nat) :
    matMul A (matZero k n) = matZero m n := by
  funext i j
  simp only [matMul, matZero, Nat.mul_zero]
  exact finSum_nat_zero

theorem matMul_add_left_nat {m k n : Nat}
    (A : Mat m k Nat) (B C : Mat k n Nat) :
    matMul A (matAdd B C) = matAdd (matMul A B) (matMul A C) := by
  funext i j
  simp only [matMul, matAdd, Nat.mul_add]
  exact finSum_nat_add _ _

theorem matMul_add_right_nat {m k n : Nat}
    (A B : Mat m k Nat) (C : Mat k n Nat) :
    matMul (matAdd A B) C = matAdd (matMul A C) (matMul B C) := by
  funext i j
  simp only [matMul, matAdd, Nat.add_mul]
  exact finSum_nat_add _ _

theorem transpose_matAdd_nat {m n : Nat} (A B : Mat m n Nat) :
    transpose (matAdd A B) = matAdd (transpose A) (transpose B) := rfl

theorem transpose_matMul_nat {m k n : Nat} (A : Mat m k Nat) (B : Mat k n Nat) :
    transpose (matMul A B) = matMul (transpose B) (transpose A) := by
  funext i j
  simp only [transpose, matMul]
  apply finSum_nat_congr
  intro l
  exact Nat.mul_comm _ _

theorem matPow_succ_left_nat {n : Nat} (A : Mat n n Nat) (k : Nat) :
    matPow A (k + 1) = matMul A (matPow A k) := by
  induction k with
  | zero =>
      simp only [matPow]
      rw [matMul_id_left_nat, matMul_id_right_nat]
  | succ k ih =>
      change matMul (matPow A (k + 1)) A = matMul A (matMul (matPow A k) A)
      rw [ih, matMul_assoc_nat]

theorem transpose_matPow_nat {n : Nat} (A : Mat n n Nat) (k : Nat) :
    transpose (matPow A k) = matPow (transpose A) k := by
  induction k with
  | zero =>
      exact transpose_matId
  | succ k ih =>
      calc transpose (matPow A (k + 1))
          = transpose (matMul (matPow A k) A) := rfl
        _ = matMul (transpose A) (transpose (matPow A k)) := transpose_matMul_nat _ _
        _ = matMul (transpose A) (matPow (transpose A) k) := by rw [ih]
        _ = matPow (transpose A) (k + 1) := (matPow_succ_left_nat (transpose A) k).symm

-- `finSum` lemmas over `Dyadic`

theorem finSum_dyadic_congr {n : Nat} {f g : Fin n → Dyadic} (h : ∀ i, f i ≈ g i) :
    finSum f ≈ finSum g := by
  induction n with
  | zero => exact Dyadic.equiv_refl _
  | succ n ih =>
      exact Dyadic.add_congr (ih (fun i => h i.castSucc)) (h (Fin.last n))

theorem finSum_dyadic_zero {n : Nat} : finSum (fun _ : Fin n => Dyadic.zero) ≈ Dyadic.zero := by
  induction n with
  | zero => exact Dyadic.equiv_refl _
  | succ n ih =>
      exact Dyadic.equiv_trans (Dyadic.add_congr ih (Dyadic.equiv_refl _)) (Dyadic.add_zero _)

theorem finSum_dyadic_ofNat {n : Nat} (f : Fin n → Nat) :
    finSum (fun i => Dyadic.ofNat (f i)) = Dyadic.ofNat (finSum f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [finSum]
      rw [ih (fun i => f i.castSucc)]
      exact Dyadic.ofNat_add _ _

theorem finSum_dyadic_ofInt {n : Nat} (f : Fin n → Int) :
    finSum (fun i => Dyadic.ofInt (f i)) = Dyadic.ofInt (finSum f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [finSum]
      rw [ih (fun i => f i.castSucc)]
      exact Dyadic.ofInt_add _ _

theorem finSum_dyadic_single {n : Nat} (k : Fin n) (v : Dyadic) :
    finSum (fun i : Fin n => if i = k then v else Dyadic.zero) ≈ v := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
      simp only [finSum]
      refine Fin.lastCases ?_ ?_ k
      · have hzero : finSum (fun i : Fin n => if i.castSucc = Fin.last n then v else Dyadic.zero) ≈
            Dyadic.zero := by
          have : (fun i : Fin n => if i.castSucc = Fin.last n then v else Dyadic.zero) =
              (fun _ => Dyadic.zero) := by
            funext i
            have hne := Fin.castSucc_ne_last i
            simp [hne]
          rw [this]
          exact finSum_dyadic_zero
        simp only [↓reduceIte]
        exact Dyadic.equiv_trans (Dyadic.add_congr hzero (Dyadic.equiv_refl v)) (Dyadic.zero_add v)
      · intro j
        have hne : Fin.last n ≠ j.castSucc := (Fin.castSucc_ne_last j).symm
        simp only [hne, ↓reduceIte]
        have hcongr : (fun i : Fin n => if i.castSucc = j.castSucc then v else Dyadic.zero) =
            (fun i : Fin n => if i = j then v else Dyadic.zero) := by
          funext i
          simp [Fin.castSucc_inj]
        rw [hcongr]
        exact Dyadic.equiv_trans (Dyadic.add_congr (ih j) (Dyadic.equiv_refl _)) (Dyadic.add_zero v)

/-! ### Standard Orthogonal Quantum and Reversible Gate Laws over `Dyadic` -/

-- Machine-checked orthogonality and algebraic closure theorems

theorem hadamard2_symm : transpose (symHadamard2Mat Dyadic.invSqrt2) = (symHadamard2Mat Dyadic.invSqrt2) := by
  funext i j
  revert i j
  decide

theorem hadamard2_orthogonal :
    MatEquiv (matMul (transpose (symHadamard2Mat Dyadic.invSqrt2)) (symHadamard2Mat Dyadic.invSqrt2)) (matId 2) := by
  decide

theorem hadamard2_sq :
    MatEquiv (matMul (symHadamard2Mat Dyadic.invSqrt2) (symHadamard2Mat Dyadic.invSqrt2)) (matId 2) := by
  decide

theorem pauliX2_orthogonal :
    matMul (transpose (pauliXMat : Mat 2 2 Dyadic)) pauliXMat = matId 2 := by
  funext i j
  revert i j
  decide

theorem pauliZ2_orthogonal :
    matMul (transpose (pauliZMat : Mat 2 2 Dyadic)) pauliZMat = matId 2 := by
  funext i j
  revert i j
  decide

theorem cnot4_orthogonal :
    matMul (transpose (cnot4Mat : Mat 4 4 Dyadic)) cnot4Mat = matId 4 := by
  funext i j
  revert i j
  decide

theorem toffoli8_orthogonal :
    matMul (transpose (toffoli8Mat : Mat 8 8 Dyadic)) toffoli8Mat = matId 8 := by
  funext i j
  revert i j
  decide

theorem toffoli8_involutive :
    matMul (toffoli8Mat : Mat 8 8 Dyadic) toffoli8Mat = matId 8 := by
  funext i j
  revert i j
  decide

/-- Mixed-parity closure: `(I_2 + H)(I_2 - H) ≈ 0` evaluates directly in `Dyadic` with zero parity crash. -/
theorem mixed_parity_sum_closed :
    MatEquiv (matMul (matAdd (matId 2) (symHadamard2Mat Dyadic.invSqrt2)) (matSub (matId 2) (symHadamard2Mat Dyadic.invSqrt2))) (matZero 2 2) := by
  decide

/-! ### The Quotient Ring `DyadicQ = Z[1/sqrt(2)]` -/

/-- `Z[1/sqrt(2)]` as the quotient of `Dyadic` representations by `≈`; here ring identities are
    genuine equalities, so every `CommRingOps` theorem applies to Hadamard-containing circuits. -/
abbrev DyadicQ : Type := Quotient (inferInstance : Setoid Dyadic)

namespace DyadicQ

/-- The class of a representation. -/
def mk (x : Dyadic) : DyadicQ := Quotient.mk _ x

theorem mk_eq_mk_iff (x y : Dyadic) : mk x = mk y ↔ x ≈ y :=
  ⟨Quotient.exact, Quotient.sound⟩

theorem ind {p : DyadicQ → Prop} (h : ∀ x, p (mk x)) (q : DyadicQ) : p q :=
  Quotient.ind h q

instance : DecidableEq DyadicQ := fun p q =>
  Quotient.recOnSubsingleton₂ p q (fun x y =>
    if h : x ≈ y then isTrue (Quotient.sound h) else isFalse (fun e => h (Quotient.exact e)))

instance : Zero DyadicQ := ⟨mk Dyadic.zero⟩
instance : One DyadicQ := ⟨mk Dyadic.one⟩
/-- Lift a congruent binary `Dyadic` operation to the quotient. -/
def lift₂ (f : Dyadic → Dyadic → Dyadic)
    (hf : ∀ a1 b1 a2 b2 : Dyadic, a1 ≈ a2 → b1 ≈ b2 → f a1 b1 ≈ f a2 b2) :
    DyadicQ → DyadicQ → DyadicQ :=
  Quotient.lift₂ (fun x y => mk (f x y)) (fun a1 b1 a2 b2 ha hb => Quotient.sound (hf a1 b1 a2 b2 ha hb))

instance : Add DyadicQ := ⟨lift₂ Dyadic.add (fun _ _ _ _ ha hb => Dyadic.add_congr ha hb)⟩
instance : Neg DyadicQ :=
  ⟨Quotient.lift (fun x => mk (Dyadic.neg x)) (fun _ _ h => Quotient.sound (Dyadic.neg_congr h))⟩
instance : Sub DyadicQ := ⟨lift₂ Dyadic.sub (fun _ _ _ _ ha hb => Dyadic.sub_congr ha hb)⟩
instance : Mul DyadicQ := ⟨lift₂ Dyadic.mul (fun _ _ _ _ ha hb => Dyadic.mul_congr ha hb)⟩

theorem mk_zero : mk Dyadic.zero = 0 := rfl
theorem mk_one : mk Dyadic.one = 1 := rfl
theorem mk_add (x y : Dyadic) : mk (Dyadic.add x y) = mk x + mk y := rfl
theorem mk_neg (x : Dyadic) : mk (Dyadic.neg x) = -mk x := rfl
theorem mk_sub (x y : Dyadic) : mk (Dyadic.sub x y) = mk x - mk y := rfl
theorem mk_mul (x y : Dyadic) : mk (Dyadic.mul x y) = mk x * mk y := rfl
theorem mk_add' (x y : Dyadic) : mk (x + y) = mk x + mk y := rfl
theorem mk_neg' (x : Dyadic) : mk (-x) = -mk x := rfl
theorem mk_sub' (x y : Dyadic) : mk (x - y) = mk x - mk y := rfl
theorem mk_mul' (x y : Dyadic) : mk (x * y) = mk x * mk y := rfl

instance : CommRingOps DyadicQ where
  add_comm := by
    intro p q; induction p using ind; induction q using ind
    exact Quotient.sound (Dyadic.add_comm _ _)
  add_assoc := by
    intro p q r; induction p using ind; induction q using ind; induction r using ind
    exact Quotient.sound (Dyadic.add_assoc _ _ _)
  zero_add := by
    intro p; induction p using ind
    exact Quotient.sound (Dyadic.zero_add _)
  add_neg := by
    intro p; induction p using ind
    exact Quotient.sound (Dyadic.add_neg _)
  sub_eq_add_neg := by
    intro p q; induction p using ind; induction q using ind
    rfl
  mul_comm := by
    intro p q; induction p using ind; induction q using ind
    exact Quotient.sound (Dyadic.mul_comm _ _)
  mul_assoc := by
    intro p q r; induction p using ind; induction q using ind; induction r using ind
    exact Quotient.sound (Dyadic.mul_assoc _ _ _)
  one_mul := by
    intro p; induction p using ind
    exact Quotient.sound (Dyadic.one_mul _)
  left_distrib := by
    intro p q r; induction p using ind; induction q using ind; induction r using ind
    exact Quotient.sound (Dyadic.left_distrib _ _ _)

/-- Entrywise image of a `Dyadic` matrix in `DyadicQ`. -/
def matMk {m n : Nat} (A : Mat m n Dyadic) : Mat m n DyadicQ := fun i j => mk (A i j)

theorem matMk_eq_iff {m n : Nat} (A B : Mat m n Dyadic) : matMk A = matMk B ↔ MatEquiv A B := by
  constructor
  · intro h i j
    exact (mk_eq_mk_iff _ _).mp (congrFun (congrFun h i) j)
  · intro h
    funext i j
    exact (mk_eq_mk_iff _ _).mpr (h i j)

theorem finSum_mk {n : Nat} (f : Fin n → Dyadic) : mk (finSum f) = finSum (fun i => mk (f i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      show mk (Dyadic.add (finSum _) _) = _
      rw [mk_add, ih]
      rfl

theorem matMk_matMul {m k n : Nat} (A : Mat m k Dyadic) (B : Mat k n Dyadic) :
    matMk (matMul A B) = matMul (matMk A) (matMk B) := by
  funext i j
  exact finSum_mk _

theorem matMk_matId {n : Nat} : matMk (matId n : Mat n n Dyadic) = matId n := by
  funext i j
  simp only [matMk, matId]
  split <;> rfl

theorem matMk_transpose {m n : Nat} (A : Mat m n Dyadic) :
    matMk (transpose A) = transpose (matMk A) := rfl

end DyadicQ

/-! ### `Dyadic` Matrix Algebra Modulo `MatEquiv` (transported from `DyadicQ`) -/

theorem matMul_dyadic_congr {m k n : Nat} {A1 A2 : Mat m k Dyadic} {B1 B2 : Mat k n Dyadic}
    (hA : MatEquiv A1 A2) (hB : MatEquiv B1 B2) :
    MatEquiv (matMul A1 B1) (matMul A2 B2) := by
  intro i j
  exact finSum_dyadic_congr (fun l => Dyadic.mul_congr (hA i l) (hB l j))

theorem transpose_dyadic_congr {m n : Nat} {A1 A2 : Mat m n Dyadic} (hA : MatEquiv A1 A2) :
    MatEquiv (transpose A1) (transpose A2) :=
  fun i j => hA j i

theorem matMul_id_left_dyadic {m n : Nat} (M : Mat m n Dyadic) :
    MatEquiv (matMul (matId m) M) M := by
  rw [← DyadicQ.matMk_eq_iff, DyadicQ.matMk_matMul, DyadicQ.matMk_matId, matMul_id_left]

theorem matMul_id_right_dyadic {m n : Nat} (M : Mat m n Dyadic) :
    MatEquiv (matMul M (matId n)) M := by
  rw [← DyadicQ.matMk_eq_iff, DyadicQ.matMk_matMul, DyadicQ.matMk_matId, matMul_id_right]

theorem matMul_assoc_dyadic {a b c d : Nat}
    (A : Mat a b Dyadic) (B : Mat b c Dyadic) (C : Mat c d Dyadic) :
    MatEquiv (matMul (matMul A B) C) (matMul A (matMul B C)) := by
  rw [← DyadicQ.matMk_eq_iff, DyadicQ.matMk_matMul, DyadicQ.matMk_matMul, DyadicQ.matMk_matMul,
    DyadicQ.matMk_matMul, matMul_assoc]

/-- Prove `x ≈ y` for `Dyadic` terms built from ring operations by passing to the quotient
    ring `DyadicQ` and normalizing there with `poly_ring_r`. -/
macro "dyadic_ring" : tactic => `(tactic| (
  apply (DyadicQ.mk_eq_mk_iff _ _).mp
  simp only [DyadicQ.mk_add, DyadicQ.mk_sub, DyadicQ.mk_neg, DyadicQ.mk_mul, DyadicQ.mk_zero,
    DyadicQ.mk_one, DyadicQ.mk_add', DyadicQ.mk_sub', DyadicQ.mk_neg', DyadicQ.mk_mul']
  poly_ring_r))

/-! ### Canonical Forms, the `toQ` Certificate, and Smallest Denominator Exponents -/

namespace Dyadic

/-! ### Powers of two -/

theorem pow2Int_succ (k : Nat) : pow2Int (k + 1) = pow2Int k * 2 := pow2Int_add k 1

theorem pow2Int_dvd_pow2Int {j k : Nat} (h : j ≤ k) : pow2Int j ∣ pow2Int k :=
  ⟨pow2Int (k - j), by rw [← pow2Int_add, Nat.add_sub_of_le h]⟩

/-- For odd `u`, `2^k ∣ 2^m * u` holds exactly when `k ≤ m`. -/
theorem pow2Int_dvd_pow2Int_mul_odd_iff {k m : Nat} {u : Int} (hu : u % 2 ≠ 0) :
    pow2Int k ∣ pow2Int m * u ↔ k ≤ m := by
  constructor
  · intro h
    refine Nat.le_of_not_gt fun hlt => hu ?_
    obtain ⟨c, hc⟩ := Int.dvd_trans (pow2Int_dvd_pow2Int (Nat.succ_le_of_lt hlt)) h
    rw [pow2Int_succ, Int.mul_assoc] at hc
    rw [Int.eq_of_mul_eq_mul_left (pow2Int_ne_zero m) hc]
    exact Int.mul_emod_right 2 c
  · intro h
    exact Int.dvd_trans (pow2Int_dvd_pow2Int h) (Int.dvd_mul_right _ u)

/-! ### Reduced representations -/

/-- A representation is reduced when its exponent is `0` or `a` and `b` are not both even.
    `zero = ⟨0, 0, 0⟩` is the only reduced representation of `0`. -/
def IsReduced (r : Dyadic) : Prop :=
  r.k = 0 ∨ ¬(r.a % 2 = 0 ∧ r.b % 2 = 0)

theorem reduceLoop_isReduced (a b : Int) (k : Nat) : IsReduced (reduceLoop a b k) := by
  induction k generalizing a b with
  | zero => exact Or.inl rfl
  | succ k ih =>
      simp only [reduceLoop]
      split
      · exact ih _ _
      · rename_i h
        exact Or.inr h

theorem reduce_isReduced (x : Dyadic) : IsReduced (reduce x) := by
  unfold reduce
  split
  · exact Or.inl rfl
  · exact reduceLoop_isReduced _ _ _

/-- If `r ≈ s` and `r` has the smaller exponent, then both integer parts of `s` are even. -/
private theorem even_of_equiv_of_lt {r s : Dyadic} (h : r ≈ s) (hlt : r.k < s.k) :
    s.a % 2 = 0 ∧ s.b % 2 = 0 := by
  have hpow : pow2Int s.k = pow2Int r.k * (pow2Int (s.k - (r.k + 1)) * 2) := by
    rw [← pow2Int_succ, ← pow2Int_add]
    congr 1
    omega
  have key : ∀ {u v : Int}, u * pow2Int s.k = v * pow2Int r.k → v % 2 = 0 := by
    intro u v huv
    rw [hpow] at huv
    have : v = u * pow2Int (s.k - (r.k + 1)) * 2 := by
      apply Int.eq_of_mul_eq_mul_right (pow2Int_ne_zero r.k)
      rw [← huv]
      poly_ring_r
    rw [this]
    exact Int.mul_emod_left _ 2
  exact ⟨key h.1, key h.2⟩

/-- Two equivalent reduced representations are equal. -/
theorem eq_of_equiv_of_isReduced {r s : Dyadic} (hr : IsReduced r) (hs : IsReduced s)
    (h : r ≈ s) : r = s := by
  have hk : r.k = s.k := by
    rcases Nat.lt_trichotomy r.k s.k with hlt | heq | hgt
    · rcases hs with hs0 | hsodd
      · exact absurd hlt (hs0 ▸ Nat.not_lt_zero _)
      · exact absurd (even_of_equiv_of_lt h hlt) hsodd
    · exact heq
    · rcases hr with hr0 | hrodd
      · exact absurd hgt (hr0 ▸ Nat.not_lt_zero _)
      · exact absurd (even_of_equiv_of_lt (equiv_symm h) hgt) hrodd
  obtain ⟨ra, rb, rk⟩ := r
  obtain ⟨sa, sb, sk⟩ := s
  obtain ⟨ha, hb⟩ := h
  dsimp only at hk ha hb
  subst hk
  rw [Int.eq_of_mul_eq_mul_right (pow2Int_ne_zero rk) ha,
    Int.eq_of_mul_eq_mul_right (pow2Int_ne_zero rk) hb]

/-- `reduce` is a canonical form for `≈`. -/
theorem equiv_iff_reduce_eq {x y : Dyadic} : x ≈ y ↔ reduce x = reduce y := by
  constructor
  · intro h
    exact eq_of_equiv_of_isReduced (reduce_isReduced x) (reduce_isReduced y)
      (equiv_trans (reduce_equiv x) (equiv_trans h (equiv_symm (reduce_equiv y))))
  · intro h
    have hx := equiv_symm (reduce_equiv x)
    rw [h] at hx
    exact equiv_trans hx (reduce_equiv y)

theorem reduce_eq_self_of_isReduced {r : Dyadic} (hr : IsReduced r) : reduce r = r :=
  eq_of_equiv_of_isReduced (reduce_isReduced r) hr (reduce_equiv r)

theorem reduce_reduce (x : Dyadic) : reduce (reduce x) = reduce x :=
  reduce_eq_self_of_isReduced (reduce_isReduced x)

/-- Computable certificate for `≈`: the integer triple `(a, b, k)` of the reduced form. -/
def toQ (x : Dyadic) : Int × Int × Nat :=
  let r := reduce x
  (r.a, r.b, r.k)

theorem toQ_eq_iff {x y : Dyadic} : toQ x = toQ y ↔ x ≈ y := by
  rw [equiv_iff_reduce_eq]
  unfold toQ
  generalize reduce x = r
  generalize reduce y = s
  obtain ⟨ra, rb, rk⟩ := r
  obtain ⟨sa, sb, sk⟩ := s
  constructor
  · intro h
    cases h
    rfl
  · intro h
    cases h
    rfl

/-! ### Smallest denominator exponent -/

/-- `sqrt(2)^n` in closed form: `2^m` for `n = 2m` and `2^m * sqrt(2)` for `n = 2m + 1`. -/
def sqrt2Pow (n : Nat) : Dyadic :=
  if n % 2 = 0 then ⟨pow2Int (n / 2), 0, 0⟩ else ⟨0, pow2Int (n / 2), 0⟩

theorem sqrt2Pow_zero : sqrt2Pow 0 = one := rfl

theorem sqrt2Pow_succ (n : Nat) : sqrt2Pow (n + 1) ≈ mul sqrt2 (sqrt2Pow n) := by
  unfold sqrt2Pow
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · have h1 : (n + 1) % 2 ≠ 0 := by omega
    have h2 : (n + 1) / 2 = n / 2 := by omega
    simp only [h, h1, h2, ↓reduceIte]
    constructor <;> dsimp [mul, sqrt2] <;> poly_ring_r
  · have h1 : (n + 1) % 2 = 0 := by omega
    have h2 : (n + 1) / 2 = n / 2 + 1 := by omega
    simp only [h, h1, h2, Nat.one_ne_zero, ↓reduceIte, pow2Int_succ]
    constructor <;> dsimp [mul, sqrt2] <;> poly_ring_r

/-- Membership in `Z[sqrt(2)]`: equivalent to a representation with exponent `0`. -/
def IsIntegral (x : Dyadic) : Prop :=
  ∃ a b : Int, x ≈ ⟨a, b, 0⟩

theorem isIntegral_iff_dvd {x : Dyadic} :
    IsIntegral x ↔ pow2Int x.k ∣ x.a ∧ pow2Int x.k ∣ x.b := by
  constructor
  · rintro ⟨a, b, ha, hb⟩
    rw [pow2Int_zero, Int.mul_one] at ha hb
    exact ⟨⟨a, by rw [ha, Int.mul_comm]⟩, ⟨b, by rw [hb, Int.mul_comm]⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨a, b, ?_, ?_⟩ <;> dsimp only <;> rw [pow2Int_zero, Int.mul_one, Int.mul_comm]
    · exact ha
    · exact hb

instance (x : Dyadic) : Decidable (IsIntegral x) :=
  decidable_of_iff _ isIntegral_iff_dvd.symm

theorem IsIntegral.congr {x y : Dyadic} (h : x ≈ y) (hx : IsIntegral x) : IsIntegral y := by
  obtain ⟨a, b, hab⟩ := hx
  exact ⟨a, b, equiv_trans (equiv_symm h) hab⟩

/-- `sde` on a reduced representation. -/
private theorem sde_eq_of_reduce {x r : Dyadic} (h : reduce x = r) :
    sde x = if r.k = 0 then 0 else if r.a % 2 = 0 then 2 * r.k - 1 else 2 * r.k := by
  unfold sde
  rw [h]

/-- Core of `sde_spec` on a reduced representation. -/
private theorem isIntegral_sqrt2Pow_mul_iff {r : Dyadic} (hr : IsReduced r) (n : Nat) :
    IsIntegral (mul (sqrt2Pow n) r) ↔
      (if r.k = 0 then 0 else if r.a % 2 = 0 then 2 * r.k - 1 else 2 * r.k) ≤ n := by
  obtain ⟨a, b, k⟩ := r
  rw [isIntegral_iff_dvd]
  unfold sqrt2Pow
  obtain ⟨m, rfl | rfl⟩ : ∃ m, n = 2 * m ∨ n = 2 * m + 1 := ⟨n / 2, by omega⟩
  · have h1 : 2 * m % 2 = 0 := by omega
    have h2 : 2 * m / 2 = m := by omega
    simp only [h1, h2, ↓reduceIte, mul, Nat.zero_add, Int.mul_zero, Int.zero_mul, Int.add_zero]
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      simp only [↓reduceIte, Nat.zero_le, iff_true, pow2Int_zero]
      exact ⟨Int.one_dvd _, Int.one_dvd _⟩
    · have hk0 : k ≠ 0 := Nat.pos_iff_ne_zero.mp hk
      have hodd : ¬(a % 2 = 0 ∧ b % 2 = 0) := hr.resolve_left hk0
      simp only [hk0, ↓reduceIte]
      have hgoal : (pow2Int k ∣ pow2Int m * a ∧ pow2Int k ∣ pow2Int m * b) ↔ k ≤ m := by
        by_cases ha : a % 2 = 0
        · have hb : b % 2 ≠ 0 := fun hb => hodd ⟨ha, hb⟩
          rw [pow2Int_dvd_pow2Int_mul_odd_iff hb]
          exact ⟨fun h => h.2, fun h =>
            ⟨Int.dvd_trans (pow2Int_dvd_pow2Int h) (Int.dvd_mul_right _ a), h⟩⟩
        · rw [pow2Int_dvd_pow2Int_mul_odd_iff ha]
          exact ⟨fun h => h.1, fun h =>
            ⟨h, Int.dvd_trans (pow2Int_dvd_pow2Int h) (Int.dvd_mul_right _ b)⟩⟩
      rw [hgoal]
      split <;> (constructor <;> intro <;> omega)
  · have h1 : (2 * m + 1) % 2 ≠ 0 := by omega
    have h2 : (2 * m + 1) / 2 = m := by omega
    simp only [h1, h2, ↓reduceIte, mul, Nat.zero_add, Int.zero_mul, Int.zero_add]
    have h2b : 2 * pow2Int m * b = pow2Int (m + 1) * b := by
      rw [pow2Int_succ]; poly_ring_r
    rw [h2b]
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      simp only [↓reduceIte, Nat.zero_le, iff_true, pow2Int_zero]
      exact ⟨Int.one_dvd _, Int.one_dvd _⟩
    · have hk0 : k ≠ 0 := Nat.pos_iff_ne_zero.mp hk
      have hodd : ¬(a % 2 = 0 ∧ b % 2 = 0) := hr.resolve_left hk0
      simp only [hk0, ↓reduceIte]
      by_cases ha : a % 2 = 0
      · have hb : b % 2 ≠ 0 := fun hb => hodd ⟨ha, hb⟩
        have ha' : pow2Int m * a = pow2Int (m + 1) * (a / 2) := by
          rw [pow2Int_succ]
          conv => lhs; rw [← Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero ha)]
          poly_ring_r
        rw [ha', pow2Int_dvd_pow2Int_mul_odd_iff hb]
        simp only [ha, ↓reduceIte]
        constructor
        · intro h; omega
        · intro h
          have h' : k ≤ m + 1 := by omega
          exact ⟨h', Int.dvd_trans (pow2Int_dvd_pow2Int h') (Int.dvd_mul_right _ _)⟩
      · rw [pow2Int_dvd_pow2Int_mul_odd_iff ha]
        simp only [ha, ↓reduceIte]
        constructor
        · intro h; omega
        · intro h
          have h' : k ≤ m := by omega
          exact ⟨Int.dvd_trans (pow2Int_dvd_pow2Int (Nat.le_succ_of_le h'))
            (Int.dvd_mul_right _ _), h'⟩

/-- `sde x` is the smallest denominator exponent of `x` with respect to `sqrt(2)`:
    `sqrt(2)^n * x ∈ Z[sqrt(2)]` exactly when `sde x ≤ n`. -/
theorem sde_spec (x : Dyadic) (n : Nat) : IsIntegral (mul (sqrt2Pow n) x) ↔ sde x ≤ n := by
  have hx : mul (sqrt2Pow n) x ≈ mul (sqrt2Pow n) (reduce x) :=
    mul_congr (equiv_refl _) (equiv_symm (reduce_equiv x))
  rw [sde_eq_of_reduce rfl, ← isIntegral_sqrt2Pow_mul_iff (reduce_isReduced x) n]
  exact ⟨IsIntegral.congr hx, IsIntegral.congr (equiv_symm hx)⟩

theorem isIntegral_sqrt2Pow_sde_mul (x : Dyadic) : IsIntegral (mul (sqrt2Pow (sde x)) x) :=
  (sde_spec x (sde x)).mpr (Nat.le_refl _)

theorem sde_congr {x y : Dyadic} (h : x ≈ y) : sde x = sde y := by
  unfold sde
  rw [equiv_iff_reduce_eq.mp h]

theorem sde_zero_of_k_zero {x : Dyadic} (hk : x.k = 0) : sde x = 0 := by
  rw [sde_eq_of_reduce (reduce_eq_self_of_isReduced (Or.inl hk))]
  simp only [hk, ↓reduceIte]

/-- `sde x = 0` exactly when `x ∈ Z[sqrt(2)]`. -/
theorem sde_eq_zero_iff_isIntegral (x : Dyadic) : sde x = 0 ↔ IsIntegral x := by
  have h := sde_spec x 0
  rw [sqrt2Pow_zero, Nat.le_zero] at h
  rw [← h]
  exact ⟨IsIntegral.congr (one_mul x), IsIntegral.congr (equiv_symm (one_mul x))⟩

end Dyadic

namespace DyadicQ

/-- The canonical-form certificate lifted to the quotient. -/
def toQ : DyadicQ → Int × Int × Nat :=
  Quotient.lift Dyadic.toQ (fun _ _ h => Dyadic.toQ_eq_iff.mpr h)

theorem toQ_mk (x : Dyadic) : toQ (mk x) = Dyadic.toQ x := rfl

/-- Equality in `DyadicQ` is decided by the computable canonical form. -/
theorem mk_eq_mk_iff_toQ (x y : Dyadic) : mk x = mk y ↔ Dyadic.toQ x = Dyadic.toQ y := by
  rw [mk_eq_mk_iff, Dyadic.toQ_eq_iff]

theorem toQ_injective {p q : DyadicQ} (h : toQ p = toQ q) : p = q := by
  induction p using ind
  induction q using ind
  exact (mk_eq_mk_iff_toQ _ _).mpr h

/-- Exact `1/2` in `DyadicQ`. -/
def half : DyadicQ := mk Dyadic.half

/-- Exact `1/sqrt(2)` in `DyadicQ`. -/
def invSqrt2 : DyadicQ := mk Dyadic.invSqrt2

/-- Exact `sqrt(2)` in `DyadicQ`. -/
def sqrt2 : DyadicQ := mk Dyadic.sqrt2

instance : Pow DyadicQ Nat := ⟨npow⟩

theorem pow_zero (x : DyadicQ) : x ^ 0 = 1 := rfl
theorem pow_succ (x : DyadicQ) (k : Nat) : x ^ (k + 1) = (x ^ k) * x := rfl

theorem half_add_half : half + half = 1 :=
  Quotient.sound (by decide : Dyadic.add Dyadic.half Dyadic.half ≈ Dyadic.one)

theorem two_mul_half : (CommRingOps.intCast 2 : DyadicQ) * half = 1 :=
  Quotient.sound Dyadic.two_mul_half

theorem sqrt2_mul_invSqrt2 : sqrt2 * invSqrt2 = 1 :=
  Quotient.sound Dyadic.sqrt2_mul_invSqrt2

theorem sqrt2_sq : sqrt2 * sqrt2 = CommRingOps.intCast 2 :=
  Quotient.sound Dyadic.sqrt2_sq

theorem sqrt2_sq_eq_one_add_one : sqrt2 * sqrt2 = 1 + 1 :=
  Quotient.sound (by decide : Dyadic.mul Dyadic.sqrt2 Dyadic.sqrt2 ≈ Dyadic.add Dyadic.one Dyadic.one)

theorem invSqrt2_sq : invSqrt2 * invSqrt2 = half :=
  Quotient.sound Dyadic.invSqrt2_sq

theorem invSqrt2_sq_mul_two : (invSqrt2 * invSqrt2) * CommRingOps.intCast 2 = 1 :=
  Quotient.sound (by decide :
    Dyadic.mul (Dyadic.mul Dyadic.invSqrt2 Dyadic.invSqrt2) (Dyadic.ofInt 2) ≈ Dyadic.one)

theorem two_mul_invSqrt2_eq_sqrt2 : CommRingOps.intCast 2 * invSqrt2 = sqrt2 :=
  Quotient.sound (by decide : Dyadic.mul (Dyadic.ofInt 2) Dyadic.invSqrt2 ≈ Dyadic.sqrt2)

theorem sqrt2_mul_half : sqrt2 * half = invSqrt2 :=
  Quotient.sound (by decide : Dyadic.mul Dyadic.sqrt2 Dyadic.half ≈ Dyadic.invSqrt2)

theorem invSqrt2_npow_sq (n : Nat) : npow invSqrt2 n * npow invSqrt2 n = npow half n := by
  rw [← npow_mul_distrib, invSqrt2_sq]

theorem sqrt2_pow_mul_invSqrt2_pow (k : Nat) : (sqrt2 ^ k) * (invSqrt2 ^ k) = 1 := by
  induction k with
  | zero => exact CommRingOps.one_mul 1
  | succ k ih =>
      change ((sqrt2 ^ k) * sqrt2) * ((invSqrt2 ^ k) * invSqrt2) = 1
      calc ((sqrt2 ^ k) * sqrt2) * ((invSqrt2 ^ k) * invSqrt2)
          = ((sqrt2 ^ k) * (invSqrt2 ^ k)) * (sqrt2 * invSqrt2) := by poly_ring_r
        _ = 1 := by rw [ih, sqrt2_mul_invSqrt2, CommRingOps.one_mul]

theorem sqrt2_pow_sq (k : Nat) :
    (sqrt2 ^ k) * (sqrt2 ^ k) = CommRingOps.intCast ((2 ^ k : Nat) : Int) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [pow_succ, Nat.pow_succ, Int.natCast_mul, CommRingOps.intCast_mul]
      have h2 : (CommRingOps.intCast ((2 : Nat) : Int) : DyadicQ) = CommRingOps.intCast 2 := rfl
      rw [h2, ← sqrt2_sq, ← ih]; poly_ring_r

theorem one_ne_zero : (1 : DyadicQ) ≠ 0 := by
  intro h
  exact absurd ((mk_eq_mk_iff _ _).mp h) (by decide)

theorem intCast_injective {a b : Int}
    (hab : (CommRingOps.intCast a : DyadicQ) = CommRingOps.intCast b) : a = b := by
  have hn : ∀ m : Nat, (CommRingOps.natCast m : DyadicQ) = mk (Dyadic.ofNat m) := fun m => by
    induction m with
    | zero => rfl
    | succ m ihm =>
        rw [CommRingOps.natCast_succ, ihm, ← mk_one, ← Dyadic.ofNat_one,
          ← mk_add, Dyadic.ofNat_add]
  have hmk : ∀ z : Int, (CommRingOps.intCast z : DyadicQ) = mk (Dyadic.ofInt z) := fun z =>
    match z with
    | Int.ofNat m => hn m
    | Int.negSucc m => by
        show -(CommRingOps.natCast (m + 1) : DyadicQ) = mk (Dyadic.ofInt (Int.negSucc m))
        rw [hn (m + 1), ← mk_neg]
        rfl
  rw [hmk a, hmk b, mk_eq_mk_iff, Dyadic.equiv_ofInt_iff] at hab
  exact hab

theorem two_pow_mul_half_pow (L : Nat) :
    (CommRingOps.intCast ((2 ^ L : Nat) : Int) : DyadicQ) * npow half L = 1 := by
  induction L with
  | zero =>
      change (CommRingOps.intCast 1 : DyadicQ) * 1 = 1
      rw [CommRingOps.intCast_one, CommRingOps.one_mul]
  | succ k ih =>
      rw [Nat.pow_succ, Int.natCast_mul, CommRingOps.intCast_mul]
      have hnp : npow half (k + 1) = npow half k * half := rfl
      rw [hnp]
      calc (CommRingOps.intCast ((2 ^ k : Nat) : Int) : DyadicQ) *
              CommRingOps.intCast ((2 : Nat) : Int) * (npow half k * half)
          = ((CommRingOps.intCast ((2 ^ k : Nat) : Int) : DyadicQ) * npow half k) *
              ((CommRingOps.intCast 2 : DyadicQ) * half) := by
                rw [CommRingOps.mul_assoc,
                    CommRingOps.mul_left_comm _ (npow half k) half,
                    ← CommRingOps.mul_assoc]
                rfl
        _ = 1 := by rw [ih, two_mul_half, CommRingOps.one_mul]

end DyadicQ

/-! ### Irrationality of `sqrt(2)` and the Real-Embedding Order -/

/-- Mod-8 square residue classification for integers. -/
theorem int_sq_mod8_cases (u : Int) :
    (u % 2 = 0 ∧ (u * u) % 4 = 0 ∧ ((u * u) % 8 = 0 ∨ (u * u) % 8 = 4)) ∨
    (u % 2 = 1 ∧ (u * u) % 8 = 1) := by
  have h2 : u % 2 = (u % 8) % 2 := (Int.emod_emod_of_dvd u (by decide : (2 : Int) ∣ 8)).symm
  have h4 : (u * u) % 4 = (((u % 8) * (u % 8)) % 8) % 4 := by
    rw [← Int.mul_emod u u 8]
    exact (Int.emod_emod_of_dvd (u * u) (by decide : (4 : Int) ∣ 8)).symm
  have h8 : (u * u) % 8 = ((u % 8) * (u % 8)) % 8 := Int.mul_emod u u 8
  have h0 : 0 ≤ u % 8 := Int.emod_nonneg u (by decide)
  have hlt : u % 8 < 8 := Int.emod_lt_of_pos u (by decide)
  rw [h2, h4, h8]
  generalize u % 8 = r at h0 hlt
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Irrationality of `sqrt(2)`: `u^2 = 2 v^2` in `Int` has only the trivial solution `(0, 0)`. -/
theorem int_sq_eq_two_mul_sq_zero : ∀ (n : Nat) (u v : Int),
    u.natAbs ≤ n → u * u = 2 * (v * v) → u = 0 ∧ v = 0
  | 0, u, v, hu, h => by
      have hu0 : u = 0 := Int.natAbs_eq_zero.mp (Nat.le_zero.mp hu)
      subst hu0
      have hv2 : v * v = 0 := by omega
      exact ⟨rfl, (Int.mul_eq_zero.mp hv2).elim id id⟩
  | n + 1, u, v, hu, h => by
      rcases Decidable.em (u = 0) with rfl | hune
      · have hv2 : v * v = 0 := by omega
        exact ⟨rfl, (Int.mul_eq_zero.mp hv2).elim id id⟩
      · have huev : u % 2 = 0 := by
          rcases int_sq_mod8_cases u with ⟨hev, _, _⟩ | ⟨_, hodd⟩
          · exact hev
          · have : (u * u) % 2 = 0 := by rw [h, Int.mul_emod_right]
            have h2 : (u * u) % 2 = ((u * u) % 8) % 2 :=
              (Int.emod_emod_of_dvd (u * u) (by decide : (2 : Int) ∣ 8)).symm
            omega
        have hu2 : u = 2 * (u / 2) := (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero huev)).symm
        let u' := u / 2
        have hv_eq : v * v = 2 * (u' * u') := by
          have h4 : 4 * (u' * u') = 2 * (v * v) := by
            calc 4 * (u' * u') = (2 * u') * (2 * u') := by poly_ring_r
              _ = u * u := by rw [← hu2]
              _ = 2 * (v * v) := h
          omega
        have hvev : v % 2 = 0 := by
          rcases int_sq_mod8_cases v with ⟨hev, _, _⟩ | ⟨_, hodd⟩
          · exact hev
          · have : (v * v) % 2 = 0 := by rw [hv_eq, Int.mul_emod_right]
            have h2 : (v * v) % 2 = ((v * v) % 8) % 2 :=
              (Int.emod_emod_of_dvd (v * v) (by decide : (2 : Int) ∣ 8)).symm
            omega
        have hv2 : v = 2 * (v / 2) := (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hvev)).symm
        let v' := v / 2
        have hu'_eq : u' * u' = 2 * (v' * v') := by
          have h4 : 4 * (v' * v') = 2 * (u' * u') := by
            calc 4 * (v' * v') = (2 * v') * (2 * v') := by poly_ring_r
              _ = v * v := by rw [← hv2]
              _ = 2 * (u' * u') := hv_eq
          omega
        have hlt : u'.natAbs ≤ n := by
          have : u.natAbs = 2 * u'.natAbs := by
            rw [hu2, Int.natAbs_mul]; rfl
          have hpos : 0 < u.natAbs := Int.natAbs_pos.mpr hune
          omega
        obtain ⟨hu'0, hv'0⟩ := int_sq_eq_two_mul_sq_zero n u' v' hlt hu'_eq
        exact ⟨by omega, by omega⟩

theorem int_sq_eq_two_sq {u v : Int} (h : u * u = 2 * (v * v)) : u = 0 ∧ v = 0 :=
  int_sq_eq_two_mul_sq_zero u.natAbs u v (Nat.le_refl _) h


namespace Dyadic

/-- Exact real positivity predicate `(a + b * sqrt(2)) / 2^k > 0`. -/
def isPos (x : Dyadic) : Prop :=
  quadPos 2 x.a x.b

instance (x : Dyadic) : Decidable (isPos x) := by
  unfold isPos; infer_instance

theorem isPos_congr {x y : Dyadic} (h : x ≈ y) : isPos x ↔ isPos y := by
  unfold isPos
  have hp1 : 0 < pow2Int y.k := pow2Int_pos y.k
  have hp2 : 0 < pow2Int x.k := pow2Int_pos x.k
  have ha : pow2Int y.k * x.a = pow2Int x.k * y.a := by
    rw [Int.mul_comm, h.1, Int.mul_comm]
  have hb : pow2Int y.k * x.b = pow2Int x.k * y.b := by
    rw [Int.mul_comm, h.2, Int.mul_comm]
  calc
    quadPos 2 x.a x.b ↔ quadPos 2 (pow2Int y.k * x.a) (pow2Int y.k * x.b) :=
      (quadPos_scale_pos (d := 2) (by decide) hp1).symm
    _ ↔ quadPos 2 (pow2Int x.k * y.a) (pow2Int x.k * y.b) := by rw [ha, hb]
    _ ↔ quadPos 2 y.a y.b := quadPos_scale_pos (d := 2) (by decide) hp2

theorem isPos_add {x y : Dyadic} (hx : isPos x) (hy : isPos y) : isPos (add x y) := by
  rw [isPos_congr (add_spec x y)]
  unfold isPos
  dsimp only
  have hp1 : 0 < pow2Int y.k := pow2Int_pos y.k
  have hp2 : 0 < pow2Int x.k := pow2Int_pos x.k
  have hx' : quadPos 2 (x.a * pow2Int y.k) (x.b * pow2Int y.k) := by
    rw [Int.mul_comm x.a, Int.mul_comm x.b]
    exact (quadPos_scale_pos (d := 2) (by decide) hp1).mpr hx
  have hy' : quadPos 2 (y.a * pow2Int x.k) (y.b * pow2Int x.k) := by
    rw [Int.mul_comm y.a, Int.mul_comm y.b]
    exact (quadPos_scale_pos (d := 2) (by decide) hp2).mpr hy
  exact quadPos_add (by decide) hx' hy'

theorem isPos_mul {x y : Dyadic} (hx : isPos x) (hy : isPos y) : isPos (mul x y) :=
  quadPos_mul (by decide) hx hy

theorem isPos_trichotomy (x : Dyadic) : isPos x ∨ (x ≈ zero) ∨ isPos (neg x) := by
  rcases quadPos_trichotomy (d := 2) (u := x.a) (v := x.b) (by decide)
    (fun _ _ h => int_sq_eq_two_sq h) with hp | hzero | hn
  · exact Or.inl hp
  · right; left
    have hab : x.a = 0 ∧ x.b = 0 := hzero
    constructor <;> simp [zero, hab.1, hab.2]
  · exact Or.inr (Or.inr hn)

end Dyadic

namespace DyadicQ

/-- Real positivity lifted to `DyadicQ`. -/
def isPos : DyadicQ → Prop :=
  Quotient.lift Dyadic.isPos (fun _ _ h => propext (Dyadic.isPos_congr h))

instance (p : DyadicQ) : Decidable (isPos p) :=
  Quotient.recOnSubsingleton p (fun x => inferInstanceAs (Decidable (Dyadic.isPos x)))

instance : LT DyadicQ := ⟨fun p q => isPos (q - p)⟩

instance (p q : DyadicQ) : Decidable (p < q) :=
  inferInstanceAs (Decidable (isPos (q - p)))

/-- `DyadicQ = Z[1/sqrt(2)]` with its exact real-embedding order is a `LinearOrderedCommRing`. -/
instance instLinearOrderedCommRing : LinearOrderedCommRing DyadicQ where
  zero_lt_one := by decide
  lt_irrefl p := by
    induction p using ind with
    | h x =>
        change ¬ Dyadic.isPos (Dyadic.add x (Dyadic.neg x))
        rw [Dyadic.isPos_congr (Dyadic.add_neg x)]
        decide
  lt_trans {a b c} hab hbc := by
    induction a using ind with
    | h xa =>
      induction b using ind with
      | h xb =>
        induction c using ind with
        | h xc =>
            change Dyadic.isPos (Dyadic.sub xb xa) at hab
            change Dyadic.isPos (Dyadic.sub xc xb) at hbc
            change Dyadic.isPos (Dyadic.sub xc xa)
            have hsum := Dyadic.isPos_add hab hbc
            have heq : Dyadic.add (Dyadic.sub xb xa) (Dyadic.sub xc xb) ≈ Dyadic.sub xc xa := by
              dyadic_ring
            exact (Dyadic.isPos_congr heq).mp hsum
  lt_trichotomy a b := by
    induction a using ind with
    | h xa =>
      induction b using ind with
      | h xb =>
          rcases Dyadic.isPos_trichotomy (Dyadic.sub xb xa) with hp | h0 | hn
          · exact Or.inl hp
          · right; left
            exact (mk_eq_mk_iff _ _).mpr (Dyadic.equiv_symm (Dyadic.sub_of_equiv_zero h0))
          · right; right
            change Dyadic.isPos (Dyadic.sub xa xb)
            have heq : Dyadic.neg (Dyadic.sub xb xa) ≈ Dyadic.sub xa xb := by dyadic_ring
            exact (Dyadic.isPos_congr heq).mp hn
  add_lt_add_left {a b} hab c := by
    induction a using ind with
    | h xa =>
      induction b using ind with
      | h xb =>
        induction c using ind with
        | h xc =>
            change Dyadic.isPos (Dyadic.sub xb xa) at hab
            change Dyadic.isPos (Dyadic.sub (Dyadic.add xc xb) (Dyadic.add xc xa))
            have heq : Dyadic.sub (Dyadic.add xc xb) (Dyadic.add xc xa) ≈ Dyadic.sub xb xa := by
              dyadic_ring
            exact (Dyadic.isPos_congr heq).mpr hab
  mul_pos {a b} ha hb := by
    induction a using ind with
    | h xa =>
      induction b using ind with
      | h xb =>
          change Dyadic.isPos (Dyadic.sub xa Dyadic.zero) at ha
          change Dyadic.isPos (Dyadic.sub xb Dyadic.zero) at hb
          change Dyadic.isPos (Dyadic.sub (Dyadic.mul xa xb) Dyadic.zero)
          have ha0 : Dyadic.sub xa Dyadic.zero ≈ xa := by dyadic_ring
          have hb0 : Dyadic.sub xb Dyadic.zero ≈ xb := by dyadic_ring
          have hab0 : Dyadic.sub (Dyadic.mul xa xb) Dyadic.zero ≈ Dyadic.mul xa xb := by dyadic_ring
          exact (Dyadic.isPos_congr hab0).mpr
            (Dyadic.isPos_mul ((Dyadic.isPos_congr ha0).mp ha) ((Dyadic.isPos_congr hb0).mp hb))

theorem half_pos : (0 : DyadicQ) < half := by decide

end DyadicQ

end PvPCore
