/-
  PvPCore/Dyadic.lean
  Exact Giles-Selinger dyadic ring Z[1/sqrt(2)], finite matrix primitives,
  and machine-checked orthogonality of Hadamard, CNOT, and Toffoli gates.
-/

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

private theorem int_mul_cancel_right {p q r : Int} (hr : r ≠ 0) (h : p * r = q * r) : p = q :=
  Int.eq_of_mul_eq_mul_right hr h

theorem equiv_trans {x y z : Dyadic} (hxy : equiv x y) (hyz : equiv y z) : equiv x z := by
  constructor
  · have h1 : x.a * pow2Int z.k * pow2Int y.k = z.a * pow2Int x.k * pow2Int y.k := by
      have ha1 := hxy.1; have ha2 := hyz.1; grind
    exact int_mul_cancel_right (pow2Int_ne_zero y.k) h1
  · have h2 : x.b * pow2Int z.k * pow2Int y.k = z.b * pow2Int x.k * pow2Int y.k := by
      have hb1 := hxy.2; have hb2 := hyz.2; grind
    exact int_mul_cancel_right (pow2Int_ne_zero y.k) h2

instance : Setoid Dyadic where
  r := equiv
  iseqv := ⟨equiv_refl, equiv_symm, equiv_trans⟩

instance : DecidableRel (α := Dyadic) (· ≈ ·) := fun x y =>
  inferInstanceAs (Decidable (equiv x y))

theorem equiv_iff (x y : Dyadic) : (x ≈ y) ↔ equiv x y := Iff.rfl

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
        have hpow : pow2Int (k + 1) = pow2Int k * 2 := by
          rw [pow2Int_add]; rfl
        have ha : 2 * (a / 2) = a := by omega
        have hb : 2 * (b / 2) = b := by omega
        constructor <;> dsimp only <;> rw [hpow]
        · grind
        · grind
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
    have hsplit : y.k = x.k + (y.k - x.k) := (Nat.add_sub_of_le hle).symm
    have hpow : pow2Int y.k = pow2Int x.k * pow2Int (y.k - x.k) := by
      conv => lhs; rw [hsplit]
      exact pow2Int_add x.k (y.k - x.k)
    have hpow2 : pow2Int (x.k + y.k) = pow2Int x.k * pow2Int y.k := pow2Int_add x.k y.k
    constructor <;> dsimp only <;> rw [hpow2]
    · rw [Int.add_mul, Int.add_mul]
      congr 1
      · rw [hpow]; grind
      · grind
    · rw [Int.add_mul, Int.add_mul]
      congr 1
      · rw [hpow]; grind
      · grind
  · rename_i hgt
    have hle : y.k ≤ x.k := Nat.le_of_not_ge hgt
    have hsplit : x.k = y.k + (x.k - y.k) := (Nat.add_sub_of_le hle).symm
    have hpow : pow2Int x.k = pow2Int y.k * pow2Int (x.k - y.k) := by
      conv => lhs; rw [hsplit]
      exact pow2Int_add y.k (x.k - y.k)
    have hpow2 : pow2Int (x.k + y.k) = pow2Int x.k * pow2Int y.k := pow2Int_add x.k y.k
    constructor <;> dsimp only <;> rw [hpow2]
    · rw [Int.add_mul, Int.add_mul]
      congr 1
      · grind
      · rw [hpow]; grind
    · rw [Int.add_mul, Int.add_mul]
      congr 1
      · grind
      · rw [hpow]; grind

-- Congruence laws for ring operations modulo `equiv`

theorem neg_congr {x y : Dyadic} (h : x ≈ y) : neg x ≈ neg y := by
  constructor <;> dsimp [neg]
  · rw [Int.neg_mul, Int.neg_mul, h.1]
  · rw [Int.neg_mul, Int.neg_mul, h.2]

theorem add_congr {x1 x2 y1 y2 : Dyadic} (hx : x1 ≈ x2) (hy : y1 ≈ y2) :
    add x1 y1 ≈ add x2 y2 := by
  refine equiv_trans (add_spec x1 y1) (equiv_trans ?_ (equiv_symm (add_spec x2 y2)))
  constructor <;> dsimp only <;> rw [pow2Int_add, pow2Int_add]
  · have h1 := hx.1; have h2 := hy.1; grind
  · have h1 := hx.2; have h2 := hy.2; grind

theorem sub_congr {x1 x2 y1 y2 : Dyadic} (hx : x1 ≈ x2) (hy : y1 ≈ y2) :
    sub x1 y1 ≈ sub x2 y2 :=
  add_congr hx (neg_congr hy)

theorem mul_congr {x1 x2 y1 y2 : Dyadic} (hx : x1 ≈ x2) (hy : y1 ≈ y2) :
    mul x1 y1 ≈ mul x2 y2 := by
  constructor <;> dsimp [mul] <;> rw [pow2Int_add, pow2Int_add]
  · have hxa := hx.1; have hxb := hx.2; have hya := hy.1; have hyb := hy.2; grind
  · have hxa := hx.1; have hxb := hx.2; have hya := hy.1; have hyb := hy.2; grind

-- Commutative ring axioms modulo `equiv`

theorem add_comm (x y : Dyadic) : add x y ≈ add y x := by
  refine equiv_trans (add_spec x y) (equiv_trans ?_ (equiv_symm (add_spec y x)))
  constructor <;> dsimp only <;> rw [pow2Int_add, pow2Int_add] <;> grind

theorem add_assoc (x y z : Dyadic) : add (add x y) z ≈ add x (add y z) := by
  have hL := equiv_trans (add_congr (add_spec x y) (equiv_refl z)) (add_spec _ z)
  have hR := equiv_trans (add_congr (equiv_refl x) (add_spec y z)) (add_spec x _)
  refine equiv_trans hL (equiv_trans ?_ (equiv_symm hR))
  constructor <;> dsimp only <;> simp only [pow2Int_add] <;> grind

theorem zero_add (x : Dyadic) : add zero x ≈ x := by
  refine equiv_trans (add_spec zero x) ?_
  constructor <;> dsimp [zero] <;> simp [pow2Int_zero]

theorem add_zero (x : Dyadic) : add x zero ≈ x :=
  equiv_trans (add_comm x zero) (zero_add x)

theorem add_neg (x : Dyadic) : add x (neg x) ≈ zero := by
  refine equiv_trans (add_spec x (neg x)) ?_
  constructor <;> dsimp [neg, zero] <;> simp [pow2Int_zero] <;> grind

theorem neg_add (x : Dyadic) : add (neg x) x ≈ zero :=
  equiv_trans (add_comm (neg x) x) (add_neg x)

theorem mul_comm (x y : Dyadic) : mul x y ≈ mul y x := by
  constructor <;> dsimp [mul] <;> rw [pow2Int_add, pow2Int_add] <;> grind

theorem mul_assoc (x y z : Dyadic) : mul (mul x y) z ≈ mul x (mul y z) := by
  constructor <;> dsimp [mul] <;> simp only [pow2Int_add] <;> grind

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
  constructor <;> dsimp [mul] <;> simp only [pow2Int_add] <;> grind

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

/-! ### Finite Sums and Finite Matrices -/

/-- Structural finite sum over `Fin n`. -/
def finSum {R : Type} [Zero R] [Add R] : {n : Nat} → (Fin n → R) → R
  | 0, _ => 0
  | n + 1, f => finSum (fun i : Fin n => f i.castSucc) + f (Fin.last n)

/-- Finite `m × n` matrix over `R`. -/
abbrev Mat (m n : Nat) (R : Type) := Fin m → Fin n → R

def matZero (m n : Nat) {R : Type} [Zero R] : Mat m n R :=
  fun _ _ => 0

def matId (n : Nat) {R : Type} [Zero R] [One R] : Mat n n R :=
  fun i j => if i = j then 1 else 0

def matAdd {m n : Nat} {R : Type} [Add R] (A B : Mat m n R) : Mat m n R :=
  fun i j => A i j + B i j

def matSub {m n : Nat} {R : Type} [Sub R] (A B : Mat m n R) : Mat m n R :=
  fun i j => A i j - B i j

def matNeg {m n : Nat} {R : Type} [Neg R] (A : Mat m n R) : Mat m n R :=
  fun i j => -(A i j)

def matScale {m n : Nat} {R : Type} [Mul R] (c : R) (A : Mat m n R) : Mat m n R :=
  fun i j => c * A i j

def matMul {m k n : Nat} {R : Type} [Zero R] [Add R] [Mul R]
    (A : Mat m k R) (B : Mat k n R) : Mat m n R :=
  fun i j => finSum (fun l : Fin k => A i l * B l j)

def transpose {m n : Nat} {R : Type} (A : Mat m n R) : Mat n m R :=
  fun i j => A j i

def matTrace {n : Nat} {R : Type} [Zero R] [Add R] (A : Mat n n R) : R :=
  finSum (fun i : Fin n => A i i)

def matPow {n : Nat} {R : Type} [Zero R] [One R] [Add R] [Mul R]
    (A : Mat n n R) : Nat → Mat n n R
  | 0 => matId n
  | k + 1 => matMul (matPow A k) A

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

/-! ### Reusable `finSum` and Matrix Lemmas over `Nat` and `Dyadic` -/

private theorem fin_castSucc_ne_last {n : Nat} (i : Fin n) : i.castSucc ≠ Fin.last n := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_castSucc, Fin.val_last] at hv
  omega

theorem finSum_nat_zero {n : Nat} : finSum (fun _ : Fin n => (0 : Nat)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finSum, ih]

theorem finSum_nat_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [finSum]
      rw [ih (fun i => h i.castSucc), h (Fin.last n)]

theorem finSum_nat_add {n : Nat} (f g : Fin n → Nat) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [finSum]
      rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
      omega

theorem finSum_nat_mul_left {n : Nat} (c : Nat) (f : Fin n → Nat) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
      simp only [finSum]
      rw [ih (fun i => f i.castSucc), Nat.mul_add]

theorem finSum_nat_mul_right {n : Nat} (f : Fin n → Nat) (c : Nat) :
    finSum (fun i => f i * c) = finSum f * c := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
      simp only [finSum]
      rw [ih (fun i => f i.castSucc), Nat.add_mul]

theorem finSum_nat_comm {m n : Nat} (f : Fin m → Fin n → Nat) :
    finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero =>
      simp [finSum, finSum_nat_zero]
  | succ m ih =>
      simp only [finSum]
      rw [ih (fun i j => f i.castSucc j)]
      rw [← finSum_nat_add]

theorem finSum_nat_le {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    finSum f ≤ finSum g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
      simp only [finSum]
      have h1 := ih (fun i => h i.castSucc)
      have h2 := h (Fin.last n)
      omega

theorem finSum_nat_elem_le {n : Nat} (f : Fin n → Nat) (i : Fin n) :
    f i ≤ finSum f := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
      simp only [finSum]
      refine Fin.lastCases ?_ ?_ i
      · omega
      · intro j
        have h := ih (fun k => f k.castSucc) j
        omega

theorem finSum_nat_single {n : Nat} (k : Fin n) (v : Nat) :
    finSum (fun i : Fin n => if i = k then v else 0) = v := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
      simp only [finSum]
      refine Fin.lastCases ?_ ?_ k
      · have hzero : finSum (fun i : Fin n => if i.castSucc = Fin.last n then v else 0) = 0 := by
          have : (fun i : Fin n => if i.castSucc = Fin.last n then v else 0) = (fun _ => 0) := by
            funext i
            have hne := fin_castSucc_ne_last i
            simp [hne]
          rw [this, finSum_nat_zero]
        rw [hzero]
        simp
      · intro j
        have hne : Fin.last n ≠ j.castSucc := (fin_castSucc_ne_last j).symm
        simp only [hne, ↓reduceIte, Nat.add_zero]
        have hcongr : (fun i : Fin n => if i.castSucc = j.castSucc then v else 0) =
            (fun i : Fin n => if i = j then v else 0) := by
          funext i
          simp [Fin.castSucc_inj]
        rw [hcongr]
        exact ih j

theorem finSum_nat_single_right {n : Nat} (k : Fin n) (v : Nat) :
    finSum (fun i : Fin n => if k = i then v else 0) = v := by
  have h : (fun i : Fin n => if k = i then v else 0) =
      (fun i : Fin n => if i = k then v else 0) := by
    funext i
    by_cases hki : k = i
    · subst hki; simp
    · have hik : i ≠ k := fun h => hki h.symm
      simp [hki, hik]
  rw [h]
  exact finSum_nat_single k v

theorem finSum_nat_split {m n : Nat} (f : Fin (m + n) → Nat) :
    finSum f =
      finSum (fun i : Fin m => f (Fin.castAdd n i)) +
      finSum (fun j : Fin n => f (Fin.natAdd m j)) := by
  induction n with
  | zero =>
      simp [finSum]
  | succ n ih =>
      change finSum (fun k : Fin (m + n) => f k.castSucc) + f (Fin.last (m + n)) =
        finSum (fun i : Fin m => f (Fin.castAdd (n + 1) i)) +
        (finSum (fun j : Fin n => f (Fin.natAdd m j.castSucc)) + f (Fin.natAdd m (Fin.last n)))
      have h1 := ih (fun k : Fin (m + n) => f k.castSucc)
      have hcast : ∀ i : Fin m, (Fin.castAdd n i).castSucc = Fin.castAdd (n + 1) i := by
        intro i; ext; simp
      have hnat : ∀ j : Fin n, (Fin.natAdd m j).castSucc = Fin.natAdd m j.castSucc := by
        intro j; ext; simp
      have hlast : Fin.last (m + n) = Fin.natAdd m (Fin.last n) := by
        ext; simp
      have hc : (fun i : Fin m => f (Fin.castAdd n i).castSucc) =
          (fun i : Fin m => f (Fin.castAdd (n + 1) i)) := funext (fun i => by rw [hcast i])
      have hn : (fun j : Fin n => f (Fin.natAdd m j).castSucc) =
          (fun j : Fin n => f (Fin.natAdd m j.castSucc)) := funext (fun j => by rw [hnat j])
      rw [h1, hc, hn, hlast]
      omega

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

theorem transpose_transpose {m n : Nat} {R : Type} (A : Mat m n R) :
    transpose (transpose A) = A := rfl

theorem transpose_matId {n : Nat} {R : Type} [Zero R] [One R] :
    transpose (matId n (R := R)) = matId n := by
  funext i j
  simp only [transpose, matId]
  by_cases h : i = j
  · subst h; simp
  · have h' : j ≠ i := fun heq => h heq.symm
    simp [h, h']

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
            have hne := fin_castSucc_ne_last i
            simp [hne]
          rw [this]
          exact finSum_dyadic_zero
        simp only [↓reduceIte]
        exact Dyadic.equiv_trans (Dyadic.add_congr hzero (Dyadic.equiv_refl v)) (Dyadic.zero_add v)
      · intro j
        have hne : Fin.last n ≠ j.castSucc := (fin_castSucc_ne_last j).symm
        simp only [hne, ↓reduceIte]
        have hcongr : (fun i : Fin n => if i.castSucc = j.castSucc then v else Dyadic.zero) =
            (fun i : Fin n => if i = j then v else Dyadic.zero) := by
          funext i
          simp [Fin.castSucc_inj]
        rw [hcongr]
        exact Dyadic.equiv_trans (Dyadic.add_congr (ih j) (Dyadic.equiv_refl _)) (Dyadic.add_zero v)

/-! ### Standard Orthogonal Quantum and Reversible Gates over `Dyadic` -/

/-- `2 × 2` Hadamard gate `H = (1/sqrt(2)) [[1, 1], [1, -1]]`. -/
def hadamard2 : Mat 2 2 Dyadic := fun i j =>
  match i.val, j.val with
  | 0, 0 => Dyadic.invSqrt2
  | 0, 1 => Dyadic.invSqrt2
  | 1, 0 => Dyadic.invSqrt2
  | _, _ => Dyadic.neg Dyadic.invSqrt2

/-- `2 × 2` Pauli `X` gate. -/
def pauliX2 : Mat 2 2 Dyadic := fun i j =>
  if i.val + j.val = 1 then Dyadic.one else Dyadic.zero

/-- `2 × 2` Pauli `Z` gate. -/
def pauliZ2 : Mat 2 2 Dyadic := fun i j =>
  match i.val, j.val with
  | 0, 0 => Dyadic.one
  | 1, 1 => Dyadic.ofInt (-1)
  | _, _ => Dyadic.zero

/-- `4 × 4` CNOT gate (MSB control, LSB target). -/
def cnot4 : Mat 4 4 Dyadic := fun i j =>
  let target : Nat :=
    match j.val with
    | 2 => 3
    | 3 => 2
    | k => k
  if i.val = target then Dyadic.one else Dyadic.zero

/-- `8 × 8` Toffoli (CCNOT) gate (swaps computational basis states `|6>` and `|7>`). -/
def toffoli8 : Mat 8 8 Dyadic := fun i j =>
  let target : Nat :=
    match j.val with
    | 6 => 7
    | 7 => 6
    | k => k
  if i.val = target then Dyadic.one else Dyadic.zero

-- Machine-checked orthogonality and algebraic closure theorems

theorem hadamard2_symm : transpose hadamard2 = hadamard2 := by
  funext i j
  revert i j
  decide

theorem hadamard2_orthogonal :
    MatEquiv (matMul (transpose hadamard2) hadamard2) (matId 2) := by
  decide

theorem hadamard2_sq :
    MatEquiv (matMul hadamard2 hadamard2) (matId 2) := by
  decide

theorem pauliX2_orthogonal :
    matMul (transpose pauliX2) pauliX2 = matId 2 := by
  funext i j
  revert i j
  decide

theorem pauliZ2_orthogonal :
    matMul (transpose pauliZ2) pauliZ2 = matId 2 := by
  funext i j
  revert i j
  decide

theorem cnot4_orthogonal :
    matMul (transpose cnot4) cnot4 = matId 4 := by
  funext i j
  revert i j
  decide

theorem toffoli8_orthogonal :
    matMul (transpose toffoli8) toffoli8 = matId 8 := by
  funext i j
  revert i j
  decide

theorem toffoli8_involutive :
    matMul toffoli8 toffoli8 = matId 8 := by
  funext i j
  revert i j
  decide

/-- Mixed-parity closure: `(I_2 + H)(I_2 - H) ≈ 0` evaluates directly in `Dyadic` with zero parity crash. -/
theorem mixed_parity_sum_closed :
    MatEquiv (matMul (matAdd (matId 2) hadamard2) (matSub (matId 2) hadamard2)) (matZero 2 2) := by
  decide

end PvPCore
