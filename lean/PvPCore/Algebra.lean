/-
  PvPCore/Algebra.lean
  Lightweight commutative-ring and linearly-ordered-ring classes (zero external dependencies),
  finite sums and matrices, and the polymorphic sum/matrix algebra proved once over any
  `CommRingOps R`.
-/

namespace PvPCore

/-! ### Commutative Rings -/

/-- A commutative ring presented through the standard notation classes, with its axioms as
    propositional equalities. Instantiated for `Int`, `DyadicQ`, `Zeta10` and `ZPhi`. -/
class CommRingOps (R : Type) extends Zero R, One R, Add R, Neg R, Sub R, Mul R where
  add_comm : ∀ a b : R, a + b = b + a
  add_assoc : ∀ a b c : R, a + b + c = a + (b + c)
  zero_add : ∀ a : R, 0 + a = a
  add_neg : ∀ a : R, a + -a = 0
  sub_eq_add_neg : ∀ a b : R, a - b = a + -b
  mul_comm : ∀ a b : R, a * b = b * a
  mul_assoc : ∀ a b c : R, a * b * c = a * (b * c)
  one_mul : ∀ a : R, 1 * a = a
  left_distrib : ∀ a b c : R, a * (b + c) = a * b + a * c

namespace CommRingOps

variable {R : Type} [CommRingOps R]

theorem add_zero (a : R) : a + 0 = a := by rw [add_comm, zero_add]
theorem neg_add (a : R) : -a + a = 0 := by rw [add_comm, add_neg]
theorem mul_one (a : R) : a * 1 = a := by rw [mul_comm, one_mul]
theorem right_distrib (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem add_left_comm (a b c : R) : a + (b + c) = b + (a + c) := by
  rw [← add_assoc, add_comm a b, add_assoc]

theorem add_right_comm (a b c : R) : a + b + c = a + c + b := by
  rw [add_assoc, add_comm b c, ← add_assoc]

theorem add_add_add_comm (a b c d : R) : a + b + (c + d) = a + c + (b + d) := by
  rw [add_assoc, add_left_comm b c d, ← add_assoc]

theorem mul_left_comm (a b c : R) : a * (b * c) = b * (a * c) := by
  rw [← mul_assoc, mul_comm a b, mul_assoc]

theorem add_left_cancel {a b c : R} (h : a + b = a + c) : b = c := by
  have h1 : -a + (a + b) = -a + (a + c) := by rw [h]
  rw [← add_assoc, ← add_assoc, neg_add, zero_add, zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : R} (h : a + c = b + c) : a = b := by
  rw [add_comm a, add_comm b] at h
  exact add_left_cancel h

theorem eq_neg_of_add_eq_zero {a b : R} (h : a + b = 0) : a = -b := by
  apply add_right_cancel (c := b)
  rw [h, neg_add]

theorem zero_mul (a : R) : 0 * a = 0 := by
  have h : 0 * a + 0 * a = 0 * a + 0 := by
    rw [← right_distrib, zero_add, add_zero]
  exact add_left_cancel h

theorem mul_zero (a : R) : a * 0 = 0 := by rw [mul_comm, zero_mul]

theorem neg_neg (a : R) : -(-a) = a := by
  apply add_left_cancel (a := -a)
  rw [add_neg, neg_add]

theorem neg_zero : -(0 : R) = 0 := by
  apply add_left_cancel (a := (0 : R))
  rw [add_neg, add_zero]

theorem neg_mul (a b : R) : -a * b = -(a * b) := by
  apply add_left_cancel (a := a * b)
  rw [← right_distrib, add_neg, add_neg, zero_mul]

theorem mul_neg (a b : R) : a * -b = -(a * b) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem neg_mul_neg (a b : R) : -a * -b = a * b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem neg_add_distrib (a b : R) : -(a + b) = -a + -b := by
  apply add_left_cancel (a := a + b)
  rw [add_neg, add_add_add_comm, add_neg, add_neg, add_zero]

theorem neg_eq_neg_one_mul (a : R) : -a = -1 * a := by
  rw [neg_mul, one_mul]

theorem sub_self (a : R) : a - a = 0 := by rw [sub_eq_add_neg, add_neg]
theorem sub_zero (a : R) : a - 0 = a := by rw [sub_eq_add_neg, neg_zero, add_zero]
theorem zero_sub (a : R) : 0 - a = -a := by rw [sub_eq_add_neg, zero_add]
theorem sub_add_cancel (a b : R) : a - b + b = a := by
  rw [sub_eq_add_neg, add_assoc, neg_add, add_zero]
theorem add_sub_cancel (a b : R) : a + b - b = a := by
  rw [sub_eq_add_neg, add_assoc, add_neg, add_zero]
theorem neg_sub (a b : R) : -(a - b) = b - a := by
  rw [sub_eq_add_neg, sub_eq_add_neg, neg_add_distrib, neg_neg, add_comm]

theorem mul_sub (a b c : R) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, sub_eq_add_neg, left_distrib, mul_neg]

theorem sub_mul (a b c : R) : (a - b) * c = a * c - b * c := by
  rw [mul_comm, mul_sub, mul_comm c a, mul_comm c b]

theorem sub_eq_zero_iff (a b : R) : a - b = 0 ↔ a = b := by
  constructor
  · intro h
    rw [← sub_add_cancel a b, h, zero_add]
  · intro h; rw [h, sub_self]

theorem neg_eq_zero_iff (a : R) : -a = 0 ↔ a = 0 := by
  constructor
  · intro h; rw [← neg_neg a, h, neg_zero]
  · intro h; rw [h, neg_zero]

theorem neg_inj {a b : R} (h : -a = -b) : a = b := by
  rw [← neg_neg a, h, neg_neg]

/-! #### Numeral casts -/

/-- Canonical additive map `Nat → R`. -/
def natCast : Nat → R
  | 0 => 0
  | n + 1 => natCast n + 1

/-- Canonical additive map `Int → R`. -/
def intCast : Int → R
  | Int.ofNat n => natCast n
  | Int.negSucc n => -(natCast (n + 1))

@[simp] theorem natCast_zero : natCast 0 = (0 : R) := rfl
theorem natCast_succ (n : Nat) : natCast (n + 1) = (natCast n + 1 : R) := rfl
theorem natCast_one : natCast 1 = (1 : R) := by rw [natCast_succ, natCast_zero, zero_add]

theorem natCast_add (m n : Nat) : natCast (m + n) = (natCast m + natCast n : R) := by
  induction n with
  | zero => rw [Nat.add_zero, natCast_zero, add_zero]
  | succ n ih => rw [← Nat.add_assoc, natCast_succ, natCast_succ, ih, add_assoc]

theorem natCast_mul (m n : Nat) : natCast (m * n) = (natCast m * natCast n : R) := by
  induction n with
  | zero => rw [Nat.mul_zero, natCast_zero, mul_zero]
  | succ n ih => rw [Nat.mul_succ, natCast_add, ih, natCast_succ, left_distrib, mul_one]

theorem intCast_ofNat (n : Nat) : intCast (n : Int) = (natCast n : R) := rfl
theorem intCast_zero : intCast 0 = (0 : R) := rfl
theorem intCast_one : intCast 1 = (1 : R) := natCast_one

private theorem intCast_subNatNat (m n : Nat) :
    intCast (Int.subNatNat m n) = (natCast m - natCast n : R) := by
  unfold Int.subNatNat
  rcases Nat.le_total n m with h | h
  · have hz : n - m = 0 := Nat.sub_eq_zero_of_le h
    rw [hz]
    show natCast (m - n) = _
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left, natCast_add, add_comm, add_sub_cancel]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left]
    cases k with
    | zero =>
        rw [Nat.add_zero, Nat.sub_self]
        show natCast 0 = _
        rw [sub_self]; rfl
    | succ k =>
        show -(natCast (k + 1)) = _
        rw [natCast_add m (k + 1), sub_eq_add_neg, neg_add_distrib, ← add_assoc, add_neg, zero_add]

theorem intCast_neg (a : Int) : intCast (-a) = -(intCast a : R) := by
  match a with
  | Int.ofNat 0 => show (0 : R) = -0; rw [neg_zero]
  | Int.ofNat (n + 1) => rfl
  | Int.negSucc n => show natCast (n + 1) = -(-natCast (n + 1)); rw [neg_neg]

theorem intCast_add (a b : Int) : intCast (a + b) = (intCast a + intCast b : R) := by
  match a, b with
  | Int.ofNat m, Int.ofNat n => exact natCast_add m n
  | Int.ofNat m, Int.negSucc n =>
      show intCast (Int.subNatNat m (n + 1)) = _
      rw [intCast_subNatNat, sub_eq_add_neg]; rfl
  | Int.negSucc m, Int.ofNat n =>
      show intCast (Int.subNatNat n (m + 1)) = _
      rw [intCast_subNatNat, sub_eq_add_neg, add_comm]; rfl
  | Int.negSucc m, Int.negSucc n =>
      show -(natCast (m + n + 1 + 1)) = -(natCast (m + 1)) + -(natCast (n + 1) : R)
      rw [← neg_add_distrib, ← natCast_add]
      congr 2
      omega

theorem intCast_sub (a b : Int) : intCast (a - b) = (intCast a - intCast b : R) := by
  rw [Int.sub_eq_add_neg, intCast_add, intCast_neg, sub_eq_add_neg]

theorem intCast_mul (a b : Int) : intCast (a * b) = (intCast a * intCast b : R) := by
  match a, b with
  | Int.ofNat m, Int.ofNat n => exact natCast_mul m n
  | Int.ofNat m, Int.negSucc n =>
      show intCast (-((m : Int) * ((n + 1 : Nat) : Int))) = _
      rw [intCast_neg]
      show -(natCast (m * (n + 1))) = natCast m * -(natCast (n + 1))
      rw [natCast_mul, mul_neg]
  | Int.negSucc m, Int.ofNat n =>
      show intCast (-(((m + 1 : Nat) : Int) * (n : Int))) = _
      rw [intCast_neg]
      show -(natCast ((m + 1) * n)) = -(natCast (m + 1)) * natCast n
      rw [natCast_mul, neg_mul]
  | Int.negSucc m, Int.negSucc n =>
      show natCast ((m + 1) * (n + 1)) = -(natCast (m + 1)) * -(natCast (n + 1) : R)
      rw [natCast_mul, neg_mul_neg]

end CommRingOps

open CommRingOps in
instance : CommRingOps Int where
  add_comm := Int.add_comm
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_neg := Int.add_right_neg
  sub_eq_add_neg := fun _ _ => Int.sub_eq_add_neg
  mul_comm := Int.mul_comm
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  left_distrib := Int.mul_add

theorem CommRingOps.intCast_int (a : Int) : CommRingOps.intCast a = a := by
  have hn : ∀ n : Nat, (CommRingOps.natCast n : Int) = (n : Int) := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => rw [CommRingOps.natCast_succ, ih]; omega
  match a with
  | Int.ofNat n => exact hn n
  | Int.negSucc n => show -(CommRingOps.natCast (n + 1) : Int) = _; rw [hn]; rfl

/-! ### Linearly Ordered Commutative Rings -/

/-- A linearly ordered commutative ring (strict order presentation), instantiated by `Int` and by
    the exact real quadratic ring `ZPhi = Z[phi]`, and satisfied by `Q` and `R`. -/
class LinearOrderedCommRing (R : Type) extends CommRingOps R, LT R where
  zero_lt_one : (0 : R) < 1
  lt_irrefl : ∀ a : R, ¬ a < a
  lt_trans : ∀ {a b c : R}, a < b → b < c → a < c
  lt_trichotomy : ∀ a b : R, a < b ∨ a = b ∨ b < a
  add_lt_add_left : ∀ {a b : R}, a < b → ∀ c, c + a < c + b
  mul_pos : ∀ {a b : R}, 0 < a → 0 < b → 0 < a * b

instance : LinearOrderedCommRing Int where
  zero_lt_one := by decide
  lt_irrefl := Int.lt_irrefl
  lt_trans := Int.lt_trans
  lt_trichotomy := fun a b => by omega
  add_lt_add_left := fun h c => by omega
  mul_pos := fun ha hb => Int.mul_pos ha hb

namespace LinearOrderedCommRing

open CommRingOps

variable {R : Type} [LinearOrderedCommRing R]

/-- Non-strict order derived from the strict one. -/
def le (a b : R) : Prop := a < b ∨ a = b

theorem le_refl (a : R) : le a a := Or.inr rfl

theorem ne_of_lt {a b : R} (h : a < b) : a ≠ b := fun heq => lt_irrefl a (heq ▸ h)

theorem lt_asymm {a b : R} (h : a < b) : ¬ b < a := fun h' => lt_irrefl a (lt_trans h h')

theorem add_lt_add_right {a b : R} (h : a < b) (c : R) : a + c < b + c := by
  rw [add_comm a, add_comm b]; exact add_lt_add_left h c

theorem lt_of_le_of_lt {a b c : R} (hab : le a b) (hbc : b < c) : a < c := by
  rcases hab with h | h
  · exact lt_trans h hbc
  · exact h ▸ hbc

theorem lt_of_lt_of_le {a b c : R} (hab : a < b) (hbc : le b c) : a < c := by
  rcases hbc with h | h
  · exact lt_trans hab h
  · exact h ▸ hab

theorem le_trans {a b c : R} (hab : le a b) (hbc : le b c) : le a c := by
  rcases hab with h | h
  · exact Or.inl (lt_of_lt_of_le h hbc)
  · exact h ▸ hbc

theorem sub_pos_iff (a b : R) : 0 < a - b ↔ b < a := by
  constructor
  · intro h
    have := add_lt_add_right h b
    rwa [zero_add, sub_add_cancel] at this
  · intro h
    have := add_lt_add_right h (-b)
    rwa [add_neg, ← sub_eq_add_neg] at this

theorem neg_pos_iff (a : R) : 0 < -a ↔ a < 0 := by
  rw [← zero_sub, sub_pos_iff]

theorem neg_neg_iff (a : R) : -a < 0 ↔ 0 < a := by
  rw [← neg_pos_iff, neg_neg]

theorem mul_self_pos {a : R} (h : a ≠ 0) : 0 < a * a := by
  rcases lt_trichotomy a 0 with hn | h0 | hp
  · have hn' := (neg_pos_iff a).mpr hn
    have := mul_pos hn' hn'
    rwa [neg_mul_neg] at this
  · exact absurd h0 h
  · exact mul_pos hp hp

theorem mul_self_nonneg (a : R) : le 0 (a * a) := by
  rcases lt_trichotomy a 0 with hn | h0 | hp
  · exact Or.inl (mul_self_pos (ne_of_lt hn))
  · right; rw [h0, mul_zero]
  · exact Or.inl (mul_self_pos (fun h => ne_of_lt hp h.symm))

theorem add_pos {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a + b := by
  have := add_lt_add_right ha b
  rw [zero_add] at this
  exact lt_trans hb this

theorem add_pos_of_nonneg_of_pos {a b : R} (ha : le 0 a) (hb : 0 < b) : 0 < a + b := by
  rcases ha with ha | ha
  · exact add_pos ha hb
  · rw [← ha, zero_add]; exact hb

theorem add_nonneg {a b : R} (ha : le 0 a) (hb : le 0 b) : le 0 (a + b) := by
  rcases hb with hb | hb
  · exact Or.inl (add_pos_of_nonneg_of_pos ha hb)
  · rw [← hb, add_zero]; exact ha

theorem mul_nonneg {a b : R} (ha : le 0 a) (hb : le 0 b) : le 0 (a * b) := by
  rcases ha with ha | ha
  · rcases hb with hb | hb
    · exact Or.inl (mul_pos ha hb)
    · right; rw [← hb, mul_zero]
  · right; rw [← ha, zero_mul]

theorem mul_eq_zero {a b : R} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  rcases lt_trichotomy a 0 with ha | ha | ha
  · rcases lt_trichotomy b 0 with hb | hb | hb
    · have := mul_pos ((neg_pos_iff a).mpr ha) ((neg_pos_iff b).mpr hb)
      rw [neg_mul_neg, h] at this; exact absurd this (lt_irrefl 0)
    · exact Or.inr hb
    · have := mul_pos ((neg_pos_iff a).mpr ha) hb
      rw [neg_mul, h, neg_zero] at this; exact absurd this (lt_irrefl 0)
  · exact Or.inl ha
  · rcases lt_trichotomy b 0 with hb | hb | hb
    · have := mul_pos ha ((neg_pos_iff b).mpr hb)
      rw [mul_neg, h, neg_zero] at this; exact absurd this (lt_irrefl 0)
    · exact Or.inr hb
    · have := mul_pos ha hb
      rw [h] at this; exact absurd this (lt_irrefl 0)

theorem mul_ne_zero {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := fun h =>
  (mul_eq_zero h).elim ha hb

end LinearOrderedCommRing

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


/-! ### Polymorphic Finite Sums -/

section FinSum

open CommRingOps

variable {R : Type} [CommRingOps R]

theorem _root_.Fin.castSucc_ne_last {n : Nat} (i : Fin n) : i.castSucc ≠ Fin.last n := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_castSucc, Fin.val_last] at hv
  omega

theorem finSum_zero {n : Nat} : finSum (fun _ : Fin n => (0 : R)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSum]; rw [ih, add_zero]

theorem finSum_congr {n : Nat} {f g : Fin n → R} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  have : f = g := funext h
  rw [this]

theorem finSum_eq_zero {n : Nat} {f : Fin n → R} (h : ∀ i, f i = 0) : finSum f = 0 := by
  rw [finSum_congr h, finSum_zero]

theorem finSum_add {n : Nat} (f g : Fin n → R) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => show (0 : R) = 0 + 0; rw [zero_add]
  | succ n ih =>
      simp only [finSum]
      rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc), add_add_add_comm]

theorem finSum_neg {n : Nat} (f : Fin n → R) :
    finSum (fun i => -f i) = -finSum f := by
  induction n with
  | zero => exact neg_zero.symm
  | succ n ih =>
      simp only [finSum]
      rw [ih (fun i => f i.castSucc), neg_add_distrib]

theorem finSum_sub {n : Nat} (f g : Fin n → R) :
    finSum (fun i => f i - g i) = finSum f - finSum g := by
  rw [finSum_congr (fun i => sub_eq_add_neg (f i) (g i)), finSum_add, finSum_neg,
    sub_eq_add_neg]

theorem finSum_mul_left {n : Nat} (c : R) (f : Fin n → R) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction n with
  | zero => exact (mul_zero c).symm
  | succ n ih =>
      simp only [finSum]
      rw [ih (fun i => f i.castSucc), left_distrib]

theorem finSum_mul_right {n : Nat} (f : Fin n → R) (c : R) :
    finSum (fun i => f i * c) = finSum f * c := by
  induction n with
  | zero => exact (zero_mul c).symm
  | succ n ih =>
      simp only [finSum]
      rw [ih (fun i => f i.castSucc), right_distrib]

theorem finSum_comm {m n : Nat} (f : Fin m → Fin n → R) :
    finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero => exact finSum_zero.symm
  | succ m ih =>
      simp only [finSum]
      rw [ih (fun i j => f i.castSucc j)]
      exact (finSum_add _ _).symm

theorem finSum_single {n : Nat} (k : Fin n) (v : R) :
    finSum (fun i : Fin n => if i = k then v else 0) = v := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
      simp only [finSum]
      refine Fin.lastCases ?_ ?_ k
      · rw [finSum_eq_zero (fun i => by simp [Fin.castSucc_ne_last i])]
        simp only [↓reduceIte]
        rw [zero_add]
      · intro j
        simp only [(Fin.castSucc_ne_last j).symm, ↓reduceIte]
        rw [add_zero]
        rw [finSum_congr (g := fun i : Fin n => if i = j then v else 0)
          (fun i => by simp only [Fin.castSucc_inj])]
        exact ih j

theorem finSum_single_right {n : Nat} (k : Fin n) (v : R) :
    finSum (fun i : Fin n => if k = i then v else 0) = v := by
  rw [finSum_congr (g := fun i : Fin n => if i = k then v else 0)
    (fun i => by
      by_cases h : i = k
      · subst h; simp
      · simp [h, Ne.symm h])]
  exact finSum_single k v

/-- A sum whose terms vanish away from `k` equals its `k`-th term. -/
theorem finSum_eq_single {n : Nat} (k : Fin n) {f : Fin n → R} (h : ∀ i, i ≠ k → f i = 0) :
    finSum f = f k := by
  rw [finSum_congr (g := fun i => if i = k then f k else 0)
    (fun i => by by_cases hi : i = k <;> simp [hi, h i])]
  exact finSum_single k (f k)

theorem finSum_split {m n : Nat} (f : Fin (m + n) → R) :
    finSum f = finSum (fun i : Fin m => f (Fin.castAdd n i)) +
      finSum (fun j : Fin n => f (Fin.natAdd m j)) := by
  induction n with
  | zero => show finSum f = finSum _ + 0; rw [add_zero]; rfl
  | succ n ih =>
      show finSum (fun i : Fin (m + n) => f i.castSucc) + f (Fin.last (m + n)) = _
      rw [ih (fun i => f i.castSucc)]
      simp only [finSum]
      rw [add_assoc]
      rfl

end FinSum

/-! ### Polymorphic Matrix Algebra -/

section Matrix

open CommRingOps

variable {R : Type} [CommRingOps R]

theorem matMul_assoc {a b c d : Nat} (A : Mat a b R) (B : Mat b c R) (C : Mat c d R) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  simp only [matMul]
  calc finSum (fun l => finSum (fun k => A i k * B k l) * C l j)
      = finSum (fun l => finSum (fun k => A i k * (B k l * C l j))) :=
        finSum_congr (fun l => by rw [← finSum_mul_right]; exact finSum_congr (fun k => mul_assoc _ _ _))
    _ = finSum (fun k => finSum (fun l => A i k * (B k l * C l j))) := finSum_comm _
    _ = finSum (fun k => A i k * finSum (fun l => B k l * C l j)) :=
        finSum_congr (fun k => finSum_mul_left _ _)

theorem matMul_id_left {m n : Nat} (A : Mat m n R) : matMul (matId m) A = A := by
  funext i j
  simp only [matMul, matId]
  rw [finSum_congr (g := fun l => if i = l then A i j else 0)
    (fun l => by by_cases h : i = l <;> simp [h, one_mul, zero_mul])]
  exact finSum_single_right i (A i j)

theorem matMul_id_right {m n : Nat} (A : Mat m n R) : matMul A (matId n) = A := by
  funext i j
  simp only [matMul, matId]
  rw [finSum_congr (g := fun l => if l = j then A i j else 0)
    (fun l => by by_cases h : l = j <;> simp [h, mul_one, mul_zero])]
  exact finSum_single j (A i j)

theorem matMul_zero_left {m k n : Nat} (B : Mat k n R) : matMul (matZero m k) B = matZero m n := by
  funext i j
  exact finSum_eq_zero (fun l => zero_mul _)

theorem matMul_zero_right {m k n : Nat} (A : Mat m k R) : matMul A (matZero k n) = matZero m n := by
  funext i j
  exact finSum_eq_zero (fun l => mul_zero _)

theorem matMul_add_left {m k n : Nat} (A B : Mat m k R) (C : Mat k n R) :
    matMul (matAdd A B) C = matAdd (matMul A C) (matMul B C) := by
  funext i j
  simp only [matMul, matAdd]
  rw [← finSum_add]
  exact finSum_congr (fun l => right_distrib _ _ _)

theorem matMul_add_right {m k n : Nat} (A : Mat m k R) (B C : Mat k n R) :
    matMul A (matAdd B C) = matAdd (matMul A B) (matMul A C) := by
  funext i j
  simp only [matMul, matAdd]
  rw [← finSum_add]
  exact finSum_congr (fun l => left_distrib _ _ _)

theorem matMul_sub_left {m k n : Nat} (A B : Mat m k R) (C : Mat k n R) :
    matMul (matSub A B) C = matSub (matMul A C) (matMul B C) := by
  funext i j
  simp only [matMul, matSub]
  rw [← finSum_sub]
  exact finSum_congr (fun l => sub_mul _ _ _)

theorem matMul_sub_right {m k n : Nat} (A : Mat m k R) (B C : Mat k n R) :
    matMul A (matSub B C) = matSub (matMul A B) (matMul A C) := by
  funext i j
  simp only [matMul, matSub]
  rw [← finSum_sub]
  exact finSum_congr (fun l => mul_sub _ _ _)

theorem matMul_scale_left {m k n : Nat} (c : R) (A : Mat m k R) (B : Mat k n R) :
    matMul (matScale c A) B = matScale c (matMul A B) := by
  funext i j
  simp only [matMul, matScale]
  rw [← finSum_mul_left]
  exact finSum_congr (fun l => mul_assoc _ _ _)

theorem matMul_scale_right {m k n : Nat} (c : R) (A : Mat m k R) (B : Mat k n R) :
    matMul A (matScale c B) = matScale c (matMul A B) := by
  funext i j
  simp only [matMul, matScale]
  rw [← finSum_mul_left]
  exact finSum_congr (fun l => mul_left_comm _ _ _)

theorem transpose_matMul {m k n : Nat} (A : Mat m k R) (B : Mat k n R) :
    transpose (matMul A B) = matMul (transpose B) (transpose A) := by
  funext i j
  simp only [transpose, matMul]
  exact finSum_congr (fun l => mul_comm _ _)

theorem matPow_succ_left {n : Nat} (A : Mat n n R) (k : Nat) :
    matPow A (k + 1) = matMul A (matPow A k) := by
  induction k with
  | zero => show matMul (matId n) A = matMul A (matId n); rw [matMul_id_left, matMul_id_right]
  | succ k ih =>
      show matMul (matPow A (k + 1)) A = matMul A (matMul (matPow A k) A)
      rw [ih, matMul_assoc]

theorem matPow_add {n : Nat} (A : Mat n n R) (j k : Nat) :
    matPow A (j + k) = matMul (matPow A j) (matPow A k) := by
  induction k with
  | zero => show matPow A j = matMul (matPow A j) (matId n); rw [matMul_id_right]
  | succ k ih =>
      show matMul (matPow A (j + k)) A = matMul (matPow A j) (matMul (matPow A k) A)
      rw [ih, matMul_assoc]

theorem transpose_matPow {n : Nat} (A : Mat n n R) (k : Nat) :
    transpose (matPow A k) = matPow (transpose A) k := by
  induction k with
  | zero => exact transpose_matId
  | succ k ih =>
      show transpose (matMul (matPow A k) A) = _
      rw [transpose_matMul, ih, ← matPow_succ_left]

end Matrix


end PvPCore
