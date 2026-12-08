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

theorem CommRingOps.natCast_int (n : Nat) : (CommRingOps.natCast n : Int) = (n : Int) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [CommRingOps.natCast_succ, ih]; omega

theorem CommRingOps.intCast_int (a : Int) : CommRingOps.intCast a = a := by
  match a with
  | Int.ofNat n => exact CommRingOps.natCast_int n
  | Int.negSucc n =>
      show -(CommRingOps.natCast (n + 1) : Int) = _
      rw [CommRingOps.natCast_int]
      rfl

/-! ### Natural Powers in Commutative Rings (`npow`) -/

/-- Natural powers `x^n` in any `CommRingOps` ring (natively reified by `poly_ring_r`). -/
def npow {R : Type} [CommRingOps R] (x : R) : Nat → R
  | 0 => 1
  | n + 1 => npow x n * x

section RingPowers

open CommRingOps

variable {R : Type} [CommRingOps R]

@[simp] theorem npow_zero (x : R) : npow x 0 = 1 := rfl
theorem npow_succ (x : R) (n : Nat) : npow x (n + 1) = npow x n * x := rfl
@[simp] theorem npow_one (x : R) : npow x 1 = x := one_mul x

theorem npow_one_base (n : Nat) : npow (1 : R) n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [npow_succ, ih, one_mul]

theorem npow_add (x : R) (m n : Nat) : npow x (m + n) = npow x m * npow x n := by
  induction n with
  | zero => show npow x m = npow x m * 1; rw [mul_one]
  | succ n ih =>
      show npow x (m + n) * x = npow x m * (npow x n * x)
      rw [ih, mul_assoc]

theorem npow_mul (x : R) (m n : Nat) : npow x (m * n) = npow (npow x m) n := by
  induction n with
  | zero => rw [Nat.mul_zero, npow_zero, npow_zero]
  | succ n ih => rw [Nat.mul_succ, npow_add, ih, npow_succ]

theorem npow_mul_distrib (x y : R) (n : Nat) : npow (x * y) n = npow x n * npow y n := by
  induction n with
  | zero => rw [npow_zero, npow_zero, npow_zero, one_mul]
  | succ n ih =>
      rw [npow_succ, npow_succ, npow_succ, ih]
      calc (npow x n * npow y n) * (x * y)
          = npow x n * (npow y n * (x * y)) := mul_assoc _ _ _
        _ = npow x n * (x * (npow y n * y)) := by rw [mul_left_comm (npow y n) x y]
        _ = (npow x n * x) * (npow y n * y) := (mul_assoc _ _ _).symm

theorem natCast_pow_eq_npow (a n : Nat) : (natCast (a ^ n) : R) = npow (natCast a) n := by
  induction n with
  | zero => exact natCast_one
  | succ n ih => rw [Nat.pow_succ, natCast_mul, ih, npow_succ]

theorem natCast_two_eq_one_add_one : (natCast 2 : R) = 1 + 1 := by
  show ((0 : R) + 1) + 1 = 1 + 1; rw [zero_add]

theorem natCast_two_mul_inv2 {inv2 : R} (h2 : inv2 + inv2 = 1) : natCast 2 * inv2 = 1 := by
  rw [natCast_two_eq_one_add_one, right_distrib, one_mul, h2]

end RingPowers

/-- `Int` powers agree with `npow`. -/
theorem int_pow_eq_npow (x : Int) (k : Nat) : x ^ k = npow x k := by
  induction k with
  | zero => exact Int.pow_zero x
  | succ k ih => rw [Int.pow_succ, ih]; rfl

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

theorem le_antisymm {a b : R} (h1 : le a b) (h2 : le b a) : a = b := by
  rcases h1 with h1 | rfl
  · rcases h2 with h2 | rfl
    · exact absurd (lt_trans h1 h2) (lt_irrefl a)
    · rfl
  · rfl

theorem sub_nonneg_of_le {a b : R} (h : le a b) : le 0 (b - a) := by
  rcases h with h | h
  · exact Or.inl ((sub_pos_iff b a).mpr h)
  · exact Or.inr (by rw [h, sub_self])

theorem natCast_nonneg (n : Nat) : le 0 (natCast n : R) := by
  induction n with
  | zero => exact le_refl 0
  | succ n ih => exact Or.inl (add_pos_of_nonneg_of_pos ih zero_lt_one)

theorem natCast_pos {n : Nat} (h : 0 < n) : 0 < (natCast n : R) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact add_pos_of_nonneg_of_pos (natCast_nonneg k) zero_lt_one

theorem natCast_lt {m n : Nat} (h : m < n) : (natCast m : R) < natCast n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = m + (k + 1) := ⟨n - m - 1, by omega⟩
  have := add_lt_add_left (natCast_pos (R := R) (Nat.succ_pos k)) (natCast m)
  rwa [add_zero, ← natCast_add] at this

theorem natCast_le {m n : Nat} (h : m ≤ n) : le (natCast m : R) (natCast n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [Nat.add_zero]; exact le_refl _
  · exact Or.inl (natCast_lt (by omega))

end LinearOrderedCommRing

section OrderedRingAlgebra

open CommRingOps LinearOrderedCommRing

variable {R : Type} [LinearOrderedCommRing R]

theorem le_iff_sub_nonneg (a b : R) : le a b ↔ le 0 (b - a) :=
  ⟨sub_nonneg_of_le, fun h => h.elim
    (fun hp => Or.inl ((sub_pos_iff b a).mp hp))
    (fun hz => Or.inr ((sub_eq_zero_iff b a).mp hz.symm).symm)⟩

theorem add_le_add_ord {a b c d : R} (h1 : le a b) (h2 : le c d) : le (a + c) (b + d) := by
  have hL : le (a + c) (b + c) := by
    rcases h1 with hlt | rfl
    · exact Or.inl (add_lt_add_right hlt c)
    · exact le_refl _
  have hR : le (b + c) (b + d) := by
    rcases h2 with hlt | rfl
    · exact Or.inl (add_lt_add_left hlt b)
    · exact le_refl _
  exact le_trans hL hR

theorem mul_le_mul_of_nonneg_left {c a b : R} (hc : le 0 c) (hab : le a b) :
    le (c * a) (c * b) :=
  (le_iff_sub_nonneg _ _).mpr (by rw [← mul_sub]; exact mul_nonneg hc (sub_nonneg_of_le hab))

theorem mul_le_mul_of_nonneg_right {a b c : R} (hab : le a b) (hc : le 0 c) :
    le (a * c) (b * c) :=
  (le_iff_sub_nonneg _ _).mpr (by rw [← sub_mul]; exact mul_nonneg (sub_nonneg_of_le hab) hc)

theorem mul_lt_mul_of_pos_left {c a b : R} (hc : 0 < c) (hab : a < b) : c * a < c * b := by
  rw [← sub_pos_iff, ← mul_sub]; exact mul_pos hc ((sub_pos_iff b a).mpr hab)

theorem mul_lt_mul_of_pos_right {a b c : R} (hab : a < b) (hc : 0 < c) : a * c < b * c := by
  rw [← sub_pos_iff, ← sub_mul]; exact mul_pos ((sub_pos_iff b a).mpr hab) hc

theorem lt_of_mul_lt_mul_left_pos {c a b : R} (hc : 0 < c) (h : c * a < c * b) : a < b := by
  rcases lt_trichotomy a b with hlt | heq | hgt
  · exact hlt
  · rw [heq] at h; exact absurd h (lt_irrefl _)
  · exact absurd (mul_lt_mul_of_pos_left hc hgt) (lt_asymm h)

theorem le_of_mul_le_mul_left_pos {c a b : R} (hc : 0 < c) (h : le (c * a) (c * b)) : le a b := by
  rcases h with hlt | heq
  · exact Or.inl (lt_of_mul_lt_mul_left_pos hc hlt)
  · have hsub : c * (b - a) = 0 := by rw [mul_sub, heq, sub_self]
    exact Or.inr ((mul_eq_zero hsub).elim
      (fun hc0 => absurd hc0 (ne_of_lt hc).symm)
      (fun hba => ((sub_eq_zero_iff b a).mp hba).symm))

theorem le_mul_left_iff {c : R} (hc : 0 < c) (a b : R) : le (c * a) (c * b) ↔ le a b :=
  ⟨le_of_mul_le_mul_left_pos hc, mul_le_mul_of_nonneg_left (Or.inl hc)⟩

theorem intCast_nonneg_iff (d : Int) : le (0 : R) (intCast d) ↔ 0 ≤ d := by
  cases d with
  | ofNat m => exact ⟨fun _ => Int.natCast_nonneg m, fun _ => natCast_nonneg m⟩
  | negSucc m =>
      refine ⟨fun h => ?_, fun h => absurd h (by intro h'; cases h')⟩
      exfalso
      have hp : (0 : R) < natCast (m + 1) := natCast_pos (Nat.succ_pos m)
      have hn : (-(natCast (m + 1)) : R) < 0 := (neg_pos_iff _).mp (by rw [neg_neg]; exact hp)
      exact lt_irrefl (0 : R) (lt_of_le_of_lt h hn)

theorem intCast_le_iff (a b : Int) : le (intCast a : R) (intCast b) ↔ a ≤ b := by
  rw [le_iff_sub_nonneg, ← intCast_sub, intCast_nonneg_iff]; exact Int.sub_nonneg

theorem npow_nonneg {x : R} (hx : le 0 x) (n : Nat) : le 0 (npow x n) := by
  induction n with
  | zero => exact Or.inl zero_lt_one
  | succ n ih => exact mul_nonneg ih hx

theorem npow_pos {x : R} (hx : 0 < x) (n : Nat) : 0 < npow x n := by
  induction n with
  | zero => exact zero_lt_one
  | succ n ih => exact mul_pos ih hx

theorem npow_le_one {x : R} (hx0 : le 0 x) (hx1 : le x 1) (n : Nat) : le (npow x n) 1 := by
  induction n with
  | zero => exact le_refl 1
  | succ n ih =>
      have hstep := mul_le_mul_of_nonneg_right ih hx0
      rw [one_mul] at hstep; exact le_trans hstep hx1

theorem npow_antitone {x : R} (hx0 : le 0 x) (hx1 : le x 1) {j k : Nat} (hjk : j ≤ k) :
    le (npow x k) (npow x j) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk; rw [npow_add]
  have h1 := mul_le_mul_of_nonneg_left (npow_nonneg hx0 j) (npow_le_one hx0 hx1 d)
  rwa [mul_one] at h1

theorem npow_mono_nonneg {x y : R} (hx0 : le 0 x) (hxy : le x y) (n : Nat) :
    le (npow x n) (npow y n) := by
  have hy0 : le 0 y := le_trans hx0 hxy
  induction n with
  | zero => exact le_refl 1
  | succ n ih =>
      exact le_trans (mul_le_mul_of_nonneg_right ih hx0)
        (mul_le_mul_of_nonneg_left (npow_nonneg hy0 n) hxy)

theorem npow_lt_pow_of_lt {x y : R} (hx0 : le 0 x) (hxy : x < y) {n : Nat} (hn : 0 < n) :
    npow x n < npow y n := by
  have hy0 : 0 < y := lt_of_le_of_lt hx0 hxy
  cases n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ m =>
      exact lt_of_le_of_lt
        (mul_le_mul_of_nonneg_right (npow_mono_nonneg hx0 (Or.inl hxy) m) hx0)
        (mul_lt_mul_of_pos_left (npow_pos hy0 m) hxy)

theorem eq_zero_of_add_self_eq_zero {a : R} (h : a + a = 0) : a = 0 := by
  rcases lt_trichotomy a 0 with ha | ha | ha
  · have hn := add_pos ((neg_pos_iff a).mpr ha) ((neg_pos_iff a).mpr ha)
    rw [← neg_add_distrib, h, neg_zero] at hn
    exact absurd hn (lt_irrefl 0)
  · exact ha
  · have hp := add_pos ha ha
    rw [h] at hp
    exact absurd hp (lt_irrefl 0)

end OrderedRingAlgebra

/-! ### Constructive Integer Absolute Value (`intAbs`) -/

/-- Constructive integer absolute value `|z| : Int`. -/
def intAbs (z : Int) : Int := if 0 ≤ z then z else -z

theorem intAbs_of_nonneg {z : Int} (h : 0 ≤ z) : intAbs z = z := by
  unfold intAbs; split <;> omega

theorem intAbs_of_nonpos {z : Int} (h : z ≤ 0) : intAbs z = -z := by
  unfold intAbs; split <;> omega

theorem intAbs_nonneg (z : Int) : 0 ≤ intAbs z := by
  unfold intAbs; split <;> omega

theorem intAbs_zero : intAbs 0 = 0 := rfl

theorem intAbs_neg (z : Int) : intAbs (-z) = intAbs z := by
  unfold intAbs; split <;> split <;> omega

theorem le_intAbs (z : Int) : z ≤ intAbs z := by
  unfold intAbs; split <;> omega

theorem neg_le_intAbs (z : Int) : -z ≤ intAbs z := by
  unfold intAbs; split <;> omega

theorem intAbs_le_iff {z b : Int} : intAbs z ≤ b ↔ -b ≤ z ∧ z ≤ b := by
  unfold intAbs
  by_cases hz : 0 ≤ z
  · rw [ite_eq_left hz]
    exact ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
  · rw [ite_eq_right hz]
    exact ⟨fun h => ⟨by omega, by omega⟩, fun h => by omega⟩

theorem intAbs_add_le (a b : Int) : intAbs (a + b) ≤ intAbs a + intAbs b := by
  unfold intAbs; split <;> split <;> split <;> omega

theorem intAbs_sub_le (a b : Int) : intAbs (a - b) ≤ intAbs a + intAbs b := by
  unfold intAbs; split <;> split <;> split <;> omega

theorem intAbs_mul (a b : Int) : intAbs (a * b) = intAbs a * intAbs b := by
  by_cases ha : 0 ≤ a
  · by_cases hb : 0 ≤ b
    · rw [intAbs_of_nonneg ha, intAbs_of_nonneg hb, intAbs_of_nonneg (Int.mul_nonneg ha hb)]
    · have hb' : b ≤ 0 := by omega
      have hmul : a * b ≤ 0 := by
        have h0 := Int.mul_nonneg ha (show 0 ≤ -b by omega)
        rw [Int.mul_neg] at h0; omega
      rw [intAbs_of_nonneg ha, intAbs_of_nonpos hb', intAbs_of_nonpos hmul, Int.mul_neg]
  · have ha' : a ≤ 0 := by omega
    by_cases hb : 0 ≤ b
    · have hmul : a * b ≤ 0 := by
        have h0 := Int.mul_nonneg (show 0 ≤ -a by omega) hb
        rw [Int.neg_mul] at h0; omega
      rw [intAbs_of_nonpos ha', intAbs_of_nonneg hb, intAbs_of_nonpos hmul, Int.neg_mul]
    · have hb' : b ≤ 0 := by omega
      have hmul : 0 ≤ a * b := by
        have h0 := Int.mul_nonneg (show 0 ≤ -a by omega) (show 0 ≤ -b by omega)
        rw [Int.neg_mul_neg] at h0; exact h0
      rw [intAbs_of_nonpos ha', intAbs_of_nonpos hb', intAbs_of_nonneg hmul, Int.neg_mul_neg]

theorem intAbs_sq (z : Int) : intAbs z * intAbs z = z * z := by
  unfold intAbs; split
  · rfl
  · exact Int.neg_mul_neg z z

theorem intAbs_add_plus_intAbs_sub (a b : Int) :
    intAbs (a + b) + intAbs (a - b) = 2 * max (intAbs a) (intAbs b) := by
  unfold intAbs
  split <;> split <;> split <;> split <;> omega

/-! ### Elementary Arithmetic, List, Binomial, and `Fin` Combinatorics -/

/-! #### Integer & Power-of-Two Arithmetic -/

theorem int_mul_self_nonneg (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · have := Int.mul_nonneg (Int.neg_nonneg_of_nonpos h) (Int.neg_nonneg_of_nonpos h)
    rwa [Int.neg_mul_neg] at this

theorem two_pow_lt_two_pow {a b : Nat} (h : a < b) : 2 ^ a < 2 ^ b := by
  have h1 : 2 ^ (a + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt h)
  have h2 : 2 ^ a < 2 ^ (a + 1) := by
    rw [Nat.pow_succ]; have := Nat.two_pow_pos a; omega
  exact Nat.lt_of_lt_of_le h2 h1

theorem sub_pow2_lt {n m : Nat} (hm : m < 2 ^ (n + 1)) : m - 2 ^ n < 2 ^ n := by
  rw [Nat.pow_succ, Nat.mul_two] at hm; omega

theorem add_pow2_lt {n m : Nat} (hm : m < 2 ^ n) : 2 ^ n + m < 2 ^ (n + 1) := by
  rw [Nat.pow_succ, Nat.mul_two]; omega

theorem lt_pow2_succ {n m : Nat} (hm : m < 2 ^ n) : m < 2 ^ (n + 1) := by
  rw [Nat.pow_succ, Nat.mul_two]; omega

/-! #### List Combinatorics -/

theorem list_nodup_filter {α : Type} (p : α → Bool) :
    ∀ {l : List α}, l.Nodup → (l.filter p).Nodup
  | [], _ => List.Pairwise.nil
  | a :: tl, hnd => by
      have hc := List.nodup_cons.mp hnd
      simp only [List.filter_cons]
      cases p a with
      | false => exact list_nodup_filter p hc.2
      | true =>
          simp only [↓reduceIte, List.nodup_cons]
          exact ⟨fun hmem => hc.1 (List.mem_filter.mp hmem).1, list_nodup_filter p hc.2⟩

theorem list_nodup_map {α β : Type} {f : α → β} (hinj : Function.Injective f) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.Pairwise.nil
  | a :: tl, hnd => by
      have hc := List.nodup_cons.mp hnd
      simp only [List.map_cons, List.nodup_cons]
      refine ⟨fun hmem => ?_, list_nodup_map hinj hc.2⟩
      obtain ⟨x, hx, hfx⟩ := List.mem_map.mp hmem
      exact hc.1 (hinj hfx ▸ hx)

theorem list_nodup_append {α : Type} :
    ∀ {l1 l2 : List α}, l1.Nodup → l2.Nodup → (∀ a ∈ l1, a ∉ l2) → (l1 ++ l2).Nodup
  | [], _, _, h2, _ => h2
  | a :: tl, l2, h1, h2, hdisj => by
      have hc := List.nodup_cons.mp h1
      simp only [List.cons_append, List.nodup_cons, List.mem_append]
      refine ⟨fun hmem => ?_,
        list_nodup_append hc.2 h2 (fun x hx => hdisj x (List.mem_cons_of_mem a hx))⟩
      rcases hmem with htl | hl2
      · exact hc.1 htl
      · exact hdisj a List.mem_cons_self hl2

theorem length_flatMap_le {α β : Type} (l : List α) (f : α → List β) (B : Nat)
    (hB : ∀ x ∈ l, (f x).length ≤ B) : (l.flatMap f).length ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a tl ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have ha := hB a List.mem_cons_self
      have htl := ih (fun x hx => hB x (List.mem_cons_of_mem a hx))
      omega

/-! #### Constructive Binomial Coefficients (`natChoose`) -/

/-- Constructive binomial coefficient `C(n, k)` in `Nat`. -/
def natChoose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => natChoose n k + natChoose n (k + 1)

theorem natChoose_zero_right (n : Nat) : natChoose n 0 = 1 := by cases n <;> rfl

theorem natChoose_eq_zero_of_lt : ∀ {n k : Nat}, n < k → natChoose n k = 0
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, k + 1, h => by
      simp only [natChoose, natChoose_eq_zero_of_lt (by omega : n < k),
        natChoose_eq_zero_of_lt (by omega : n < k + 1)]

theorem natChoose_self : ∀ n : Nat, natChoose n n = 1
  | 0 => rfl
  | n + 1 => by simp only [natChoose, natChoose_self n, natChoose_eq_zero_of_lt (Nat.lt_succ_self n)]

theorem natChoose_one_right : ∀ n : Nat, natChoose n 1 = n
  | 0 => rfl
  | n + 1 => by simp only [natChoose, natChoose_zero_right, natChoose_one_right n]; omega

theorem natChoose_symm : ∀ {n k : Nat}, k ≤ n → natChoose n (n - k) = natChoose n k
  | 0, 0, _ => rfl
  | 0, _ + 1, h => absurd h (Nat.not_succ_le_zero _)
  | n + 1, 0, _ => by simp [natChoose_zero_right, natChoose_self]
  | n + 1, k + 1, h => by
      by_cases hk : k = n
      · subst hk; simp [natChoose_zero_right, natChoose_self]
      · have hle : k + 1 ≤ n := by omega
        have hsub : n + 1 - (k + 1) = (n - (k + 1)) + 1 := by omega
        rw [hsub, natChoose, natChoose, natChoose_symm hle,
            show n - (k + 1) + 1 = n - k by omega, natChoose_symm (by omega : k ≤ n), Nat.add_comm]

/-! #### `Fin` Indexing, Transpositions, Snoc, & Pigeonhole -/

/-- Transposition swapping indices `a` and `b` in `Fin n`. -/
def swapFin {n : Nat} (a b : Fin n) (k : Fin n) : Fin n :=
  if k = a then b else if k = b then a else k

theorem swapFin_involutive {n : Nat} (a b k : Fin n) :
    swapFin a b (swapFin a b k) = k := by
  unfold swapFin
  by_cases hka : k = a
  · subst hka
    by_cases hab : k = b
    · subst hab; simp
    · have hba : b ≠ k := fun h => hab h.symm
      simp [hba]
  · by_cases hkb : k = b
    · subst hkb; simp [hka]
    · simp [hka, hkb]

theorem swapFin_right {n : Nat} (a b : Fin n) :
    swapFin a b b = a := by
  unfold swapFin
  by_cases hba : b = a
  · subst hba; simp
  · simp [hba]

/-- Append a final element `x` to a length-`n` function `Fin n → α`. -/
def finSnoc {α : Type} {n : Nat} (v : Fin n → α) (x : α) : Fin (n + 1) → α :=
  fun i => if h : i.val < n then v ⟨i.val, h⟩ else x

theorem finSnoc_castSucc {α : Type} {n : Nat} (v : Fin n → α) (x : α) (i : Fin n) :
    finSnoc v x i.castSucc = v i := by
  simp [finSnoc, i.isLt]

theorem finSnoc_last {α : Type} {n : Nat} (v : Fin n → α) (x : α) :
    finSnoc v x (Fin.last n) = x := by
  simp [finSnoc]

/-- Constructive pigeonhole principle on `Fin`: any injection `Fin A → Fin B` implies `A ≤ B`. -/
theorem fin_card_le_of_inj :
    ∀ {A B : Nat} (f : Fin A → Fin B), (∀ i j : Fin A, f i = f j → i = j) → A ≤ B
  | 0, _, _, _ => Nat.zero_le _
  | _ + 1, 0, f, _ => (f 0).elim0
  | A + 1, B + 1, f, hinj => by
      let lastVal := f (Fin.last A)
      let g : Fin A → Fin B := fun i =>
        if h : (f i.castSucc).val = B then
          have hne : f (Fin.last A) ≠ f i.castSucc := fun e => by
            have heq := hinj _ _ e
            have hv := congrArg Fin.val heq
            simp only [Fin.val_last, Fin.val_castSucc] at hv
            have := i.isLt; omega
          have hlt : lastVal.val < B := by
            have := lastVal.isLt
            have hne' : lastVal.val ≠ B := fun hv => hne (Fin.ext (hv.trans h.symm))
            omega
          ⟨lastVal.val, hlt⟩
        else
          ⟨(f i.castSucc).val, by have := (f i.castSucc).isLt; omega⟩
      have hginj : ∀ i j : Fin A, g i = g j → i = j := by
        intro i j hij
        have hv : (g i).val = (g j).val := congrArg Fin.val hij
        dsimp only [g] at hv
        by_cases hi : (f i.castSucc).val = B
        · by_cases hj : (f j.castSucc).val = B
          · have hfeq : f i.castSucc = f j.castSucc := Fin.ext (hi.trans hj.symm)
            exact Fin.castSucc_inj.mp (hinj _ _ hfeq)
          · simp only [hi, hj, ↓reduceDIte] at hv
            have hfeq : f (Fin.last A) = f j.castSucc := Fin.ext hv
            have heq := hinj _ _ hfeq
            have hv2 := congrArg Fin.val heq
            simp only [Fin.val_last, Fin.val_castSucc] at hv2
            have := j.isLt; omega
        · by_cases hj : (f j.castSucc).val = B
          · simp only [hi, hj, ↓reduceDIte] at hv
            have hfeq : f i.castSucc = f (Fin.last A) := Fin.ext hv
            have heq := hinj _ _ hfeq
            have hv2 := congrArg Fin.val heq
            simp only [Fin.val_last, Fin.val_castSucc] at hv2
            have := i.isLt; omega
          · simp only [hi, hj, ↓reduceDIte] at hv
            have hfeq : f i.castSucc = f j.castSucc := Fin.ext hv
            exact Fin.castSucc_inj.mp (hinj _ _ hfeq)
      exact Nat.succ_le_succ (fin_card_le_of_inj g hginj)

/-! ### Finite Sums, Counts, Products, and Finite Matrices -/

/-- Structural finite sum over `Fin n`. -/
def finSum {R : Type} [Zero R] [Add R] : {n : Nat} → (Fin n → R) → R
  | 0, _ => 0
  | n + 1, f => finSum (fun i : Fin n => f i.castSucc) + f (Fin.last n)

/-- Structural Boolean cardinality counter `|{i : Fin n | p i = true}|`. -/
def finCount {n : Nat} (p : Fin n → Bool) : Nat :=
  finSum (fun i : Fin n => if p i then 1 else 0)

/-- Structural finite product over `Fin n`. -/
def finProd {R : Type} [One R] [Mul R] : {n : Nat} → (Fin n → R) → R
  | 0, _ => 1
  | n + 1, f => finProd (fun i : Fin n => f i.castSucc) * f (Fin.last n)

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

def matFinSum {m n k : Nat} {R : Type} [Zero R] [Add R] (F : Fin k → Mat m n R) : Mat m n R :=
  fun i j => finSum (fun l : Fin k => F l i j)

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

/-- Diagonal `M × M` matrix `diagMat d` with diagonal entries `d : Fin M → R`. -/
def diagMat {M : Nat} {R : Type} [Zero R] (d : Fin M → R) : Mat M M R :=
  fun i j => if i = j then d i else 0

/-- Vector addition over `R`. -/
def vecAdd {R : Type} [CommRingOps R] {n : Nat} (u v : Fin n → R) : Fin n → R :=
  fun i => u i + v i

/-- Scalar-vector multiplication over `R`. -/
def vecScale {R : Type} [CommRingOps R] {n : Nat} (c : R) (v : Fin n → R) : Fin n → R :=
  fun i => c * v i

/-- Standard computational-basis vector `e_k` over `R`. -/
def basisVec {R : Type} [CommRingOps R] {n : Nat} (k : Fin n) : Fin n → R :=
  fun i => if i = k then 1 else 0

/-- Sign map `{false ↦ 1, true ↦ -1}` into any type with `One` and `Neg`. -/
def signR {R : Type} [One R] [Neg R] (b : Bool) : R :=
  if b then -1 else 1

@[simp] theorem signR_false {R : Type} [One R] [Neg R] : (signR false : R) = 1 := rfl
@[simp] theorem signR_true {R : Type} [One R] [Neg R] : (signR true : R) = -1 := rfl

theorem signR_xor {R : Type} [CommRingOps R] (a b : Bool) :
    (signR (xor a b) : R) = signR a * signR b := by
  cases a <;> cases b
  · show (1 : R) = 1 * 1; rw [CommRingOps.one_mul]
  · show (-1 : R) = 1 * -1; rw [CommRingOps.one_mul]
  · show (-1 : R) = -1 * 1; rw [CommRingOps.mul_one]
  · show (1 : R) = -1 * -1; rw [CommRingOps.neg_mul_neg, CommRingOps.one_mul]

theorem signR_sq {R : Type} [CommRingOps R] (b : Bool) : (signR b : R) * signR b = 1 := by
  rw [← signR_xor, Bool.xor_self]
  rfl

theorem signR_not {R : Type} [CommRingOps R] (b : Bool) : (signR (!b) : R) = -signR b := by
  cases b
  · rfl
  · show (1 : R) = -(-1); rw [CommRingOps.neg_neg]

theorem signR_ne {R : Type} [CommRingOps R] {a b : Bool} (h : a ≠ b) :
    (signR a : R) = -signR b := by
  cases a <;> cases b
  · exact absurd rfl h
  · show (1 : R) = -(-1); rw [CommRingOps.neg_neg]
  · rfl
  · exact absurd rfl h

/-- Entrywise integer-to-ring cast for matrices. -/
def intCastMat {R : Type} [CommRingOps R] {m n : Nat} (M : Mat m n Int) : Mat m n R :=
  fun i j => CommRingOps.intCast (M i j)

/-- One-qubit projector `|1⟩⟨1|` over `R`. -/
def proj1 {R : Type} [CommRingOps R] : Mat 2 2 R :=
  fun i j => if i.val = 1 ∧ j.val = 1 then 1 else 0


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

theorem finSum_cast_eq {a b : Nat} (h : a = b) (f : Fin b → R) :
    finSum (fun i : Fin a => f (Fin.cast h i)) = finSum f := by
  subst h; rfl

theorem finSum2_eq (f : Fin 2 → R) : finSum f = f 0 + f 1 := by
  show (0 + f 0) + f 1 = f 0 + f 1
  rw [zero_add]

theorem finSum3_eq (f : Fin 3 → R) : finSum f = f 0 + f 1 + f 2 := by
  show ((0 + f 0) + f 1) + f 2 = f 0 + f 1 + f 2
  rw [zero_add]

theorem finSum4_eq (f : Fin 4 → R) : finSum f = f 0 + f 1 + f 2 + f 3 := by
  show (((0 + f 0) + f 1) + f 2) + f 3 = f 0 + f 1 + f 2 + f 3
  rw [zero_add]

theorem finSum_one (n : Nat) : finSum (fun _ : Fin n => (1 : R)) = natCast n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSum]; rw [ih]; rfl

theorem finSum_intCast {n : Nat} (f : Fin n → Int) :
    intCast (finSum f) = finSum (fun i => (intCast (f i) : R)) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSum]; rw [intCast_add, ih]

end FinSum

section FinSumOrdered

open CommRingOps LinearOrderedCommRing

variable {R : Type} [LinearOrderedCommRing R]

theorem finSum_nonneg {n : Nat} {f : Fin n → R} (h : ∀ i, le 0 (f i)) : le 0 (finSum f) := by
  induction n with
  | zero => exact le_refl 0
  | succ n ih => exact add_nonneg (ih (fun i => h i.castSucc)) (h (Fin.last n))

theorem finSum_le_finSum {n : Nat} {f g : Fin n → R} (h : ∀ i, le (f i) (g i)) :
    le (finSum f) (finSum g) := by
  induction n with
  | zero => exact le_refl 0
  | succ n ih => exact add_le_add_ord (ih (fun i => h i.castSucc)) (h (Fin.last n))

theorem finSum_nonneg_single_le {n : Nat} (f : Fin n → R)
    (hnn : ∀ i : Fin n, le 0 (f i)) (i0 : Fin n) :
    le (f i0) (finSum f) := by
  have hpt : ∀ i : Fin n, le (if i = i0 then f i0 else 0) (f i) := fun i => by
    by_cases h : i = i0
    · subst h; simp only [↓reduceIte]; exact le_refl _
    · simp only [h, ↓reduceIte]; exact hnn i
  rw [← finSum_single i0 (f i0)]
  exact finSum_le_finSum hpt

/-- Constructive Cauchy-Schwarz inequality over any `LinearOrderedCommRing R`
    (via Lagrange's double-sum square identity). -/
theorem finSum_cauchy_schwarz {n : Nat} (a b : Fin n → R) :
    le (finSum (fun i => a i * b i) * finSum (fun i => a i * b i))
       (finSum (fun i => a i * a i) * finSum (fun i => b i * b i)) := by
  let S_aa := finSum (fun i => a i * a i)
  let S_bb := finSum (fun i => b i * b i)
  let S_ab := finSum (fun i => a i * b i)
  let D := S_aa * S_bb - S_ab * S_ab
  have hterm : ∀ i j : Fin n,
      (a i * b j - a j * b i) * (a i * b j - a j * b i) =
        ((a i * a i) * (b j * b j) + (a j * a j) * (b i * b i)) -
        ((a i * b i) * (a j * b j) + (a i * b i) * (a j * b j)) := by
    intro i j
    have h1 : (a i * b j) * (a i * b j) = (a i * a i) * (b j * b j) := by
      rw [mul_assoc, mul_left_comm (b j) (a i) (b j), ← mul_assoc]
    have h2 : (a j * b i) * (a j * b i) = (a j * a j) * (b i * b i) := by
      rw [mul_assoc, mul_left_comm (b i) (a j) (b i), ← mul_assoc]
    have h3 : (a i * b j) * (a j * b i) = (a i * b i) * (a j * b j) := by
      rw [mul_assoc, mul_comm (b j) (a j * b i), ← mul_assoc, mul_comm (a j) (b i),
          ← mul_assoc, mul_assoc (a i * b i) (a j) (b j)]
    have h4 : (a j * b i) * (a i * b j) = (a i * b i) * (a j * b j) := by
      rw [mul_comm, h3]
    rw [sub_mul, mul_sub, mul_sub, h1, h2, h3, h4]
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
        neg_add_distrib, neg_neg, neg_add_distrib, add_assoc]
    let x := (a i * a i) * (b j * b j)
    let y := (a j * a j) * (b i * b i)
    let z := -((a i * b i) * (a j * b j))
    change x + (z + (z + y)) = (x + y) + (z + z)
    rw [add_comm z y, add_left_comm z y z, ← add_assoc]
  have hsum1 : finSum (fun i : Fin n => finSum (fun j : Fin n => (a i * a i) * (b j * b j))) =
      S_aa * S_bb := by
    rw [finSum_congr (fun i => finSum_mul_left (a i * a i) (fun j => b j * b j)), finSum_mul_right]
  have hsum2 : finSum (fun i : Fin n => finSum (fun j : Fin n => (a j * a j) * (b i * b i))) =
      S_aa * S_bb := by
    rw [finSum_comm]
    exact hsum1
  have hsum3 : finSum (fun i : Fin n => finSum (fun j : Fin n => (a i * b i) * (a j * b j))) =
      S_ab * S_ab := by
    rw [finSum_congr (fun i => finSum_mul_left (a i * b i) (fun j => a j * b j)), finSum_mul_right]
  have hlag : finSum (fun i : Fin n => finSum (fun j : Fin n =>
      (a i * b j - a j * b i) * (a i * b j - a j * b i))) = D + D := by
    rw [finSum_congr (fun i => finSum_congr (fun j => hterm i j)),
        finSum_congr (fun i => finSum_sub _ _), finSum_sub,
        finSum_congr (fun i => finSum_add _ _), finSum_add,
        finSum_congr (fun i => finSum_add _ _), finSum_add,
        hsum1, hsum2, hsum3]
    show (S_aa * S_bb + S_aa * S_bb) - (S_ab * S_ab + S_ab * S_ab) =
      (S_aa * S_bb - S_ab * S_ab) + (S_aa * S_bb - S_ab * S_ab)
    rw [sub_eq_add_neg, sub_eq_add_neg, neg_add_distrib, add_add_add_comm]
  have h2D : le 0 (D + D) := by
    rw [← hlag]
    exact finSum_nonneg (fun i => finSum_nonneg (fun j => mul_self_nonneg _))
  have hD : le 0 D := by
    rcases lt_trichotomy 0 D with hpos | hzero | hneg
    · exact Or.inl hpos
    · exact Or.inr hzero
    · exfalso
      have hsum_neg : D + D < 0 := by
        have := (neg_pos_iff D).mpr hneg
        have hp := add_pos this this
        rw [← neg_add_distrib, neg_pos_iff] at hp
        exact hp
      exact lt_irrefl 0 (lt_of_le_of_lt h2D hsum_neg)
  exact (le_iff_sub_nonneg _ _).mpr hD

end FinSumOrdered

section FinSumIntNat

theorem finSum_int_nonneg {n : Nat} {f : Fin n → Int} (h : ∀ i : Fin n, 0 ≤ f i) :
    0 ≤ finSum f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
      simp only [finSum]
      have h1 := ih (fun i => h i.castSucc)
      have h2 := h (Fin.last n)
      omega

theorem finSum_int_le_of_le {n : Nat} {f g : Fin n → Int} (h : ∀ i : Fin n, f i ≤ g i) :
    finSum f ≤ finSum g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
      simp only [finSum]
      have h1 := ih (fun i => h i.castSucc)
      have h2 := h (Fin.last n)
      omega

theorem finSum_int_elem_le {n : Nat} (f : Fin n → Int) (hf : ∀ i : Fin n, 0 ≤ f i) (i0 : Fin n) :
    f i0 ≤ finSum f := by
  induction n with
  | zero => exact Fin.elim0 i0
  | succ n ih =>
      simp only [finSum]
      refine Fin.lastCases ?_ ?_ i0
      · have h1 := finSum_int_nonneg (fun i : Fin n => hf i.castSucc)
        omega
      · intro j
        have h1 := ih (fun i => f i.castSucc) (fun i => hf i.castSucc) j
        have h2 := hf (Fin.last n)
        omega

theorem finSum_intAbs_le :
    {m : Nat} → (f : Fin m → Int) → intAbs (finSum f) ≤ finSum (fun i => intAbs (f i))
  | 0, _ => Int.le_refl 0
  | m + 1, f => by
      simp only [finSum]
      have htri := intAbs_add_le (finSum (fun i : Fin m => f i.castSucc)) (f (Fin.last m))
      have hih := finSum_intAbs_le (fun i : Fin m => f i.castSucc)
      omega

theorem finSum_nat_zero {n : Nat} : finSum (fun _ : Fin n => (0 : Nat)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finSum, ih]

theorem finSum_nat_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  rw [funext h]

theorem finSum_nat_eq_zero {n : Nat} {f : Fin n → Nat} (h : ∀ i, f i = 0) :
    finSum f = 0 := by
  rw [finSum_nat_congr h, finSum_nat_zero]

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
  | zero => simp [finSum, finSum_nat_zero]
  | succ m ih =>
      simp only [finSum]
      rw [ih (fun i j => f i.castSucc j), ← finSum_nat_add]

/-- Sum of a constant `v` across `Fin n` equals `n * v`. -/
theorem finSum_nat_const (n v : Nat) : finSum (fun _ : Fin n => v) = n * v := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
      simp only [finSum, ih]
      rw [Nat.succ_mul]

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
      · rw [finSum_nat_eq_zero (fun i => by simp [Fin.castSucc_ne_last i])]
        simp
      · intro j
        have hne : Fin.last n ≠ j.castSucc := (Fin.castSucc_ne_last j).symm
        simp only [hne, ↓reduceIte, Nat.add_zero]
        rw [finSum_nat_congr (g := fun i : Fin n => if i = j then v else 0)
          (fun i => by simp [Fin.castSucc_inj])]
        exact ih j

theorem finSum_nat_single_right {n : Nat} (k : Fin n) (v : Nat) :
    finSum (fun i : Fin n => if k = i then v else 0) = v := by
  rw [finSum_nat_congr (g := fun i : Fin n => if i = k then v else 0)
    (fun i => by
      by_cases h : i = k
      · subst h; simp
      · simp [h, Ne.symm h])]
  exact finSum_nat_single k v

theorem finSum_nat_eq_single {n : Nat} (k : Fin n) {f : Fin n → Nat}
    (h : ∀ i, i ≠ k → f i = 0) : finSum f = f k := by
  rw [finSum_nat_congr (g := fun i => if i = k then f k else 0)
    (fun i => by by_cases hi : i = k <;> simp [hi, h i])]
  exact finSum_nat_single k (f k)

theorem finSum_nat_split {m n : Nat} (f : Fin (m + n) → Nat) :
    finSum f =
      finSum (fun i : Fin m => f (Fin.castAdd n i)) +
      finSum (fun j : Fin n => f (Fin.natAdd m j)) := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
      change finSum (fun k : Fin (m + n) => f k.castSucc) + f (Fin.last (m + n)) =
        finSum (fun i : Fin m => f (Fin.castAdd (n + 1) i)) +
        (finSum (fun j : Fin n => f (Fin.natAdd m j.castSucc)) + f (Fin.natAdd m (Fin.last n)))
      have h1 := ih (fun k : Fin (m + n) => f k.castSucc)
      have hc : (fun i : Fin m => f (Fin.castAdd n i).castSucc) =
          (fun i : Fin m => f (Fin.castAdd (n + 1) i)) := funext (fun i => by congr 1)
      have hn : (fun j : Fin n => f (Fin.natAdd m j).castSucc) =
          (fun j : Fin n => f (Fin.natAdd m j.castSucc)) := funext (fun j => by congr 1)
      have hlast : Fin.last (m + n) = Fin.natAdd m (Fin.last n) := by ext; simp
      rw [h1, hc, hn, hlast]
      omega

theorem finSum_nat_cast_eq {a b : Nat} (h : a = b) (f : Fin b → Nat) :
    finSum (fun i : Fin a => f (Fin.cast h i)) = finSum f := by
  subst h; rfl

theorem finSum_nat_mod_congr {n k : Nat} {f g : Fin n → Nat}
    (h : ∀ i, f i % k = g i % k) : finSum f % k = finSum g % k := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [finSum]
      rw [Nat.add_mod, ih (fun i => h i.castSucc), h (Fin.last n), ← Nat.add_mod]

theorem finSum_nat_bijection {n : Nat} (f g : Fin n → Fin n)
    (hleft : ∀ i, g (f i) = i) (hright : ∀ j, f (g j) = j)
    (val : Fin n → Nat) :
    finSum (fun i => val (f i)) = finSum val := by
  calc finSum (fun i => val (f i))
      = finSum (fun i => finSum (fun j => if j = f i then val j else 0)) := by
          apply finSum_nat_congr; intro i
          rw [finSum_nat_congr (g := fun j => if j = f i then val (f i) else 0)
            (fun j => by by_cases hj : j = f i <;> simp [hj])]
          exact (finSum_nat_single (f i) (val (f i))).symm
    _ = finSum (fun j => finSum (fun i => if j = f i then val j else 0)) :=
          finSum_nat_comm _
    _ = finSum (fun j => finSum (fun i => if i = g j then val j else 0)) := by
          apply finSum_nat_congr; intro j
          apply finSum_nat_congr; intro i
          have hiff : j = f i ↔ i = g j :=
            ⟨fun h => by rw [h, hleft], fun h => by rw [h, hright]⟩
          by_cases h : i = g j
          · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
          · have h' : j ≠ f i := fun hc => h (hiff.mp hc)
            rw [ite_eq_right h', ite_eq_right h]
    _ = finSum val := by
          apply finSum_nat_congr; intro j
          exact finSum_nat_single (g j) (val j)

theorem finSum_nat_exists_pos :
    ∀ {n : Nat} (f : Fin n → Nat), 0 < finSum f → ∃ i : Fin n, 0 < f i
  | 0, _, h => by simp [finSum] at h
  | n + 1, f, h => by
      simp only [finSum] at h
      by_cases hlast : 0 < f (Fin.last n)
      · exact ⟨Fin.last n, hlast⟩
      · have hpre : 0 < finSum (fun i : Fin n => f i.castSucc) := by omega
        obtain ⟨i0, hi0⟩ := finSum_nat_exists_pos (fun i : Fin n => f i.castSucc) hpre
        exact ⟨i0.castSucc, hi0⟩

theorem finSum_indicator_le_one {n : Nat} {P : Fin n → Prop} [DecidablePred P]
    (huniq : ∀ a b, P a → P b → a = b) :
    finSum (fun i : Fin n => if P i then 1 else 0) ≤ 1 := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
      simp only [finSum]
      by_cases hlast : P (Fin.last n)
      · have hzero : finSum (fun i : Fin n => if P i.castSucc then 1 else 0) = 0 := by
          apply finSum_nat_eq_zero; intro i
          have hni : ¬ P i.castSucc := fun hi =>
            Fin.castSucc_ne_last i (huniq i.castSucc (Fin.last n) hi hlast)
          simp [hni]
        simp [hlast, hzero]
      · have hprev := ih (P := fun i : Fin n => P i.castSucc)
          (fun a b ha hb => Fin.castSucc_inj.mp (huniq a.castSucc b.castSucc ha hb))
        simp [hlast, hprev]

end FinSumIntNat

/-! ### Boolean Cardinality Counting (`finCount`) & Finite Products (`finProd`) -/

section FinCount

theorem finCount_zero (p : Fin 0 → Bool) : finCount p = 0 := rfl

theorem finCount_succ {n : Nat} (p : Fin (n + 1) → Bool) :
    finCount p = finCount (fun i : Fin n => p i.castSucc) + (if p (Fin.last n) then 1 else 0) := rfl

theorem finCount_congr {n : Nat} {p q : Fin n → Bool} (h : ∀ i, p i = q i) :
    finCount p = finCount q := by
  rw [funext h]

theorem finCount_le {n : Nat} (p : Fin n → Bool) : finCount p ≤ n := by
  calc finCount p
      ≤ finSum (fun _ : Fin n => (1 : Nat)) := finSum_nat_le (fun i => by cases p i <;> decide)
    _ = n := by rw [finSum_nat_const, Nat.mul_one]

theorem finCount_compl {n : Nat} (p : Fin n → Bool) :
    finCount (fun i => !(p i)) + finCount p = n := by
  unfold finCount
  rw [← finSum_nat_add]
  calc finSum (fun i : Fin n => (if !(p i) then 1 else 0) + (if p i then 1 else 0))
      = finSum (fun _ : Fin n => (1 : Nat)) :=
          finSum_nat_congr (fun i => by cases p i <;> rfl)
    _ = n := by rw [finSum_nat_const, Nat.mul_one]

theorem finCount_add_compl {n : Nat} (p : Fin n → Bool) :
    finCount p + finCount (fun i => !(p i)) = n := by
  rw [Nat.add_comm, finCount_compl]

theorem finCount_const_true (n : Nat) : finCount (fun _ : Fin n => true) = n := by
  unfold finCount; simp [finSum_nat_const]

theorem finCount_const_false (n : Nat) : finCount (fun _ : Fin n => false) = 0 := by
  unfold finCount; simp [finSum_nat_zero]

theorem finCount_eq_zero_iff : {n : Nat} → (p : Fin n → Bool) →
    (finCount p = 0 ↔ ∀ i : Fin n, p i = false)
  | 0, _ => ⟨fun _ i => i.elim0, fun _ => rfl⟩
  | n + 1, p => by
      simp only [finCount_succ]
      have ih := finCount_eq_zero_iff (fun i : Fin n => p i.castSucc)
      constructor
      · intro h0 i
        refine Fin.lastCases ?_ ?_ i
        · cases hp : p (Fin.last n)
          · rfl
          · simp [hp] at h0
        · intro j
          have hj0 : finCount (fun k : Fin n => p k.castSucc) = 0 := by
            cases p (Fin.last n) <;> simp at h0 <;> omega
          exact ih.mp hj0 j
      · intro hall
        rw [ih.mpr (fun j => hall j.castSucc), hall (Fin.last n)]
        rfl

theorem finCount_eq_card_of_forall_true {n : Nat} (p : Fin n → Bool)
    (h : ∀ i : Fin n, p i = true) : finCount p = n := by
  rw [finCount_congr h, finCount_const_true]

theorem finCount_mono {n : Nat} {p q : Fin n → Bool}
    (h : ∀ i : Fin n, p i = true → q i = true) : finCount p ≤ finCount q := by
  apply finSum_nat_le; intro i
  cases hp : p i with
  | false => exact Nat.zero_le _
  | true => rw [h i hp]; exact Nat.le_refl 1

theorem exists_true_of_finCount_pos : {n : Nat} → {p : Fin n → Bool} →
    0 < finCount p → ∃ i : Fin n, p i = true
  | 0, _, h => absurd h (Nat.lt_irrefl 0)
  | n + 1, p, h => by
      simp only [finCount_succ] at h
      cases hp : p (Fin.last n)
      · rw [hp] at h
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h
        obtain ⟨j, hj⟩ := exists_true_of_finCount_pos h
        exact ⟨j.castSucc, hj⟩
      · exact ⟨Fin.last n, hp⟩

theorem exists_false_of_finCount_lt {n : Nat} {p : Fin n → Bool}
    (h : finCount p < n) : ∃ i : Fin n, p i = false := by
  have hc := finCount_compl p
  have hpos : 0 < finCount (fun i => !(p i)) := by omega
  obtain ⟨i, hi⟩ := exists_true_of_finCount_pos hpos
  refine ⟨i, ?_⟩
  cases hpi : p i with
  | false => rfl
  | true => rw [hpi] at hi; exact absurd hi (by decide)

theorem finCount_single {n : Nat} (k : Fin n) :
    finCount (fun i : Fin n => decide (i = k)) = 1 := by
  unfold finCount
  rw [finSum_nat_congr (g := fun i : Fin n => if i = k then 1 else 0)
    (fun i => by by_cases h : i = k <;> simp [h])]
  exact finSum_nat_single k 1

theorem finSum_indicator_eq_natCast_finCount {R : Type} [CommRingOps R] :
    ∀ {n : Nat} (p : Fin n → Bool),
      finSum (fun i : Fin n => if p i then (1 : R) else 0) = CommRingOps.natCast (finCount p)
  | 0, _ => rfl
  | n + 1, p => by
      simp only [finSum, finCount_succ, CommRingOps.natCast_add]
      rw [finSum_indicator_eq_natCast_finCount (fun i : Fin n => p i.castSucc)]
      cases p (Fin.last n) <;> simp [CommRingOps.natCast_zero, CommRingOps.natCast_one]

end FinCount

section FinProdComb

open CommRingOps

theorem finProd_zero {R : Type} [One R] [Mul R] (f : Fin 0 → R) : finProd f = 1 := rfl

theorem finProd_succ {R : Type} [One R] [Mul R] {n : Nat} (f : Fin (n + 1) → R) :
    finProd f = finProd (fun i : Fin n => f i.castSucc) * f (Fin.last n) := rfl

theorem finProd_congr {R : Type} [One R] [Mul R] {n : Nat} {f g : Fin n → R}
    (h : ∀ i, f i = g i) : finProd f = finProd g := by
  rw [funext h]

theorem finProd_cast_eq {R : Type} [One R] [Mul R] {a b : Nat} (h : a = b) (f : Fin b → R) :
    finProd (fun i : Fin a => f (Fin.cast h i)) = finProd f := by
  subst h; rfl

theorem finProd_ones {R : Type} [CommRingOps R] {n : Nat} :
    finProd (fun _ : Fin n => (1 : R)) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finProd, ih, mul_one]

theorem finProd_mul {R : Type} [CommRingOps R] {n : Nat} (f g : Fin n → R) :
    finProd (fun i => f i * g i) = finProd f * finProd g := by
  induction n with
  | zero => exact (one_mul 1).symm
  | succ n ih =>
      simp only [finProd]
      rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
      calc (finProd (fun i : Fin n => f i.castSucc) * finProd (fun i : Fin n => g i.castSucc)) *
              (f (Fin.last n) * g (Fin.last n))
          = finProd (fun i : Fin n => f i.castSucc) *
              (finProd (fun i : Fin n => g i.castSucc) * (f (Fin.last n) * g (Fin.last n))) :=
              mul_assoc _ _ _
        _ = finProd (fun i : Fin n => f i.castSucc) *
              (f (Fin.last n) * (finProd (fun i : Fin n => g i.castSucc) * g (Fin.last n))) := by
              rw [mul_left_comm (finProd (fun i : Fin n => g i.castSucc)) (f (Fin.last n))]
        _ = _ := (mul_assoc _ _ _).symm

theorem finProd_succ_front {R : Type} [CommRingOps R] :
    ∀ {n : Nat} (f : Fin (n + 1) → R),
      finProd f = f 0 * finProd (fun i : Fin n => f i.succ)
  | 0, f => by
      show (1 : R) * f (Fin.last 0) = f 0 * 1
      rw [one_mul, mul_one]; rfl
  | n + 1, f => by
      change finProd (fun i : Fin (n + 1) => f i.castSucc) * f (Fin.last (n + 1)) =
        f 0 * (finProd (fun i : Fin n => f i.castSucc.succ) * f (Fin.last n).succ)
      rw [finProd_succ_front (fun i : Fin (n + 1) => f i.castSucc)]
      have h0 : ((0 : Fin (n + 1)).castSucc : Fin (n + 2)) = 0 := rfl
      have hcs : ∀ i : Fin n, (i.succ.castSucc : Fin (n + 2)) = i.castSucc.succ := fun _ => rfl
      have hlast : (Fin.last (n + 1) : Fin (n + 2)) = (Fin.last n).succ := rfl
      rw [h0, hlast, mul_assoc, finProd_congr (fun i => congrArg f (hcs i))]

theorem finProd_split {R : Type} [CommRingOps R] {m n : Nat} (f : Fin (m + n) → R) :
    finProd f = finProd (fun i : Fin m => f (Fin.castAdd n i)) *
      finProd (fun j : Fin n => f (Fin.natAdd m j)) := by
  induction n with
  | zero => show finProd f = finProd _ * 1; rw [mul_one]; rfl
  | succ n ih =>
      show finProd (fun i : Fin (m + n) => f i.castSucc) * f (Fin.last (m + n)) = _
      rw [ih (fun i => f i.castSucc)]
      simp only [finProd, mul_assoc]
      rfl

private theorem finProd_replace_mul {R : Type} [CommRingOps R] :
    {n : Nat} → (f : Fin n → R) → (k : Fin n) → (c d : R) →
    finProd (fun i => if i = k then c else f i) * d =
    finProd (fun i => if i = k then d else f i) * c
  | 0, _, k, _, _ => k.elim0
  | n + 1, f, k, c, d => by
      simp only [finProd]
      refine Fin.lastCases ?_ (fun j => ?_) k
      · simp only [↓reduceIte]
        have h1 : (fun i : Fin n => if i.castSucc = Fin.last n then c else f i.castSucc) =
            (fun i : Fin n => f i.castSucc) := funext fun i => by simp [Fin.castSucc_ne_last i]
        have h2 : (fun i : Fin n => if i.castSucc = Fin.last n then d else f i.castSucc) =
            (fun i : Fin n => f i.castSucc) := funext fun i => by simp [Fin.castSucc_ne_last i]
        rw [h1, h2, mul_assoc, mul_comm c d, ← mul_assoc]
      · simp only [(Fin.castSucc_ne_last j).symm, ↓reduceIte]
        have h1 : (fun i : Fin n => if i.castSucc = j.castSucc then c else f i.castSucc) =
            (fun i : Fin n => if i = j then c else f i.castSucc) :=
          funext fun i => by simp [Fin.castSucc_inj]
        have h2 : (fun i : Fin n => if i.castSucc = j.castSucc then d else f i.castSucc) =
            (fun i : Fin n => if i = j then d else f i.castSucc) :=
          funext fun i => by simp [Fin.castSucc_inj]
        rw [h1, h2]
        have ih := finProd_replace_mul (fun i : Fin n => f i.castSucc) j c d
        calc (finProd (fun i => if i = j then c else f i.castSucc) * f (Fin.last n)) * d
            = (finProd (fun i => if i = j then c else f i.castSucc) * d) * f (Fin.last n) := by
              rw [mul_assoc, mul_comm (f (Fin.last n)) d, ← mul_assoc]
          _ = (finProd (fun i => if i = j then d else f i.castSucc) * c) * f (Fin.last n) := by
              rw [ih]
          _ = (finProd (fun i => if i = j then d else f i.castSucc) * f (Fin.last n)) * c := by
              rw [mul_assoc, mul_comm c (f (Fin.last n)), ← mul_assoc]

private theorem finProd_swap_last {R : Type} [CommRingOps R] {n : Nat}
    (f : Fin (n + 1) → R) (p : Fin (n + 1)) :
    finProd (fun i => f (swapFin p (Fin.last n) i)) = finProd f := by
  refine Fin.lastCases ?_ (fun j => ?_) p
  · apply finProd_congr; intro i
    unfold swapFin
    by_cases h : i = Fin.last n
    · subst h; simp
    · simp [h]
  · simp only [finProd]
    have hlast : swapFin j.castSucc (Fin.last n) (Fin.last n) = j.castSucc := by
      unfold swapFin; simp [(Fin.castSucc_ne_last j).symm]
    have hpre : (fun i : Fin n => f (swapFin j.castSucc (Fin.last n) i.castSucc)) =
        (fun i : Fin n => if i = j then f (Fin.last n) else f i.castSucc) := by
      funext i; unfold swapFin
      by_cases hij : i = j
      · subst hij; simp
      · have hne1 : i.castSucc ≠ j.castSucc := fun h => hij (Fin.castSucc_inj.mp h)
        simp [hij, hne1, Fin.castSucc_ne_last i]
    rw [hlast, hpre]
    have hrep := finProd_replace_mul (fun i : Fin n => f i.castSucc) j (f (Fin.last n)) (f j.castSucc)
    have hsame : (fun i : Fin n => if i = j then f j.castSucc else f i.castSucc) =
        (fun i : Fin n => f i.castSucc) := funext fun i => by by_cases hij : i = j <;> simp [hij]
    rw [hsame] at hrep
    exact hrep

/-- Bijection invariance of `finProd` over any `CommRingOps R` (`Classical.choice`-free). -/
theorem finProd_bijection {R : Type} [CommRingOps R] :
    {n : Nat} → (π πInv : Fin n → Fin n) →
    (∀ i, πInv (π i) = i) → (∀ j, π (πInv j) = j) →
    (f : Fin n → R) →
    finProd (fun i => f (π i)) = finProd f
  | 0, _, _, _, _, _ => rfl
  | n + 1, π, πInv, hleft, hright, f => by
      let p : Fin (n + 1) := π (Fin.last n)
      let σ : Fin (n + 1) → Fin (n + 1) := swapFin p (Fin.last n)
      let π1 : Fin (n + 1) → Fin (n + 1) := fun i => σ (π i)
      let π1Inv : Fin (n + 1) → Fin (n + 1) := fun j => πInv (σ j)
      have hπ1_last : π1 (Fin.last n) = Fin.last n := by dsimp [π1, σ, p, swapFin]; simp
      have hπ1_left : ∀ i, π1Inv (π1 i) = i := fun i => by
        dsimp [π1, π1Inv, σ]; rw [swapFin_involutive, hleft]
      have hπ1_right : ∀ j, π1 (π1Inv j) = j := fun j => by
        dsimp [π1, π1Inv, σ]; rw [hright, swapFin_involutive]
      have hπ1_lt : ∀ i : Fin n, (π1 i.castSucc).val < n := fun i => by
        have hne : π1 i.castSucc ≠ Fin.last n := fun h => by
          have h1 := congrArg π1Inv h
          rw [hπ1_left, ← hπ1_last, hπ1_left] at h1
          exact Fin.castSucc_ne_last i h1
        have hlt := (π1 i.castSucc).isLt
        have hne_val : (π1 i.castSucc).val ≠ n := fun hv => hne (Fin.ext hv)
        omega
      have hπ1Inv_lt : ∀ j : Fin n, (π1Inv j.castSucc).val < n := fun j => by
        have hne : π1Inv j.castSucc ≠ Fin.last n := fun h => by
          have h1 := congrArg π1 h
          rw [hπ1_right, hπ1_last] at h1
          exact Fin.castSucc_ne_last j h1
        have hlt := (π1Inv j.castSucc).isLt
        have hne_val : (π1Inv j.castSucc).val ≠ n := fun hv => hne (Fin.ext hv)
        omega
      let ρ : Fin n → Fin n := fun i => ⟨(π1 i.castSucc).val, hπ1_lt i⟩
      let ρInv : Fin n → Fin n := fun j => ⟨(π1Inv j.castSucc).val, hπ1Inv_lt j⟩
      have hρ_cast : ∀ i : Fin n, (ρ i).castSucc = π1 i.castSucc := fun _ => Fin.ext rfl
      have hρInv_cast : ∀ j : Fin n, (ρInv j).castSucc = π1Inv j.castSucc := fun _ => Fin.ext rfl
      have hρ_left : ∀ i, ρInv (ρ i) = i := fun i =>
        Fin.castSucc_inj.mp (by rw [hρInv_cast, hρ_cast, hπ1_left])
      have hρ_right : ∀ j, ρ (ρInv j) = j := fun j =>
        Fin.castSucc_inj.mp (by rw [hρ_cast, hρInv_cast, hπ1_right])
      let b : Fin (n + 1) → R := fun j => f (σ j)
      have hf_eq : (fun r : Fin (n + 1) => f (π r)) = (fun r : Fin (n + 1) => b (π1 r)) :=
        funext fun r => by dsimp [b, π1, σ]; rw [swapFin_involutive]
      rw [hf_eq]
      simp only [finProd, hπ1_last]
      have hpre : (fun r : Fin n => b (π1 r.castSucc)) = (fun r : Fin n => b (ρ r).castSucc) :=
        funext fun r => by rw [hρ_cast]
      rw [hpre, finProd_bijection ρ ρInv hρ_left hρ_right (fun j : Fin n => b j.castSucc)]
      change finProd b = finProd f
      exact finProd_swap_last f p

theorem finProd_nat_split {m n : Nat} (f : Fin (m + n) → Nat) :
    finProd f = finProd (fun i : Fin m => f (Fin.castAdd n i)) *
      finProd (fun j : Fin n => f (Fin.natAdd m j)) := by
  induction n with
  | zero => simp [finProd]
  | succ n ih =>
      show finProd (fun i : Fin (m + n) => f i.castSucc) * f (Fin.last (m + n)) = _
      rw [ih (fun i => f i.castSucc)]
      simp only [finProd, Nat.mul_assoc]
      rfl

theorem finProd_nat_ones {n : Nat} : finProd (fun _ : Fin n => (1 : Nat)) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finProd, ih]

theorem finProd_nat_const {n : Nat} (c : Nat) : finProd (fun _ : Fin n => c) = c ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finProd, ih, Nat.pow_succ]

theorem finProd_nat_pos {n : Nat} {f : Fin n → Nat} (h : ∀ i, 0 < f i) : 0 < finProd f := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos (ih (fun i => h i.castSucc)) (h (Fin.last n))

theorem finProd_nat_le {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    finProd f ≤ finProd g := by
  induction n with
  | zero => exact Nat.le_refl 1
  | succ n ih => exact Nat.mul_le_mul (ih (fun i => h i.castSucc)) (h (Fin.last n))

theorem finProd_int_nonneg {n : Nat} {f : Fin n → Int} (h : ∀ i, 0 ≤ f i) :
    0 ≤ finProd f := by
  induction n with
  | zero => show (0 : Int) ≤ 1; omega
  | succ n ih =>
      simp only [finProd]
      exact Int.mul_nonneg (ih (fun i => h i.castSucc)) (h (Fin.last n))

theorem finProd_int_le_finProd {n : Nat} {f g : Fin n → Int}
    (hf : ∀ i, 0 ≤ f i) (hle : ∀ i, f i ≤ g i) :
    finProd f ≤ finProd g := by
  induction n with
  | zero => exact Int.le_refl 1
  | succ n ih =>
      simp only [finProd]
      have h1 := ih (fun i => hf i.castSucc) (fun i => hle i.castSucc)
      have h2 := hle (Fin.last n)
      have hp1 : 0 ≤ finProd (fun i : Fin n => f i.castSucc) :=
        finProd_int_nonneg (fun i => hf i.castSucc)
      have hp2 : 0 ≤ g (Fin.last n) := Int.le_trans (hf (Fin.last n)) h2
      calc finProd (fun i : Fin n => f i.castSucc) * f (Fin.last n)
          ≤ finProd (fun i : Fin n => f i.castSucc) * g (Fin.last n) :=
            Int.mul_le_mul_of_nonneg_left h2 hp1
        _ ≤ finProd (fun i : Fin n => g i.castSucc) * g (Fin.last n) :=
            Int.mul_le_mul_of_nonneg_right h1 hp2

theorem finProd_in_unit_interval {R : Type} [LinearOrderedCommRing R] :
    ∀ {K : Nat} (q : Fin K → R),
      (∀ k : Fin K, LinearOrderedCommRing.le 0 (q k)) →
      (∀ k : Fin K, LinearOrderedCommRing.le (q k) 1) →
      LinearOrderedCommRing.le 0 (finProd q) ∧ LinearOrderedCommRing.le (finProd q) 1
  | 0, _, _, _ => ⟨Or.inl LinearOrderedCommRing.zero_lt_one, LinearOrderedCommRing.le_refl 1⟩
  | K + 1, q, h0, h1 => by
      obtain ⟨ih0, ih1⟩ := finProd_in_unit_interval (fun i : Fin K => q i.castSucc)
        (fun i => h0 i.castSucc) (fun i => h1 i.castSucc)
      have hm := mul_le_mul_of_nonneg_left ih0 (h1 (Fin.last K))
      rw [mul_one] at hm
      exact ⟨LinearOrderedCommRing.mul_nonneg ih0 (h0 (Fin.last K)),
        LinearOrderedCommRing.le_trans hm ih1⟩

end FinProdComb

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

theorem matAdd_comm {m n : Nat} (A B : Mat m n R) : matAdd A B = matAdd B A :=
  funext (fun i => funext (fun j => add_comm (A i j) (B i j)))

theorem matAdd_zero_right {m n : Nat} (A : Mat m n R) : matAdd A (matZero m n) = A :=
  funext (fun i => funext (fun j => add_zero (A i j)))

theorem transpose_matAdd {m n : Nat} (A B : Mat m n R) :
    transpose (matAdd A B) = matAdd (transpose A) (transpose B) := rfl

theorem matScale_one {m n : Nat} (A : Mat m n R) : matScale (1 : R) A = A :=
  funext (fun i => funext (fun j => one_mul (A i j)))

theorem matScale_scale {m n : Nat} (a b : R) (A : Mat m n R) :
    matScale a (matScale b A) = matScale (a * b) A :=
  funext (fun i => funext (fun j => (mul_assoc a b (A i j)).symm))

theorem matScale_add {m n : Nat} (c : R) (A B : Mat m n R) :
    matScale c (matAdd A B) = matAdd (matScale c A) (matScale c B) :=
  funext (fun i => funext (fun j => left_distrib c (A i j) (B i j)))

theorem matScale_sub {m n : Nat} (c : R) (A B : Mat m n R) :
    matScale c (matSub A B) = matSub (matScale c A) (matScale c B) :=
  funext (fun i => funext (fun j => mul_sub c (A i j) (B i j)))

theorem matMul_neg_left {m k n : Nat} (A : Mat m k R) (B : Mat k n R) :
    matMul (matNeg A) B = matNeg (matMul A B) := by
  funext i j
  simp only [matMul, matNeg, ← finSum_neg]
  exact finSum_congr (fun l => neg_mul _ _)

theorem matMul_neg_right {m k n : Nat} (A : Mat m k R) (B : Mat k n R) :
    matMul A (matNeg B) = matNeg (matMul A B) := by
  funext i j
  simp only [matMul, matNeg, ← finSum_neg]
  exact finSum_congr (fun l => mul_neg _ _)

theorem matTrace_add {n : Nat} (A B : Mat n n R) :
    matTrace (matAdd A B) = matTrace A + matTrace B :=
  finSum_add (fun i => A i i) (fun i => B i i)

theorem matTrace_sub {n : Nat} (A B : Mat n n R) :
    matTrace (matSub A B) = matTrace A - matTrace B :=
  finSum_sub (fun i => A i i) (fun i => B i i)

theorem matTrace_scale {n : Nat} (c : R) (A : Mat n n R) :
    matTrace (matScale c A) = c * matTrace A :=
  finSum_mul_left c (fun i => A i i)

theorem matTrace_matId (n : Nat) : matTrace (matId n (R := R)) = natCast n := by
  unfold matTrace matId; simp only [↓reduceIte]; exact finSum_one n

theorem matTrace_transpose {n : Nat} (A : Mat n n R) : matTrace (transpose A) = matTrace A := rfl

theorem matTrace_matFinSum {n k : Nat} (F : Fin k → Mat n n R) :
    matTrace (matFinSum F) = finSum (fun l => matTrace (F l)) := finSum_comm _

@[simp] theorem intCastMat_id {n : Nat} : intCastMat (matId n) = (matId n : Mat n n R) := by
  funext i j
  simp only [intCastMat, matId]
  by_cases h : i = j <;> simp [h, intCast_one, intCast_zero]

theorem intCastMat_scale {m n : Nat} (c : Int) (M : Mat m n Int) :
    intCastMat (matScale c M) = matScale (intCast c) (intCastMat M : Mat m n R) :=
  funext (fun i => funext (fun j => intCast_mul c (M i j)))

theorem intCastMat_mul {m k n : Nat} (A : Mat m k Int) (B : Mat k n Int) :
    intCastMat (matMul A B) = matMul (intCastMat A : Mat m k R) (intCastMat B) := by
  funext i j
  simp only [intCastMat, matMul, finSum_intCast]
  exact finSum_congr (fun l => intCast_mul (A i l) (B l j))

end Matrix

/-! ### Skip-Index Involution & Alternating-Sign Helpers -/

/-- Order-preserving injection `Fin n → Fin (n + 1)` skipping index `c`. -/
def skipIdx {n : Nat} (c : Fin (n + 1)) (i : Fin n) : Fin (n + 1) :=
  if i.val < c.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩

@[simp] theorem skipIdx_zero {n : Nat} (i : Fin n) : skipIdx 0 i = i.succ := by
  unfold skipIdx; simp; rfl

@[simp] theorem skipIdx_succ_zero {n : Nat} (c : Fin (n + 1)) : skipIdx c.succ 0 = 0 := by
  unfold skipIdx; simp

@[simp] theorem skipIdx_succ_succ {n : Nat} (c : Fin (n + 1)) (i : Fin n) :
    skipIdx c.succ i.succ = (skipIdx c i).succ := by
  unfold skipIdx
  have hiff : (i.succ.val < c.succ.val) ↔ (i.val < c.val) := by simp
  by_cases h : i.val < c.val
  · have hs : i.succ.val < c.succ.val := hiff.mpr h
    simp only [h, hs, ↓reduceIte]; rfl
  · have hs : ¬ i.succ.val < c.succ.val := fun hc => h (hiff.mp hc)
    simp only [h, hs, ↓reduceIte]; rfl

theorem skipIdx_ne_self {n : Nat} (c : Fin (n + 1)) (i : Fin n) : skipIdx c i ≠ c := by
  unfold skipIdx; intro h; have hv := congrArg Fin.val h
  by_cases hi : i.val < c.val <;> simp only [hi, ↓reduceIte] at hv <;> omega

theorem skipIdx_injective {n : Nat} (c : Fin (n + 1)) : Function.Injective (skipIdx c) := by
  intro i j heq
  have hv := congrArg Fin.val heq
  unfold skipIdx at hv
  by_cases hi : i.val < c.val <;> by_cases hj : j.val < c.val <;>
    simp only [hi, hj, ↓reduceIte] at hv <;> exact Fin.ext (by omega)

/-- Constructive inverse of `skipIdx c` on any `q ≠ c`. -/
def predIdx {n : Nat} (c q : Fin (n + 1)) (hne : q ≠ c) : Fin n :=
  if h : q.val < c.val then ⟨q.val, by omega⟩
  else ⟨q.val - 1, by
    have : q.val ≠ c.val := fun hv => hne (Fin.ext hv)
    omega⟩

theorem skipIdx_predIdx {n : Nat} (c q : Fin (n + 1)) (hne : q ≠ c) :
    skipIdx c (predIdx c q hne) = q := by
  have hneVal : q.val ≠ c.val := fun hv => hne (Fin.ext hv)
  unfold predIdx skipIdx
  by_cases h : q.val < c.val
  · simp [h]
  · have hnotlt : ¬ (q.val - 1 < c.val) := by omega
    simp only [h, ↓reduceDIte, hnotlt, ↓reduceIte]
    exact Fin.ext (by dsimp only; omega)

theorem predIdx_skipIdx {n : Nat} (c : Fin (n + 1)) (i : Fin n) :
    predIdx c (skipIdx c i) (skipIdx_ne_self c i) = i :=
  skipIdx_injective c (skipIdx_predIdx c (skipIdx c i) (skipIdx_ne_self c i))

/-- Splitting a `Nat` finite sum over `Fin (n + 1)` at any index `p : Fin (n + 1)`. -/
theorem finSum_nat_split_at {n : Nat} (p : Fin (n + 1)) (f : Fin (n + 1) → Nat) :
    finSum f = f p + finSum (fun i : Fin n => f (skipIdx p i)) := by
  have h1 : finSum (fun i : Fin n => f (skipIdx p i)) =
      finSum (fun u : Fin (n + 1) => if u = p then 0 else f u) := by
    calc finSum (fun i : Fin n => f (skipIdx p i))
        = finSum (fun i : Fin n =>
            finSum (fun u : Fin (n + 1) =>
              if u = skipIdx p i then f (skipIdx p i) else 0)) := by
            apply finSum_nat_congr; intro i
            exact (finSum_nat_single (skipIdx p i) (f (skipIdx p i))).symm
      _ = finSum (fun u : Fin (n + 1) =>
            finSum (fun i : Fin n =>
              if u = skipIdx p i then f (skipIdx p i) else 0)) :=
            finSum_nat_comm _
      _ = finSum (fun u : Fin (n + 1) => if u = p then 0 else f u) := by
            apply finSum_nat_congr; intro u
            by_cases hup : u = p
            · subst hup; simp only [↓reduceIte]
              apply finSum_nat_eq_zero; intro i
              simp [(skipIdx_ne_self u i).symm]
            · simp only [hup, ↓reduceIte]
              let i0 := predIdx p u hup
              rw [finSum_nat_congr (g := fun i : Fin n => if i = i0 then f u else 0) (fun i => by
                by_cases hi : i = i0
                · subst hi
                  have heq : skipIdx p i0 = u := skipIdx_predIdx p u hup
                  simp only [heq, ↓reduceIte]
                · have hne : u ≠ skipIdx p i := fun h =>
                    hi (skipIdx_injective p ((skipIdx_predIdx p u hup).trans h)).symm
                  simp [hne, hi])]
              exact finSum_nat_single i0 (f u)
  rw [h1, ← finSum_nat_single p (f p), ← finSum_nat_add]
  apply finSum_nat_congr; intro u
  by_cases h : u = p <;> simp [h]

/-- Alternating sign `(-1)^k` in any ring with `One` and `Neg`. -/
def altSign {R : Type} [One R] [Neg R] (k : Nat) : R :=
  if k % 2 = 0 then 1 else -1

/-- Dual second-index map pairing `(j, q)` with `(k = skipIdx j q, p = dualIdx j q)`
    so `{j, skipIdx j q} = {k, skipIdx k p}` as unordered 2-element subsets of `Fin (m + 1)`. -/
def dualIdx {m : Nat} (j : Fin (m + 1)) (q : Fin m) : Fin m :=
  if h : q.val < j.val then ⟨j.val - 1, by have := j.isLt; omega⟩
  else ⟨j.val, by have := q.isLt; omega⟩

theorem skipIdx_dualIdx_left {m : Nat} (j : Fin (m + 1)) (q : Fin m) :
    skipIdx (skipIdx j q) (dualIdx j q) = j := by
  unfold skipIdx dualIdx
  by_cases h : q.val < j.val
  · simp only [h, ↓reduceIte, ↓reduceDIte]
    have h2 : ¬ (j.val - 1 < q.val) := by omega
    simp only [h2, ↓reduceIte]
    ext; dsimp only; omega
  · simp only [h, ↓reduceIte, ↓reduceDIte]
    have h2 : j.val < q.val + 1 := by omega
    simp only [h2, ↓reduceIte]

theorem dualIdx_dualIdx {m : Nat} (j : Fin (m + 1)) (q : Fin m) :
    dualIdx (skipIdx j q) (dualIdx j q) = q := by
  unfold skipIdx dualIdx
  by_cases h : q.val < j.val
  · simp only [h, ↓reduceIte, ↓reduceDIte]
    have h2 : ¬ (j.val - 1 < q.val) := by omega
    simp only [h2, ↓reduceDIte]
  · simp only [h, ↓reduceIte, ↓reduceDIte]
    have h2 : j.val < q.val + 1 := by omega
    simp only [h2, ↓reduceDIte]
    ext; dsimp only; omega

theorem dualIdx_lt_iff {m : Nat} (j : Fin (m + 1)) (q : Fin m) :
    (dualIdx j q).val < (skipIdx j q).val ↔ ¬ (q.val < j.val) := by
  have hj := j.isLt
  have hq := q.isLt
  unfold skipIdx dualIdx
  by_cases h : q.val < j.val
  · conv => lhs; simp only [h, ↓reduceIte, ↓reduceDIte]
    change j.val - 1 < q.val ↔ ¬ (q.val < j.val)
    constructor <;> intro <;> omega
  · conv => lhs; simp only [h, ↓reduceIte, ↓reduceDIte]
    change j.val < q.val + 1 ↔ ¬ (q.val < j.val)
    constructor <;> intro <;> omega

theorem skipIdx_skipIdx_comm {m' : Nat} (j : Fin (m' + 2)) (q : Fin (m' + 1)) (b : Fin m') :
    skipIdx j (skipIdx q b) = skipIdx (skipIdx j q) (skipIdx (dualIdx j q) b) := by
  unfold skipIdx dualIdx
  by_cases hqj : q.val < j.val <;> by_cases hbq : b.val < q.val
  · simp only [hqj, hbq, ↓reduceIte, ↓reduceDIte]
    have h1 : b.val < j.val := by omega
    have h2 : b.val < j.val - 1 := by omega
    simp only [h1, h2, hbq, ↓reduceIte]
  · simp only [hqj, hbq, ↓reduceIte, ↓reduceDIte]
    by_cases hbj : b.val + 1 < j.val
    · have h2 : b.val < j.val - 1 := by omega
      simp only [hbj, h2, hbq, ↓reduceIte]
    · have h2 : ¬ (b.val < j.val - 1) := by omega
      have h3 : ¬ (b.val + 1 < q.val) := by omega
      simp only [hbj, h2, h3, ↓reduceIte]
  · simp only [hqj, hbq, ↓reduceIte, ↓reduceDIte]
    by_cases hbj : b.val < j.val
    · have h2 : b.val < q.val + 1 := by omega
      simp only [hbj, h2, ↓reduceIte]
    · have h2 : b.val + 1 < q.val + 1 := by omega
      simp only [hbj, h2, ↓reduceIte]
  · simp only [hqj, hbq, ↓reduceIte, ↓reduceDIte]
    have h1 : ¬ (b.val + 1 < j.val) := by omega
    have h2 : ¬ (b.val < j.val) := by omega
    have h3 : ¬ (b.val + 1 < q.val + 1) := by omega
    simp only [h1, h2, h3, ↓reduceIte]

section RingIndexHelpers

open CommRingOps

variable {R : Type} [CommRingOps R]

theorem altSign_succ (n : Nat) : (altSign (n + 1) : R) = -altSign n := by
  unfold altSign
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · have h1 : (n + 1) % 2 ≠ 0 := by omega
    simp only [h, h1, ↓reduceIte]
  · have h0 : n % 2 ≠ 0 := by omega
    have h1 : (n + 1) % 2 = 0 := by omega
    simp only [h0, h1, ↓reduceIte, neg_neg]

theorem altSign_add (a b : Nat) : (altSign (a + b) : R) = altSign a * altSign b := by
  induction b with
  | zero => simp [altSign, mul_one]
  | succ b ih => rw [Nat.add_succ, altSign_succ, ih, altSign_succ, mul_neg]

theorem altSign_sq (a : Nat) : (altSign a : R) * altSign a = 1 := by
  induction a with
  | zero => exact one_mul 1
  | succ a ih => rw [altSign_succ, neg_mul_neg, ih]

theorem altSign_dual_neg {m : Nat} (j : Fin (m + 1)) (q : Fin m) :
    (altSign (skipIdx j q).val * altSign (dualIdx j q).val : R) =
      -(altSign j.val * altSign q.val) := by
  unfold skipIdx dualIdx
  by_cases h : q.val < j.val <;> simp only [h, ↓reduceIte, ↓reduceDIte]
  · conv => rhs; rw [show j.val = (j.val - 1) + 1 by omega, altSign_succ]
    rw [neg_mul, neg_neg, mul_comm]
  · rw [altSign_succ, neg_mul, mul_comm]

/-- Reindexing a double sum over `Fin (m + 1) × Fin m` by the involution `(skipIdx j q, dualIdx j q)`. -/
theorem finSum_double_dualInv {m : Nat} (G : Fin (m + 1) → Fin m → R) :
    finSum (fun j : Fin (m + 1) => finSum (fun q : Fin m => G (skipIdx j q) (dualIdx j q))) =
      finSum (fun k : Fin (m + 1) => finSum (fun p : Fin m => G k p)) := by
  have expand : ∀ (k : Fin (m + 1)) (p : Fin m),
      G k p = finSum (fun j : Fin (m + 1) => finSum (fun q : Fin m =>
        if skipIdx j q = k ∧ dualIdx j q = p then G k p else 0)) := by
    intro k p
    have hcongr : ∀ j : Fin (m + 1),
        finSum (fun q : Fin m => if skipIdx j q = k ∧ dualIdx j q = p then G k p else 0) =
        (if j = skipIdx k p then G k p else 0) := by
      intro j
      by_cases hj : j = skipIdx k p
      · subst hj
        simp only [eq_self, ↓reduceIte]
        rw [finSum_congr (g := fun q : Fin m => if q = dualIdx k p then G k p else 0) (fun q => by
          by_cases hq : q = dualIdx k p
          · subst hq
            simp only [skipIdx_dualIdx_left, dualIdx_dualIdx, and_self, ↓reduceIte]
          · have hnot : ¬ (skipIdx (skipIdx k p) q = k ∧ dualIdx (skipIdx k p) q = p) := by
              rintro ⟨hk, hp⟩
              apply hq
              calc q = dualIdx (skipIdx (skipIdx k p) q) (dualIdx (skipIdx k p) q) :=
                    (dualIdx_dualIdx _ _).symm
                _ = dualIdx k p := by rw [hk, hp]
            simp only [hq, hnot, ↓reduceIte])]
        exact finSum_single (dualIdx k p) (G k p)
      · simp only [hj, ↓reduceIte]
        refine finSum_eq_zero (fun q => ?_)
        have hnot : ¬ (skipIdx j q = k ∧ dualIdx j q = p) := by
          rintro ⟨hk, hp⟩
          apply hj
          calc j = skipIdx (skipIdx j q) (dualIdx j q) := (skipIdx_dualIdx_left j q).symm
            _ = skipIdx k p := by rw [hk, hp]
        simp only [hnot, ↓reduceIte]
    rw [finSum_congr hcongr, finSum_single]
  have hcollapse : ∀ (j : Fin (m + 1)) (q : Fin m) (k : Fin (m + 1)),
      finSum (fun p : Fin m => if skipIdx j q = k ∧ dualIdx j q = p then G k p else 0) =
      (if skipIdx j q = k then G (skipIdx j q) (dualIdx j q) else 0) := by
    intro j q k
    by_cases hk : skipIdx j q = k
    · subst hk
      simp only [true_and, ↓reduceIte]
      rw [finSum_congr (g := fun p => if dualIdx j q = p then G (skipIdx j q) (dualIdx j q) else 0)
        (fun p => by
          by_cases hp : dualIdx j q = p
          · subst hp; simp
          · simp [hp])]
      exact finSum_single_right (dualIdx j q) _
    · simp only [hk, false_and, ↓reduceIte]
      exact finSum_zero
  calc finSum (fun j : Fin (m + 1) => finSum (fun q : Fin m => G (skipIdx j q) (dualIdx j q)))
      = finSum (fun j : Fin (m + 1) => finSum (fun q : Fin m =>
          finSum (fun k : Fin (m + 1) => finSum (fun p : Fin m =>
            if skipIdx j q = k ∧ dualIdx j q = p then G k p else 0)))) := by
        apply finSum_congr; intro j
        apply finSum_congr; intro q
        rw [finSum_congr (hcollapse j q), finSum_single_right]
    _ = finSum (fun j : Fin (m + 1) => finSum (fun k : Fin (m + 1) =>
          finSum (fun q : Fin m => finSum (fun p : Fin m =>
            if skipIdx j q = k ∧ dualIdx j q = p then G k p else 0)))) :=
        finSum_congr (fun _ => finSum_comm _)
    _ = finSum (fun k : Fin (m + 1) => finSum (fun j : Fin (m + 1) =>
          finSum (fun q : Fin m => finSum (fun p : Fin m =>
            if skipIdx j q = k ∧ dualIdx j q = p then G k p else 0)))) := finSum_comm _
    _ = finSum (fun k : Fin (m + 1) => finSum (fun j : Fin (m + 1) =>
          finSum (fun p : Fin m => finSum (fun q : Fin m =>
            if skipIdx j q = k ∧ dualIdx j q = p then G k p else 0)))) :=
        finSum_congr (fun _ => finSum_congr (fun _ => finSum_comm _))
    _ = finSum (fun k : Fin (m + 1) => finSum (fun p : Fin m =>
          finSum (fun j : Fin (m + 1) => finSum (fun q : Fin m =>
            if skipIdx j q = k ∧ dualIdx j q = p then G k p else 0)))) :=
        finSum_congr (fun _ => finSum_comm _)
    _ = finSum (fun k : Fin (m + 1) => finSum (fun p : Fin m => G k p)) :=
        finSum_congr (fun k => finSum_congr (fun p => (expand k p).symm))

end RingIndexHelpers


end PvPCore
