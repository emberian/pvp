/-
  PvPCore/GaloisJW4.lean
  Suite 1: The golden integer ring `Z[phi]`, anisotropic norm floor `|N(x)| >= 1`,
           Galois-hyperbolic `SU(2) <-> SU(1,1)` obstruction with Solovay-Kitaev witnesses,
           and universal order-10 Kauffman braid relation in any `Zeta10Algebra`.
  Suite 2: Exact 14-diagram Temperley-Lieb algebra `TL_4(phi)` computed directly from
           topological path-tracing on 8 boundary ports, `Zeta10Algebra TL4`, and
           machine-checked Wenzl `JW_4` idempotence, annihilation, centrality, and
           full two-sided Markov radical certificate.
-/

import PvPCore.GoldenTL

namespace PvPCore

/-! ============================================================================
    SUITE 1: The Golden Ring `Z[phi]`, Anisotropic Norm Floor, & Galois-Hyperbolic Obstruction
    ============================================================================ -/

/-- Exact element `a + b * phi` in the golden integer ring `Z[phi]`,
    where `phi = (1 + sqrt(5))/2` satisfies `phi^2 = phi + 1`. -/
structure ZPhi where
  a : Int
  b : Int
  deriving Repr, DecidableEq

namespace ZPhi

def zero : ZPhi := ⟨0, 0⟩
def one : ZPhi := ⟨1, 0⟩
def ofInt (n : Int) : ZPhi := ⟨n, 0⟩
def phi : ZPhi := ⟨0, 1⟩
def phiInv : ZPhi := ⟨-1, 1⟩

def add (x y : ZPhi) : ZPhi := ⟨x.a + y.a, x.b + y.b⟩
def neg (x : ZPhi) : ZPhi := ⟨-x.a, -x.b⟩
def sub (x y : ZPhi) : ZPhi := ⟨x.a - y.a, x.b - y.b⟩

/-- Product modulo `phi^2 = phi + 1`:
    `(a + b*phi)(c + d*phi) = (ac + bd) + (ad + bc + bd)*phi`. -/
def mul (x y : ZPhi) : ZPhi :=
  ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩

def pow (x : ZPhi) : Nat → ZPhi
  | 0 => one
  | k + 1 => mul (pow x k) x

/-- Galois automorphism `tau(a + b*phi) = a + b*(1 - phi) = (a + b) - b*phi`. -/
def conj (x : ZPhi) : ZPhi := ⟨x.a + x.b, -x.b⟩

/-- Algebraic field norm `N_{Q(sqrt(5))/Q}(a + b*phi) = a^2 + a*b - b^2`. -/
def norm (x : ZPhi) : Int := x.a * x.a + x.a * x.b - x.b * x.b

/-- Canonical ring embedding `Z[phi] -> Z[zeta_10]` sending `1 |-> 1`, `phi |-> 1 + z^2 - z^3`. -/
def toZeta10 (x : ZPhi) : Zeta10 := ⟨x.a + x.b, 0, x.b, -x.b⟩

instance : Zero ZPhi := ⟨zero⟩
instance : One ZPhi := ⟨one⟩
instance : Add ZPhi := ⟨add⟩
instance : Sub ZPhi := ⟨sub⟩
instance : Neg ZPhi := ⟨neg⟩
instance : Mul ZPhi := ⟨mul⟩

-- Commutative ring axioms for `ZPhi`

theorem add_comm (x y : ZPhi) : add x y = add y x := by
  cases x; cases y; simp only [add, ZPhi.mk.injEq]; grind

theorem add_assoc (x y z : ZPhi) : add (add x y) z = add x (add y z) := by
  cases x; cases y; cases z; simp only [add, ZPhi.mk.injEq]; grind

theorem zero_add (x : ZPhi) : add zero x = x := by
  cases x; simp [add, zero]

theorem add_zero (x : ZPhi) : add x zero = x := by
  cases x; simp [add, zero]

theorem add_neg (x : ZPhi) : add x (neg x) = zero := by
  cases x; simp only [add, neg, zero, ZPhi.mk.injEq]; grind

theorem neg_add (x : ZPhi) : add (neg x) x = zero := by
  cases x; simp only [add, neg, zero, ZPhi.mk.injEq]; grind

theorem mul_comm (x y : ZPhi) : mul x y = mul y x := by
  cases x; cases y; simp only [mul, ZPhi.mk.injEq]; grind

theorem mul_assoc (x y z : ZPhi) : mul (mul x y) z = mul x (mul y z) := by
  cases x; cases y; cases z; simp only [mul, ZPhi.mk.injEq]; grind

theorem one_mul (x : ZPhi) : mul one x = x := by
  cases x; simp [mul, one]

theorem mul_one (x : ZPhi) : mul x one = x := by
  cases x; simp [mul, one]

theorem zero_mul (x : ZPhi) : mul zero x = zero := by
  cases x; simp [mul, zero]

theorem mul_zero (x : ZPhi) : mul x zero = zero := by
  cases x; simp [mul, zero]

theorem left_distrib (x y z : ZPhi) : mul x (add y z) = add (mul x y) (mul x z) := by
  cases x; cases y; cases z; simp only [mul, add, ZPhi.mk.injEq]; grind

theorem right_distrib (x y z : ZPhi) : mul (add x y) z = add (mul x z) (mul y z) := by
  cases x; cases y; cases z; simp only [mul, add, ZPhi.mk.injEq]; grind

theorem phi_sq : mul phi phi = add phi one := rfl

theorem phi_mul_phiInv : mul phi phiInv = one := rfl

theorem sub_eq_zero_iff (x y : ZPhi) : sub x y = zero ↔ x = y := by
  cases x; cases y
  simp only [sub, zero, ZPhi.mk.injEq]
  omega

-- Injective ring homomorphism `toZeta10 : ZPhi -> Zeta10` commuting with `galoisTau`

theorem toZeta10_zero : toZeta10 zero = Zeta10.zero := rfl
theorem toZeta10_one : toZeta10 one = Zeta10.one := rfl
theorem toZeta10_phi : toZeta10 phi = Zeta10.phi := rfl
theorem toZeta10_phiInv : toZeta10 phiInv = Zeta10.phiInv := rfl

theorem toZeta10_ofInt (n : Int) : toZeta10 (ofInt n) = ⟨n, 0, 0, 0⟩ := by
  simp [toZeta10, ofInt]

theorem toZeta10_add (x y : ZPhi) :
    toZeta10 (add x y) = Zeta10.add (toZeta10 x) (toZeta10 y) := by
  cases x; cases y; simp only [toZeta10, add, Zeta10.add, Zeta10.mk.injEq]; grind

theorem toZeta10_neg (x : ZPhi) :
    toZeta10 (neg x) = Zeta10.neg (toZeta10 x) := by
  cases x; simp only [toZeta10, neg, Zeta10.neg, Zeta10.mk.injEq]; grind

theorem toZeta10_sub (x y : ZPhi) :
    toZeta10 (sub x y) = Zeta10.sub (toZeta10 x) (toZeta10 y) := by
  cases x; cases y; simp only [toZeta10, sub, Zeta10.sub, Zeta10.mk.injEq]; grind

theorem toZeta10_mul (x y : ZPhi) :
    toZeta10 (mul x y) = Zeta10.mul (toZeta10 x) (toZeta10 y) := by
  cases x; cases y; simp only [toZeta10, mul, Zeta10.mul, Zeta10.mk.injEq]; grind

theorem toZeta10_pow (x : ZPhi) (n : Nat) :
    toZeta10 (pow x n) = Zeta10.pow (toZeta10 x) n := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [pow, Zeta10.pow, toZeta10_mul, ih]

theorem toZeta10_injective (x y : ZPhi) (h : toZeta10 x = toZeta10 y) : x = y := by
  cases x; cases y
  simp only [toZeta10, Zeta10.mk.injEq] at h
  simp only [ZPhi.mk.injEq]
  omega

/-- `ZPhi.conj` is the restriction of `Zeta10.galoisTau` to the real subring `Z[phi]`. -/
theorem toZeta10_conj (x : ZPhi) :
    toZeta10 (conj x) = Zeta10.galoisTau (toZeta10 x) := by
  cases x; simp only [toZeta10, conj, Zeta10.galoisTau, Zeta10.mk.injEq]; grind

/-- Every element of `Z[phi]` is real (fixed by complex conjugation `Zeta10.conj`). -/
theorem toZeta10_fixed_by_complex_conj (x : ZPhi) :
    Zeta10.conj (toZeta10 x) = toZeta10 x := by
  cases x; simp only [toZeta10, Zeta10.conj, Zeta10.mk.injEq]; grind

-- Galois conjugation and multiplicative norm identities

theorem conj_involutive (x : ZPhi) : conj (conj x) = x := by
  cases x; simp only [conj, ZPhi.mk.injEq]; grind

theorem conj_add (x y : ZPhi) : conj (add x y) = add (conj x) (conj y) := by
  cases x; cases y; simp only [conj, add, ZPhi.mk.injEq]; grind

theorem conj_neg (x : ZPhi) : conj (neg x) = neg (conj x) := by
  cases x; simp only [conj, neg, ZPhi.mk.injEq]; grind

theorem conj_sub (x y : ZPhi) : conj (sub x y) = sub (conj x) (conj y) := by
  cases x; cases y; simp only [conj, sub, ZPhi.mk.injEq]; grind

theorem conj_mul (x y : ZPhi) : conj (mul x y) = mul (conj x) (conj y) := by
  cases x; cases y; simp only [conj, mul, ZPhi.mk.injEq]; grind

theorem conj_pow (x : ZPhi) (n : Nat) : conj (pow x n) = pow (conj x) n := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [pow, conj_mul, ih]

theorem conj_phi : conj phi = neg phiInv := rfl
theorem conj_phiInv : conj phiInv = neg phi := rfl

theorem mul_conj_eq_norm (x : ZPhi) : mul x (conj x) = ⟨norm x, 0⟩ := by
  cases x; simp only [mul, conj, norm, ZPhi.mk.injEq]; grind

theorem norm_mul (x y : ZPhi) : norm (mul x y) = norm x * norm y := by
  cases x; cases y; simp only [mul, norm]; grind

theorem norm_conj (x : ZPhi) : norm (conj x) = norm x := by
  cases x; simp only [conj, norm]; grind

/-! ### Anisotropic Norm Floor (`sqrt(5)` Irrationality via Mod-5 Infinite Descent) -/

private theorem nat_five_dvd_of_sq (n k : Nat) (h : n * n = 5 * k) : n % 5 = 0 := by
  have hdiv : n = 5 * (n / 5) + n % 5 := by omega
  have hr : n % 5 < 5 := Nat.mod_lt n (by decide)
  have hsq : n * n = 5 * (5 * (n / 5) * (n / 5) + 2 * (n / 5) * (n % 5)) + (n % 5) * (n % 5) := by
    rw [hdiv]; grind
  have hmod : ((n % 5) * (n % 5)) % 5 = 0 := by omega
  have hcases : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  rcases hcases with h0 | h1 | h2 | h3 | h4
  · exact h0
  · rw [h1] at hmod; simp at hmod
  · rw [h2] at hmod; simp at hmod
  · rw [h3] at hmod; simp at hmod
  · rw [h4] at hmod; simp at hmod

private theorem nat_sq_eq_five_mul_sq (m : Nat) :
    ∀ n : Nat, n * n = 5 * (m * m) → n = 0 ∧ m = 0 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
      intro n h
      by_cases hm : m = 0
      · subst hm
        cases n with
        | zero => exact ⟨rfl, rfl⟩
        | succ k => simp [Nat.succ_mul] at h
      · have hmod : n % 5 = 0 := nat_five_dvd_of_sq n (m * m) h
        let q := n / 5
        have hq : n = 5 * q := by omega
        have hmq : m * m = 5 * (q * q) := by
          have h25 : 25 * (q * q) = 5 * (m * m) := by
            have : n * n = 25 * (q * q) := by rw [hq]; grind
            omega
          omega
        have hq_lt : q < m := by
          by_cases hle : m ≤ q
          · have hsq_le : m * m ≤ q * q := Nat.mul_le_mul hle hle
            have hm_pos : 1 ≤ m * m := by
              cases m with
              | zero => contradiction
              | succ k => simp only [Nat.succ_mul]; omega
            omega
          · omega
        have ⟨hm0, _⟩ := ih q hq_lt m hmq
        exact absurd hm0 hm

/-- Anisotropic quadratic form over `Int` (equivalent to irrationality of `sqrt(5)`):
    `a^2 + a*b - b^2 = 0` has only the trivial integer solution `a = 0, b = 0`. -/
theorem int_quadratic_anisotropic (a b : Int) (h : a * a + a * b - b * b = 0) :
    a = 0 ∧ b = 0 := by
  let u : Int := 2 * a + b
  have hu : u * u = 5 * (b * b) := by
    dsimp only [u]; grind
  have hnat : u.natAbs * u.natAbs = 5 * (b.natAbs * b.natAbs) := by
    have h1 := congrArg Int.natAbs hu
    simp only [Int.natAbs_mul] at h1
    simpa using h1
  have ⟨hu0, hb0⟩ := nat_sq_eq_five_mul_sq b.natAbs u.natAbs hnat
  have hb_int : b = 0 := Int.natAbs_eq_zero.mp hb0
  have hu_int : u = 0 := Int.natAbs_eq_zero.mp hu0
  have ha_int : a = 0 := by dsimp only [u] at hu_int; omega
  exact ⟨ha_int, hb_int⟩

/-- Exact zero-norm characterization in `Z[phi]`: `N(x) = 0 <-> x = 0`. -/
theorem norm_eq_zero_iff (x : ZPhi) : norm x = 0 ↔ x = zero := by
  constructor
  · intro h
    cases x with
    | mk a b =>
        have ⟨ha, hb⟩ := int_quadratic_anisotropic a b h
        subst ha; subst hb; rfl
  · intro h
    subst h; rfl

/-- Immediate Diophantine Galois-Hyperbolic Obstruction:
    for EVERY non-identity trace `tr in Z[phi]` (`tr != 2`), the integer norm
    `N(tr - 2) = (tr - 2) * conj(tr - 2)` satisfies `|N(tr - 2)| >= 1`. -/
theorem galois_hyperbolic_floor (tr : ZPhi) (hne : tr ≠ ⟨2, 0⟩) :
    1 ≤ (norm (sub tr ⟨2, 0⟩)).natAbs := by
  have hsub : sub tr ⟨2, 0⟩ ≠ zero := fun h => hne ((sub_eq_zero_iff tr ⟨2, 0⟩).mp h)
  have hnorm : norm (sub tr ⟨2, 0⟩) ≠ 0 := fun h => hsub ((norm_eq_zero_iff _).mp h)
  omega

/-- Cyclotomic form of the Galois-hyperbolic norm floor inside `Z[zeta_10]`:
    `(tr - 2) * (tau(tr) - 2)` is a nonzero rational integer of absolute value `>= 1`. -/
theorem galois_hyperbolic_floor_zeta10 (tr : ZPhi) (hne : tr ≠ ⟨2, 0⟩) :
    Zeta10.mul (Zeta10.sub (toZeta10 tr) ⟨2, 0, 0, 0⟩)
      (Zeta10.sub (Zeta10.galoisTau (toZeta10 tr)) ⟨2, 0, 0, 0⟩) =
      ⟨norm (sub tr ⟨2, 0⟩), 0, 0, 0⟩ ∧
    1 ≤ (norm (sub tr ⟨2, 0⟩)).natAbs := by
  refine ⟨?_, galois_hyperbolic_floor tr hne⟩
  have h2 : (⟨2, 0, 0, 0⟩ : Zeta10) = toZeta10 ⟨2, 0⟩ := rfl
  have htau2 : toZeta10 ⟨2, 0⟩ = Zeta10.galoisTau (toZeta10 ⟨2, 0⟩) := rfl
  rw [h2, ← toZeta10_sub]
  conv => lhs; arg 2; arg 2; rw [htau2]
  rw [← Zeta10.galoisTau_sub, ← toZeta10_sub, ← toZeta10_conj]
  rw [← toZeta10_mul, mul_conj_eq_norm]
  exact toZeta10_ofInt _

/-! ### Exact Real Positivity Order on `Z[phi]` & Solovay-Kitaev Near-Kernel Witnesses -/

/-- Exact decidable positivity predicate for the real embedding `a + b*phi > 0`,
    since `2*(a + b*phi) = (2*a + b) + b*sqrt(5)`. -/
def isPos (x : ZPhi) : Prop :=
  let u := 2 * x.a + x.b
  (0 < u ∧ 0 ≤ x.b) ∨
  (0 ≤ u ∧ 0 < x.b) ∨
  (0 < u ∧ x.b < 0 ∧ 5 * (x.b * x.b) < u * u) ∨
  (u ≤ 0 ∧ 0 < x.b ∧ u * u < 5 * (x.b * x.b))

instance (x : ZPhi) : Decidable (isPos x) := by
  unfold isPos
  infer_instance

/-- Exact strict order `x < y` under the real embedding `Z[phi] subset R`. -/
def lt (x y : ZPhi) : Prop := isPos (sub y x)

instance (x y : ZPhi) : Decidable (lt x y) := by
  unfold lt
  infer_instance

/-- Every element of `Z[phi]` satisfies exact trichotomy under the real embedding,
    using `int_quadratic_anisotropic` to rule out `u^2 = 5*b^2` for `b != 0`. -/
theorem isPos_trichotomy (x : ZPhi) : x = zero ∨ isPos x ∨ isPos (neg x) := by
  cases x with
  | mk a b =>
      by_cases hx : (⟨a, b⟩ : ZPhi) = zero
      · exact Or.inl hx
      · right
        have hneq : (2 * a + b) * (2 * a + b) ≠ 5 * (b * b) := by
          intro heq
          have hnorm : a * a + a * b - b * b = 0 := by grind
          have ⟨ha, hb⟩ := int_quadratic_anisotropic a b hnorm
          exact hx (by subst ha; subst hb; rfl)
        unfold isPos neg
        dsimp only
        have hlt_or_gt :
            (2 * a + b) * (2 * a + b) < 5 * (b * b) ∨
            5 * (b * b) < (2 * a + b) * (2 * a + b) := by omega
        have hneg_sq : (2 * -a + -b) * (2 * -a + -b) = (2 * a + b) * (2 * a + b) := by grind
        have hb_sq : (-b) * (-b) = b * b := by grind
        have hnonzero : ¬ (2 * a + b = 0 ∧ b = 0) := by
          intro ⟨hu0, hb0⟩
          have ha0 : a = 0 := by omega
          exact hx (by subst ha0; subst hb0; rfl)
        rw [hneg_sq, hb_sq]
        rcases hlt_or_gt with hlt | hgt <;> omega

/-- Solovay-Kitaev witness 1 (`w1`, length 14): `tr_2D = 2 - phi^{-7} = 10 - 13*phi^{-1}`. -/
def tr_w1 : ZPhi := sub ⟨2, 0⟩ (pow phiInv 7)

/-- Solovay-Kitaev witness 2 (`SK pair0`, length 20): `tr_2D = 2 - phi^{-11} = 57 - 89*phi^{-1}`. -/
def tr_sk0 : ZPhi := sub ⟨2, 0⟩ (pow phiInv 11)

theorem tr_w1_eq : tr_w1 = ⟨23, -13⟩ := rfl
theorem tr_w1_phiInv_form : tr_w1 = sub ⟨10, 0⟩ (mul ⟨13, 0⟩ phiInv) := rfl
theorem tr_w1_norm : norm (sub tr_w1 ⟨2, 0⟩) = -1 := rfl
theorem tr_w1_conj : conj tr_w1 = add ⟨2, 0⟩ (pow phi 7) := rfl
theorem tr_w1_conj_gt_2 : isPos (sub (conj tr_w1) ⟨2, 0⟩) := by decide
theorem tr_w1_conj_sub2_gt_29 : isPos (sub (sub (conj tr_w1) ⟨2, 0⟩) ⟨29, 0⟩) := by decide
theorem tr_w1_conj_gt_31 : isPos (sub (conj tr_w1) ⟨31, 0⟩) := by decide

theorem tr_sk0_eq : tr_sk0 = ⟨146, -89⟩ := rfl
theorem tr_sk0_phiInv_form : tr_sk0 = sub ⟨57, 0⟩ (mul ⟨89, 0⟩ phiInv) := rfl
theorem tr_sk0_norm : norm (sub tr_sk0 ⟨2, 0⟩) = -1 := rfl
theorem tr_sk0_conj : conj tr_sk0 = add ⟨2, 0⟩ (pow phi 11) := rfl
theorem tr_sk0_conj_gt_2 : isPos (sub (conj tr_sk0) ⟨2, 0⟩) := by decide
theorem tr_sk0_conj_sub2_gt_199 : isPos (sub (sub (conj tr_sk0) ⟨2, 0⟩) ⟨199, 0⟩) := by decide
theorem tr_sk0_conj_gt_201 : isPos (sub (conj tr_sk0) ⟨201, 0⟩) := by decide

end ZPhi

/-! ### Exact 2D `SU(2) <-> SU(1,1)` Cell-Module Braid Representation over `Z[zeta_10]` -/

/-- Flat 2x2 matrix over `Z[zeta_10]` for exact braid-word evaluation. -/
structure Mat2Z10 where
  a00 : Zeta10
  a01 : Zeta10
  a10 : Zeta10
  a11 : Zeta10
  deriving Repr, DecidableEq

namespace Mat2Z10

def id : Mat2Z10 := ⟨Zeta10.one, Zeta10.zero, Zeta10.zero, Zeta10.one⟩

def add (X Y : Mat2Z10) : Mat2Z10 :=
  ⟨Zeta10.add X.a00 Y.a00, Zeta10.add X.a01 Y.a01,
   Zeta10.add X.a10 Y.a10, Zeta10.add X.a11 Y.a11⟩

def smul (r : Zeta10) (X : Mat2Z10) : Mat2Z10 :=
  ⟨Zeta10.mul r X.a00, Zeta10.mul r X.a01,
   Zeta10.mul r X.a10, Zeta10.mul r X.a11⟩

def mul (X Y : Mat2Z10) : Mat2Z10 :=
  ⟨Zeta10.add (Zeta10.mul X.a00 Y.a00) (Zeta10.mul X.a01 Y.a10),
   Zeta10.add (Zeta10.mul X.a00 Y.a01) (Zeta10.mul X.a01 Y.a11),
   Zeta10.add (Zeta10.mul X.a10 Y.a00) (Zeta10.mul X.a11 Y.a10),
   Zeta10.add (Zeta10.mul X.a10 Y.a01) (Zeta10.mul X.a11 Y.a11)⟩

def dagger (X : Mat2Z10) : Mat2Z10 :=
  ⟨Zeta10.conj X.a00, Zeta10.conj X.a10,
   Zeta10.conj X.a01, Zeta10.conj X.a11⟩

def galoisTau (X : Mat2Z10) : Mat2Z10 :=
  ⟨Zeta10.galoisTau X.a00, Zeta10.galoisTau X.a01,
   Zeta10.galoisTau X.a10, Zeta10.galoisTau X.a11⟩

def trace (X : Mat2Z10) : Zeta10 := Zeta10.add X.a00 X.a11

def det (X : Mat2Z10) : Zeta10 :=
  Zeta10.sub (Zeta10.mul X.a00 X.a11) (Zeta10.mul X.a01 X.a10)

theorem mul_id (X : Mat2Z10) : mul X id = X := by
  cases X
  simp only [mul, id, Zeta10.mul_one, Zeta10.mul_zero, Zeta10.add_zero, Zeta10.zero_add]

theorem mul_assoc (X Y Z : Mat2Z10) : mul (mul X Y) Z = mul X (mul Y Z) := by
  cases X; cases Y; cases Z
  simp only [mul, Mat2Z10.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [Zeta10.left_distrib, Zeta10.right_distrib, Zeta10.mul_assoc] <;>
    (rw [Zeta10.add_assoc, Zeta10.add_assoc]; congr 1;
     rw [← Zeta10.add_assoc, Zeta10.add_comm (Zeta10.mul _ _), Zeta10.add_assoc])

theorem dagger_mul (X Y : Mat2Z10) : dagger (mul X Y) = mul (dagger Y) (dagger X) := by
  cases X; cases Y
  simp only [dagger, mul, Zeta10.conj_add, Zeta10.conj_mul, Mat2Z10.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (congr 1 <;> exact Zeta10.mul_comm _ _)

theorem galoisTau_mul (X Y : Mat2Z10) : galoisTau (mul X Y) = mul (galoisTau X) (galoisTau Y) := by
  cases X; cases Y
  simp only [galoisTau, mul, Zeta10.galoisTau_add, Zeta10.galoisTau_mul]

theorem galoisTau_dagger (X : Mat2Z10) : galoisTau (dagger X) = dagger (galoisTau X) := by
  have hcomm : ∀ z : Zeta10, Zeta10.galoisTau (Zeta10.conj z) = Zeta10.conj (Zeta10.galoisTau z) := by
    intro z; rw [← Zeta10.galoisTau_sq_eq_conj, ← Zeta10.galoisTau_sq_eq_conj]
  cases X; simp only [galoisTau, dagger, hcomm]

theorem galoisTau_trace (X : Mat2Z10) : trace (galoisTau X) = Zeta10.galoisTau (trace X) := by
  cases X; simp only [trace, galoisTau, Zeta10.galoisTau_add]

/-- Exact 2D `TL_3(phi)` cell-module generators over `Z[phi] subset Z[zeta_10]`. -/
def cellE0 : Mat2Z10 := ⟨Zeta10.phi, Zeta10.one, Zeta10.zero, Zeta10.zero⟩
def cellE1 : Mat2Z10 := ⟨Zeta10.zero, Zeta10.zero, Zeta10.one, Zeta10.phi⟩

def cellSigma0 : Mat2Z10 := add (smul Zeta10.kauffmanA id) (smul Zeta10.kauffmanAInv cellE0)
def cellSigma0Inv : Mat2Z10 := add (smul Zeta10.kauffmanAInv id) (smul Zeta10.kauffmanA cellE0)
def cellSigma1 : Mat2Z10 := add (smul Zeta10.kauffmanA id) (smul Zeta10.kauffmanAInv cellE1)
def cellSigma1Inv : Mat2Z10 := add (smul Zeta10.kauffmanAInv id) (smul Zeta10.kauffmanA cellE1)

/-- Compact positive-definite `SU(2)` Hermitian form `H = [[phi, 1], [1, phi]]` (`det H = phi > 0`). -/
def cellH : Mat2Z10 := ⟨Zeta10.phi, Zeta10.one, Zeta10.one, Zeta10.phi⟩

/-- Indefinite signature-`(1,1)` `SU(1,1)` Hermitian form `tau(H) = [[-phi^{-1}, 1], [1, -phi^{-1}]]`
    (`det tau(H) = -phi^{-1} < 0`). -/
def cellHTau : Mat2Z10 := galoisTau cellH

theorem cellH_det_eq_phi : det cellH = ZPhi.toZeta10 ZPhi.phi := rfl
theorem cellHTau_det_eq_neg_phiInv : det cellHTau = ZPhi.toZeta10 (ZPhi.neg ZPhi.phiInv) := rfl
theorem cellH_det_pos : ZPhi.lt ZPhi.zero ZPhi.phi := by decide
theorem cellHTau_det_neg : ZPhi.lt (ZPhi.neg ZPhi.phiInv) ZPhi.zero := by decide

theorem cellE0_sq : mul cellE0 cellE0 = smul Zeta10.phi cellE0 := rfl
theorem cellE1_sq : mul cellE1 cellE1 = smul Zeta10.phi cellE1 := rfl
theorem cell_jones_010 : mul (mul cellE0 cellE1) cellE0 = cellE0 := rfl
theorem cell_jones_101 : mul (mul cellE1 cellE0) cellE1 = cellE1 := rfl

theorem cellSigma0_preserves_H : mul (mul (dagger cellSigma0) cellH) cellSigma0 = cellH := rfl
theorem cellSigma0Inv_preserves_H : mul (mul (dagger cellSigma0Inv) cellH) cellSigma0Inv = cellH := rfl
theorem cellSigma1_preserves_H : mul (mul (dagger cellSigma1) cellH) cellSigma1 = cellH := rfl
theorem cellSigma1Inv_preserves_H : mul (mul (dagger cellSigma1Inv) cellH) cellSigma1Inv = cellH := rfl

/-- Evaluate a 3-strand braid word (`+1, -1` = `sigma_0^{+-1}`, `+2, -2` = `sigma_1^{+-1}`). -/
def evalBraidStep (g : Int) : Mat2Z10 :=
  if g == 1 then cellSigma0
  else if g == -1 then cellSigma0Inv
  else if g == 2 then cellSigma1
  else if g == -2 then cellSigma1Inv
  else id

def evalBraid : List Int → Mat2Z10
  | [] => id
  | g :: gs => mul (evalBraid gs) (evalBraidStep g)

theorem evalBraid_append (u v : List Int) :
    evalBraid (u ++ v) = mul (evalBraid v) (evalBraid u) := by
  induction u with
  | nil => exact (mul_id _).symm
  | cons g us ih =>
      simp only [List.cons_append, evalBraid, ih, mul_assoc]

theorem evalBraidStep_preserves_H (g : Int) :
    mul (mul (dagger (evalBraidStep g)) cellH) (evalBraidStep g) = cellH := by
  unfold evalBraidStep
  split
  · exact cellSigma0_preserves_H
  · split
    · exact cellSigma0Inv_preserves_H
    · split
      · exact cellSigma1_preserves_H
      · split
        · exact cellSigma1Inv_preserves_H
        · rfl

/-- Every 3-strand braid image preserves the compact positive-definite Hermitian form `cellH`. -/
theorem evalBraid_preserves_H (w : List Int) :
    mul (mul (dagger (evalBraid w)) cellH) (evalBraid w) = cellH := by
  induction w with
  | nil => rfl
  | cons g gs ih =>
      simp only [evalBraid, dagger_mul]
      calc mul (mul (mul (dagger (evalBraidStep g)) (dagger (evalBraid gs))) cellH)
            (mul (evalBraid gs) (evalBraidStep g))
          = mul (dagger (evalBraidStep g))
              (mul (mul (mul (dagger (evalBraid gs)) cellH) (evalBraid gs)) (evalBraidStep g)) := by
              simp only [mul_assoc]
        _ = mul (dagger (evalBraidStep g)) (mul cellH (evalBraidStep g)) := by rw [ih]
        _ = mul (mul (dagger (evalBraidStep g)) cellH) (evalBraidStep g) := by rw [← mul_assoc]
        _ = cellH := evalBraidStep_preserves_H g

/-- Applying `galoisTau` maps EVERY 3-strand braid image into the indefinite unitary group
    preserving `cellHTau` (signature `(1,1)`, i.e. `U(1,1) / SU(1,1)`). -/
theorem evalBraid_tau_preserves_HTau (w : List Int) :
    mul (mul (dagger (galoisTau (evalBraid w))) cellHTau) (galoisTau (evalBraid w)) = cellHTau := by
  have h := congrArg galoisTau (evalBraid_preserves_H w)
  simpa only [galoisTau_mul, galoisTau_dagger, cellHTau] using h

/-- Concrete 14-letter Solovay-Kitaev near-identity word `w1` in `B_3`. -/
def w1Word : List Int := [-1, 2, 2, 1, 1, 1, 1, 2, -1, -1, -2, -2, -2, -2]

/-- Concrete 20-letter Solovay-Kitaev approximate-inverse product `SK pair0` in `B_3`. -/
def skPair0Word : List Int :=
  [1, -2, -2, 1, -2, -2, -2, 1, -2, -2, -1, 2, 2, -1, 2, 2, 2, -1, 2, 2]

theorem evalBraid_w1Word :
    evalBraid w1Word =
      ⟨⟨-4, 5, 0, -3⟩, ⟨3, 2, -8, 7⟩, ⟨-13, 18, -8, -3⟩, ⟨14, -5, -13, 16⟩⟩ := by
  have h0 : evalBraid ([-1, 2] : List Int) =
      ⟨⟨0, 0, -1, 0⟩, ⟨0, -1, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨1, 0, 0, 1⟩⟩ := rfl
  have h1 : evalBraid ([2, 1] : List Int) =
      ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 1⟩, ⟨1, 0, 0, 0⟩, ⟨1, -1, 1, -1⟩⟩ := rfl
  have h2 : evalBraid ([1, 1] : List Int) =
      ⟨⟨0, 0, 1, 0⟩, ⟨1, 0, 0, 1⟩, ⟨0, 0, 0, 0⟩, ⟨0, -1, 0, 0⟩⟩ := rfl
  have h3 : evalBraid ([1, 2] : List Int) =
      ⟨⟨1, -1, 1, -1⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 1⟩, ⟨0, 0, 0, 0⟩⟩ := rfl
  have h4 : evalBraid ([-1, -1] : List Int) =
      ⟨⟨0, 0, 0, -1⟩, ⟨1, 0, -1, 0⟩, ⟨0, 0, 0, 0⟩, ⟨-1, 1, -1, 1⟩⟩ := rfl
  have h5 : evalBraid ([-2, -2] : List Int) =
      ⟨⟨-1, 1, -1, 1⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, -1, 0⟩, ⟨0, 0, 0, -1⟩⟩ := rfl
  have h01 : evalBraid ([-1, 2, 2, 1] : List Int) =
      ⟨⟨-1, 1, -1, 1⟩, ⟨0, -1, 0, 1⟩, ⟨1, 0, -1, 0⟩, ⟨1, -2, 2, -1⟩⟩ := by
    rw [show ([-1, 2, 2, 1] : List Int) = [-1, 2] ++ [2, 1] from rfl, evalBraid_append, h0, h1]; rfl
  have h23 : evalBraid ([1, 1, 1, 2] : List Int) =
      ⟨⟨0, 1, 0, 0⟩, ⟨1, -2, 2, -1⟩, ⟨-1, 0, 0, 0⟩, ⟨0, -1, 0, 1⟩⟩ := by
    rw [show ([1, 1, 1, 2] : List Int) = [1, 1] ++ [1, 2] from rfl, evalBraid_append, h2, h3]; rfl
  have h56 : evalBraid ([-2, -2, -2, -2] : List Int) =
      ⟨⟨0, 0, 0, -1⟩, ⟨0, 0, 0, 0⟩, ⟨-2, 2, -1, 0⟩, ⟨0, -1, 0, 0⟩⟩ := by
    rw [show ([-2, -2, -2, -2] : List Int) = [-2, -2] ++ [-2, -2] from rfl, evalBraid_append, h5]; rfl
  have h03 : evalBraid ([-1, 2, 2, 1, 1, 1, 1, 2] : List Int) =
      ⟨⟨1, -4, 3, -1⟩, ⟨-4, 4, -2, -1⟩, ⟨2, -2, 1, 1⟩, ⟨-1, 0, 3, -3⟩⟩ := by
    rw [show ([-1, 2, 2, 1, 1, 1, 1, 2] : List Int) = [-1, 2, 2, 1] ++ [1, 1, 1, 2] from rfl,
        evalBraid_append, h01, h23]; rfl
  have h04 : evalBraid ([-1, 2, 2, 1, 1, 1, 1, 2, -1, -1] : List Int) =
      ⟨⟨3, 0, -4, 5⟩, ⟨1, -8, 11, -6⟩, ⟨0, 1, -3, 2⟩, ⟨1, -4, 4, -1⟩⟩ := by
    rw [show ([-1, 2, 2, 1, 1, 1, 1, 2, -1, -1] : List Int) =
          [-1, 2, 2, 1, 1, 1, 1, 2] ++ [-1, -1] from rfl, evalBraid_append, h03, h4]; rfl
  rw [show w1Word = [-1, 2, 2, 1, 1, 1, 1, 2, -1, -1] ++ [-2, -2, -2, -2] from rfl,
      evalBraid_append, h04, h56]
  rfl

theorem evalBraid_skPair0Word :
    evalBraid skPair0Word =
      ⟨⟨-4, -42, 76, -50⟩, ⟨50, -34, -26, 47⟩, ⟨52, -170, 191, -86⟩, ⟨61, 42, -165, 139⟩⟩ := by
  have c0 : evalBraid ([1, -2] : List Int) =
      ⟨⟨0, 0, 0, 1⟩, ⟨-1, 1, -1, 1⟩, ⟨1, -1, 1, -1⟩, ⟨1, 0, -1, 0⟩⟩ := rfl
  have c1 : evalBraid ([-2, 1] : List Int) =
      ⟨⟨1, 0, 0, 1⟩, ⟨0, 1, 0, 0⟩, ⟨0, -1, 0, 0⟩, ⟨0, 0, -1, 0⟩⟩ := rfl
  have c2 : evalBraid ([-2, -2] : List Int) =
      ⟨⟨-1, 1, -1, 1⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, -1, 0⟩, ⟨0, 0, 0, -1⟩⟩ := rfl
  have c5 : evalBraid ([-1, 2] : List Int) =
      ⟨⟨0, 0, -1, 0⟩, ⟨0, -1, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨1, 0, 0, 1⟩⟩ := rfl
  have c6 : evalBraid ([2, -1] : List Int) =
      ⟨⟨1, 0, -1, 0⟩, ⟨1, -1, 1, -1⟩, ⟨-1, 1, -1, 1⟩, ⟨0, 0, 0, 1⟩⟩ := rfl
  have c7 : evalBraid ([2, 2] : List Int) =
      ⟨⟨0, -1, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 1⟩, ⟨0, 0, 1, 0⟩⟩ := rfl
  have p4 : evalBraid ([1, -2, -2, 1] : List Int) =
      ⟨⟨1, -1, 0, 1⟩, ⟨-1, 2, -2, 0⟩, ⟨1, -2, 1, -1⟩, ⟨0, 1, -2, 1⟩⟩ := by
    rw [show ([1, -2, -2, 1] : List Int) = [1, -2] ++ [-2, 1] from rfl, evalBraid_append, c0, c1]; rfl
  have m4 : evalBraid ([-2, -2, -2, 1] : List Int) =
      ⟨⟨-1, 2, -2, 0⟩, ⟨1, -1, 1, -1⟩, ⟨0, 1, -2, 1⟩, ⟨-1, 0, 0, 0⟩⟩ := by
    rw [show ([-2, -2, -2, 1] : List Int) = [-2, -2] ++ [-2, 1] from rfl, evalBraid_append, c2, c1]; rfl
  have p8 : evalBraid ([1, -2, -2, 1, -2, -2, -2, 1] : List Int) =
      ⟨⟨-2, 5, -6, 2⟩, ⟨-2, -2, 5, -4⟩, ⟨1, 2, -4, 4⟩, ⟨-4, 4, 0, -2⟩⟩ := by
    rw [show ([1, -2, -2, 1, -2, -2, -2, 1] : List Int) = [1, -2, -2, 1] ++ [-2, -2, -2, 1] from rfl,
        evalBraid_append, p4, m4]; rfl
  have p10 : evalBraid ([1, -2, -2, 1, -2, -2, -2, 1, -2, -2] : List Int) =
      ⟨⟨-3, 4, 0, -2⟩, ⟨4, -7, 6, -2⟩, ⟨-8, 13, -8, 0⟩, ⟨3, -13, 16, -7⟩⟩ := by
    rw [show ([1, -2, -2, 1, -2, -2, -2, 1, -2, -2] : List Int) =
          [1, -2, -2, 1, -2, -2, -2, 1] ++ [-2, -2] from rfl, evalBraid_append, p8, c2]; rfl
  have q4 : evalBraid ([-1, 2, 2, -1] : List Int) =
      ⟨⟨0, 1, -2, 1⟩, ⟨1, -2, 2, 0⟩, ⟨-1, 2, -1, 1⟩, ⟨1, -1, 0, 1⟩⟩ := by
    rw [show ([-1, 2, 2, -1] : List Int) = [-1, 2] ++ [2, -1] from rfl, evalBraid_append, c5, c6]; rfl
  have n4 : evalBraid ([2, 2, 2, -1] : List Int) =
      ⟨⟨1, -2, 2, 0⟩, ⟨0, 1, 0, 0⟩, ⟨1, -1, 0, 1⟩, ⟨-1, 0, 0, 0⟩⟩ := by
    rw [show ([2, 2, 2, -1] : List Int) = [2, 2] ++ [2, -1] from rfl, evalBraid_append, c7, c6]; rfl
  have q8 : evalBraid ([-1, 2, 2, -1, 2, 2, 2, -1] : List Int) =
      ⟨⟨3, -5, 3, 1⟩, ⟨-4, 2, 2, -3⟩, ⟨3, -2, -2, 2⟩, ⟨0, -4, 6, -4⟩⟩ := by
    rw [show ([-1, 2, 2, -1, 2, 2, 2, -1] : List Int) = [-1, 2, 2, -1] ++ [2, 2, 2, -1] from rfl,
        evalBraid_append, q4, n4]; rfl
  have q10 : evalBraid ([-1, 2, 2, -1, 2, 2, 2, -1, 2, 2] : List Int) =
      ⟨⟨1, -4, 6, -4⟩, ⟨-3, 7, -5, 1⟩, ⟨5, -13, 13, -5⟩, ⟨-10, 13, -6, -3⟩⟩ := by
    rw [show ([-1, 2, 2, -1, 2, 2, 2, -1, 2, 2] : List Int) =
          [-1, 2, 2, -1, 2, 2, 2, -1] ++ [2, 2] from rfl, evalBraid_append, q8, c7]; rfl
  rw [show skPair0Word =
        [1, -2, -2, 1, -2, -2, -2, 1, -2, -2] ++ [-1, 2, 2, -1, 2, 2, 2, -1, 2, 2] from rfl,
      evalBraid_append, p10, q10]
  rfl

theorem w1Word_trace_eq :
    trace (evalBraid w1Word) = ZPhi.toZeta10 ZPhi.tr_w1 := by
  rw [evalBraid_w1Word]; rfl

theorem skPair0Word_trace_eq :
    trace (evalBraid skPair0Word) = ZPhi.toZeta10 ZPhi.tr_sk0 := by
  rw [evalBraid_skPair0Word]; rfl

theorem w1Word_tau_trace_eq :
    trace (galoisTau (evalBraid w1Word)) = ZPhi.toZeta10 (ZPhi.conj ZPhi.tr_w1) := by
  rw [galoisTau_trace, w1Word_trace_eq, ZPhi.toZeta10_conj]

theorem skPair0Word_tau_trace_eq :
    trace (galoisTau (evalBraid skPair0Word)) = ZPhi.toZeta10 (ZPhi.conj ZPhi.tr_sk0) := by
  rw [galoisTau_trace, skPair0Word_trace_eq, ZPhi.toZeta10_conj]

end Mat2Z10

/-! ### Universal Order-10 Kauffman Braid Relation in Any `Zeta10Algebra` -/

namespace Zeta10Algebra

variable {α : Type u} [Zeta10Algebra α]

/-- Natural power in any associative unital `Zeta10Algebra`. -/
def pow (x : α) : Nat → α
  | 0 => one
  | n + 1 => mul (pow x n) x

/-- Product in the universal 2D quasi-idempotent subalgebra `Z[zeta_10][e] / (e^2 - phi*e)`. -/
def qiMul (p q : Zeta10 × Zeta10) : Zeta10 × Zeta10 :=
  (Zeta10.mul p.1 q.1,
   Zeta10.add (Zeta10.add (Zeta10.mul p.1 q.2) (Zeta10.mul p.2 q.1))
     (Zeta10.mul Zeta10.phi (Zeta10.mul p.2 q.2)))

def qiPow (p : Zeta10 × Zeta10) : Nat → Zeta10 × Zeta10
  | 0 => (Zeta10.one, Zeta10.zero)
  | n + 1 => qiMul (qiPow p n) p

def qiEval (e : α) (p : Zeta10 × Zeta10) : α :=
  add (smul p.1 one) (smul p.2 e)

theorem qiMul_one_right (p : Zeta10 × Zeta10) : qiMul p (Zeta10.one, Zeta10.zero) = p := by
  rcases p with ⟨x, y⟩
  simp only [qiMul, Zeta10.mul_one, Zeta10.mul_zero, Zeta10.add_zero, Zeta10.zero_add]

theorem qiMul_assoc (p q r : Zeta10 × Zeta10) :
    qiMul (qiMul p q) r = qiMul p (qiMul q r) := by
  rcases p with ⟨a1, b1⟩; rcases q with ⟨a2, b2⟩; rcases r with ⟨a3, b3⟩
  refine Prod.ext (Zeta10.mul_assoc a1 a2 a3) ?_
  dsimp only [qiMul]
  simp only [Zeta10.left_distrib, Zeta10.right_distrib, Zeta10.mul_assoc]
  have hp1 : Zeta10.mul Zeta10.phi (Zeta10.mul a1 (Zeta10.mul b2 b3)) =
      Zeta10.mul a1 (Zeta10.mul Zeta10.phi (Zeta10.mul b2 b3)) := by
    rw [← Zeta10.mul_assoc Zeta10.phi a1, Zeta10.mul_comm Zeta10.phi a1, Zeta10.mul_assoc]
  have hp4 : Zeta10.mul Zeta10.phi (Zeta10.mul b1 (Zeta10.mul Zeta10.phi (Zeta10.mul b2 b3))) =
      Zeta10.mul Zeta10.phi (Zeta10.mul Zeta10.phi (Zeta10.mul b1 (Zeta10.mul b2 b3))) := by
    congr 1
    rw [← Zeta10.mul_assoc b1 Zeta10.phi, Zeta10.mul_comm b1 Zeta10.phi, Zeta10.mul_assoc]
  have add_lc : ∀ x y z : Zeta10,
      Zeta10.add x (Zeta10.add y z) = Zeta10.add y (Zeta10.add x z) := by
    intro x y z
    rw [← Zeta10.add_assoc, Zeta10.add_comm x y, Zeta10.add_assoc]
  rw [hp1, hp4]
  let t1 := Zeta10.mul a1 (Zeta10.mul a2 b3)
  let t2 := Zeta10.mul a1 (Zeta10.mul b2 a3)
  let t3 := Zeta10.mul b1 (Zeta10.mul a2 a3)
  let t4 := Zeta10.mul a1 (Zeta10.mul Zeta10.phi (Zeta10.mul b2 b3))
  let t5 := Zeta10.mul Zeta10.phi (Zeta10.mul b1 (Zeta10.mul a2 b3))
  let t6 := Zeta10.mul Zeta10.phi (Zeta10.mul b1 (Zeta10.mul b2 a3))
  let t7 := Zeta10.mul Zeta10.phi (Zeta10.mul Zeta10.phi (Zeta10.mul b1 (Zeta10.mul b2 b3)))
  change Zeta10.add (Zeta10.add t1 (Zeta10.add (Zeta10.add t2 t3) t6)) (Zeta10.add (Zeta10.add t4 t5) t7) =
    Zeta10.add (Zeta10.add (Zeta10.add (Zeta10.add t1 t2) t4) t3) (Zeta10.add (Zeta10.add t5 t6) t7)
  simp only [Zeta10.add_assoc]
  congr 1
  congr 1
  rw [add_lc t6 t4, add_lc t3 t4, add_lc t6 t5]

theorem qiPow_add (p : Zeta10 × Zeta10) (m n : Nat) :
    qiPow p (m + n) = qiMul (qiPow p m) (qiPow p n) := by
  induction n with
  | zero => exact (qiMul_one_right _).symm
  | succ k ih =>
      change qiMul (qiPow p (m + k)) p = qiMul (qiPow p m) (qiMul (qiPow p k) p)
      rw [ih, qiMul_assoc]

theorem qiEval_mul (e : α) (he : mul e e = smul Zeta10.phi e) (p q : Zeta10 × Zeta10) :
    mul (qiEval e p) (qiEval e q) = qiEval e (qiMul p q) := by
  rcases p with ⟨x1, y1⟩
  rcases q with ⟨x2, y2⟩
  unfold qiEval qiMul
  simp only [left_distrib, right_distrib, smul_add, smul_mul_assoc, mul_smul_comm,
    ← mul_smul, one_mul, mul_one, he]
  rw [add_assoc, ← add_smul, ← add_smul]
  refine congr (congrArg add ?_) ?_
  · exact congrArg (fun r => smul r one) (Zeta10.mul_comm x2 x1)
  · refine congrArg (fun r => smul r e) ?_
    have h1 : Zeta10.mul x2 y1 = Zeta10.mul y1 x2 := Zeta10.mul_comm x2 y1
    have h2 : Zeta10.mul y2 x1 = Zeta10.mul x1 y2 := Zeta10.mul_comm y2 x1
    have h3 : Zeta10.mul (Zeta10.mul y2 y1) Zeta10.phi =
        Zeta10.mul Zeta10.phi (Zeta10.mul y1 y2) := by
      rw [Zeta10.mul_comm (Zeta10.mul y2 y1) Zeta10.phi, Zeta10.mul_comm y2 y1]
    have h4 : Zeta10.mul y2 (Zeta10.mul y1 Zeta10.phi) =
        Zeta10.mul Zeta10.phi (Zeta10.mul y1 y2) := by
      rw [← Zeta10.mul_assoc, h3]
    rw [h1, h2, h4, Zeta10.add_assoc, ← Zeta10.add_assoc (Zeta10.mul y1 x2), Zeta10.add_comm (Zeta10.mul y1 x2) (Zeta10.mul x1 y2), Zeta10.add_assoc]

theorem qiEval_pow (e : α) (he : mul e e = smul Zeta10.phi e) (p : Zeta10 × Zeta10) (n : Nat) :
    pow (qiEval e p) n = qiEval e (qiPow p n) := by
  induction n with
  | zero =>
      simp only [pow, qiPow, qiEval, one_smul, zero_smul, add_zero]
  | succ k ih =>
      simp only [pow, qiPow, ih]
      exact qiEval_mul e he (qiPow p k) p

theorem qiPow_kauffman_10 :
    qiPow (Zeta10.kauffmanA, Zeta10.kauffmanAInv) 10 = (Zeta10.one, Zeta10.zero) := by
  let b := (Zeta10.kauffmanA, Zeta10.kauffmanAInv)
  have h1 : qiPow b 1 = b := rfl
  have h2 : qiPow b 2 = (⟨0, -1, 0, 0⟩, ⟨1, 0, 0, 1⟩) :=
    (qiPow_add b 1 1).trans (by rw [h1]; rfl)
  have h4 : qiPow b 4 = (⟨0, 0, 1, 0⟩, ⟨0, -2, 2, -1⟩) :=
    (qiPow_add b 2 2).trans (by rw [h2]; rfl)
  have h5 : qiPow b 5 = (⟨-1, 0, 0, 0⟩, ⟨0, 0, 2, -2⟩) :=
    (qiPow_add b 4 1).trans (by rw [h4, h1]; rfl)
  exact (qiPow_add b 5 5).trans (by rw [h5]; rfl)

theorem qiPow_kauffmanInv_10 :
    qiPow (Zeta10.kauffmanAInv, Zeta10.kauffmanA) 10 = (Zeta10.one, Zeta10.zero) := by
  let b := (Zeta10.kauffmanAInv, Zeta10.kauffmanA)
  have h1 : qiPow b 1 = b := rfl
  have h2 : qiPow b 2 = (⟨-1, 1, -1, 1⟩, ⟨1, 0, -1, 0⟩) :=
    (qiPow_add b 1 1).trans (by rw [h1]; rfl)
  have h4 : qiPow b 4 = (⟨0, 0, 0, -1⟩, ⟨-2, 2, -1, 0⟩) :=
    (qiPow_add b 2 2).trans (by rw [h2]; rfl)
  have h5 : qiPow b 5 = (⟨-1, 0, 0, 0⟩, ⟨0, 0, 2, -2⟩) :=
    (qiPow_add b 4 1).trans (by rw [h4, h1]; rfl)
  exact (qiPow_add b 5 5).trans (by rw [h5]; rfl)

/-- Universal Order-10 Kauffman Braid Theorem:
    in ANY associative unital `Zeta10Algebra` with `e^2 = phi • e`,
    `(A • 1 + A^{-1} • e)^{10} = 1`. -/
theorem kauffman_sigma_pow10_eq_one (e : α) (he : mul e e = smul Zeta10.phi e) :
    pow (kauffmanSigma e) 10 = one := by
  change pow (qiEval e (Zeta10.kauffmanA, Zeta10.kauffmanAInv)) 10 = one
  rw [qiEval_pow e he, qiPow_kauffman_10]
  simp only [qiEval, one_smul, zero_smul, add_zero]

theorem kauffman_sigmaInv_pow10_eq_one (e : α) (he : mul e e = smul Zeta10.phi e) :
    pow (kauffmanSigmaInv e) 10 = one := by
  change pow (qiEval e (Zeta10.kauffmanAInv, Zeta10.kauffmanA)) 10 = one
  rw [qiEval_pow e he, qiPow_kauffmanInv_10]
  simp only [qiEval, one_smul, zero_smul, add_zero]

end Zeta10Algebra

/-! ============================================================================
    SUITE 2: Exact 14-Diagram Temperley-Lieb Algebra `TL_4(phi)` & `JW_4` Radical Certificate
    ============================================================================ -/

/-- Exact 8-port boundary alphabet: `p0..p3` bottom left-to-right, `p4..p7` top left-to-right. -/
inductive Port8 where
  | p0 | p1 | p2 | p3 | p4 | p5 | p6 | p7
  deriving DecidableEq, Repr

def Port8.toFin8 : Port8 → Fin 8
  | .p0 => 0 | .p1 => 1 | .p2 => 2 | .p3 => 3
  | .p4 => 4 | .p5 => 5 | .p6 => 6 | .p7 => 7

def Port8.ofFin8 (x : Fin 8) : Port8 :=
  match x.val with
  | 0 => .p0 | 1 => .p1 | 2 => .p2 | 3 => .p3
  | 4 => .p4 | 5 => .p5 | 6 => .p6 | _ => .p7

/-- Concrete 8-port matching on boundary points `p0..p3` (bottom) and `p4..p7` (top). -/
structure Matching8 where
  f0 : Port8
  f1 : Port8
  f2 : Port8
  f3 : Port8
  f4 : Port8
  f5 : Port8
  f6 : Port8
  f7 : Port8
  deriving Repr, DecidableEq

def Matching8.apply : Matching8 → Port8 → Port8
  | m, .p0 => m.f0 | m, .p1 => m.f1 | m, .p2 => m.f2 | m, .p3 => m.f3
  | m, .p4 => m.f4 | m, .p5 => m.f5 | m, .p6 => m.f6 | m, .p7 => m.f7

/-- Perimeter ordering around the 4-strand tangle rectangle:
    bottom `0,1,2,3` left-to-right, then top `7,6,5,4` right-to-left. -/
def perimPos4 (x : Fin 8) : Fin 8 :=
  match x.val with
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3
  | 4 => 7 | 5 => 6 | 6 => 5 | _ => 4

/-- Decidable check that `m : Fin 8 -> Fin 8` is a fixed-point-free non-crossing involution. -/
def isPlanarMatching4 (m : Fin 8 → Fin 8) : Bool :=
  (List.finRange 8).all fun a =>
    let b := m a
    (b != a) && (m b == a) &&
    (List.finRange 8).all fun c =>
      let d := m c
      let pa := (perimPos4 a).val
      let pb := (perimPos4 b).val
      let pc := (perimPos4 c).val
      let pd := (perimPos4 d).val
      !(pa < pc && pc < pb && pb < pd)

/-- The `C_4 = 14` planar non-crossing matchings on 8 boundary points (`0..3` bottom, `4..7` top). -/
def diag4Matching : Fin 14 → Matching8
  | ⟨0, _⟩  => ⟨.p1, .p0, .p3, .p2, .p5, .p4, .p7, .p6⟩
  | ⟨1, _⟩  => ⟨.p1, .p0, .p3, .p2, .p7, .p6, .p5, .p4⟩
  | ⟨2, _⟩  => ⟨.p1, .p0, .p4, .p5, .p2, .p3, .p7, .p6⟩
  | ⟨3, _⟩  => ⟨.p1, .p0, .p4, .p7, .p2, .p6, .p5, .p3⟩
  | ⟨4, _⟩  => ⟨.p1, .p0, .p6, .p7, .p5, .p4, .p2, .p3⟩  -- e_0
  | ⟨5, _⟩  => ⟨.p3, .p2, .p1, .p0, .p5, .p4, .p7, .p6⟩
  | ⟨6, _⟩  => ⟨.p3, .p2, .p1, .p0, .p7, .p6, .p5, .p4⟩
  | ⟨7, _⟩  => ⟨.p4, .p2, .p1, .p5, .p0, .p3, .p7, .p6⟩
  | ⟨8, _⟩  => ⟨.p4, .p2, .p1, .p7, .p0, .p6, .p5, .p3⟩  -- e_1
  | ⟨9, _⟩  => ⟨.p4, .p5, .p3, .p2, .p0, .p1, .p7, .p6⟩  -- e_2
  | ⟨10, _⟩ => ⟨.p4, .p5, .p6, .p7, .p0, .p1, .p2, .p3⟩  -- 1 (identity)
  | ⟨11, _⟩ => ⟨.p4, .p7, .p3, .p2, .p0, .p6, .p5, .p1⟩
  | ⟨12, _⟩ => ⟨.p6, .p2, .p1, .p7, .p5, .p4, .p0, .p3⟩
  | ⟨13, _⟩ => ⟨.p6, .p7, .p3, .p2, .p5, .p4, .p0, .p1⟩

/-- Functional view `diag4 : Fin 14 -> (Fin 8 -> Fin 8)` of the 14 basis diagrams. -/
def diag4 (d : Fin 14) (x : Fin 8) : Fin 8 :=
  ((diag4Matching d).apply (Port8.ofFin8 x)).toFin8

theorem diag4_isPlanar : ∀ d : Fin 14, isPlanarMatching4 (diag4 d) = true := by
  decide +kernel

theorem diag4_injective :
    ∀ d1 d2 : Fin 14, (∀ x : Fin 8, diag4 d1 x = diag4 d2 x) → d1 = d2 := by
  decide +kernel

/-! ### Topological Path-Tracing Composition & Markov Closure on 8 Boundary Ports -/

/-- Follow a strand through the glued 4-vertex seam between `m1` (top) and `m2` (bottom).
    `fromBot = true` enters `m1`'s bottom port `s in {p0..p3}`;
    `fromBot = false` enters `m2`'s top port `s in {p4..p7}`. -/
def traceSeam4 (m1 m2 : Matching8) : Nat → Bool → Port8 → Port8
  | 0, _, s => s
  | fuel + 1, true, s =>
      match m1.apply s with
      | .p0 => traceSeam4 m1 m2 fuel false .p4
      | .p1 => traceSeam4 m1 m2 fuel false .p5
      | .p2 => traceSeam4 m1 m2 fuel false .p6
      | .p3 => traceSeam4 m1 m2 fuel false .p7
      | p => p
  | fuel + 1, false, s =>
      match m2.apply s with
      | .p4 => traceSeam4 m1 m2 fuel true .p0
      | .p5 => traceSeam4 m1 m2 fuel true .p1
      | .p6 => traceSeam4 m1 m2 fuel true .p2
      | .p7 => traceSeam4 m1 m2 fuel true .p3
      | p => p

/-- Trace the external partner of boundary port `ext : Port8` when stacking `m1` on top of `m2`. -/
def traceExt4 (m1 m2 : Matching8) (ext : Port8) : Port8 :=
  match ext with
  | .p0 | .p1 | .p2 | .p3 =>
      match m2.apply ext with
      | .p4 => traceSeam4 m1 m2 4 true .p0
      | .p5 => traceSeam4 m1 m2 4 true .p1
      | .p6 => traceSeam4 m1 m2 4 true .p2
      | .p7 => traceSeam4 m1 m2 4 true .p3
      | p => p
  | .p4 | .p5 | .p6 | .p7 =>
      match m1.apply ext with
      | .p0 => traceSeam4 m1 m2 4 false .p4
      | .p1 => traceSeam4 m1 m2 4 false .p5
      | .p2 => traceSeam4 m1 m2 4 false .p6
      | .p3 => traceSeam4 m1 m2 4 false .p7
      | p => p

/-- Full 8-port topological composition `m1 ∘ m2` on all 8 external boundary ports. -/
def composeMatching4 (m1 m2 : Matching8) : Matching8 :=
  ⟨traceExt4 m1 m2 .p0, traceExt4 m1 m2 .p1, traceExt4 m1 m2 .p2, traceExt4 m1 m2 .p3,
   traceExt4 m1 m2 .p4, traceExt4 m1 m2 .p5, traceExt4 m1 m2 .p6, traceExt4 m1 m2 .p7⟩

/-- Check whether seam vertex `start in {p0..p3}` is the canonical minimum vertex of a closed
    internal seam loop formed between `m1` (top) and `m2` (bottom). -/
def seamLoopWalk4 (m1 m2 : Matching8) (start : Port8) : Nat → Port8 → Port8 → Bool
  | 0, _, _ => false
  | fuel + 1, cur, minS =>
      match m1.apply cur with
      | .p0 =>
          match m2.apply .p4 with
          | .p4 => start == .p0
          | .p5 => if start == .p1 then start == .p0 else seamLoopWalk4 m1 m2 start fuel .p1 .p0
          | .p6 => if start == .p2 then start == .p0 else seamLoopWalk4 m1 m2 start fuel .p2 .p0
          | .p7 => if start == .p3 then start == .p0 else seamLoopWalk4 m1 m2 start fuel .p3 .p0
          | _ => false
      | .p1 =>
          let min1 := match minS with | .p0 => .p0 | _ => .p1
          match m2.apply .p5 with
          | .p4 => if start == .p0 then min1 == start else seamLoopWalk4 m1 m2 start fuel .p0 .p0
          | .p5 => if start == .p1 then min1 == start else seamLoopWalk4 m1 m2 start fuel .p1 min1
          | .p6 => if start == .p2 then min1 == start else seamLoopWalk4 m1 m2 start fuel .p2 min1
          | .p7 => if start == .p3 then min1 == start else seamLoopWalk4 m1 m2 start fuel .p3 min1
          | _ => false
      | .p2 =>
          let min1 := match minS with | .p0 => .p0 | .p1 => .p1 | _ => .p2
          match m2.apply .p6 with
          | .p4 => if start == .p0 then min1 == start else seamLoopWalk4 m1 m2 start fuel .p0 .p0
          | .p5 => if start == .p1 then min1 == start else seamLoopWalk4 m1 m2 start fuel .p1 (match min1 with | .p0 => .p0 | _ => .p1)
          | .p6 => if start == .p2 then min1 == start else seamLoopWalk4 m1 m2 start fuel .p2 min1
          | .p7 => if start == .p3 then min1 == start else seamLoopWalk4 m1 m2 start fuel .p3 min1
          | _ => false
      | .p3 =>
          match m2.apply .p7 with
          | .p4 => if start == .p0 then minS == start else seamLoopWalk4 m1 m2 start fuel .p0 .p0
          | .p5 => if start == .p1 then minS == start else seamLoopWalk4 m1 m2 start fuel .p1 (match minS with | .p0 => .p0 | _ => .p1)
          | .p6 => if start == .p2 then minS == start else seamLoopWalk4 m1 m2 start fuel .p2 (match minS with | .p0 => .p0 | .p1 => .p1 | _ => .p2)
          | .p7 => if start == .p3 then minS == start else seamLoopWalk4 m1 m2 start fuel .p3 minS
          | _ => false
      | _ => false

/-- Exact count of closed internal loops created by stacking `m1` on top of `m2`
    (every closed seam loop has 2 or 4 vertices, so its unique minimum lies in `{p0, p1, p2}`). -/
def countSeamLoops4 (m1 m2 : Matching8) : Nat :=
  (if seamLoopWalk4 m1 m2 .p0 2 .p0 .p0 then 1 else 0) +
  (if seamLoopWalk4 m1 m2 .p1 2 .p1 .p1 then 1 else 0) +
  (if seamLoopWalk4 m1 m2 .p2 2 .p2 .p2 then 1 else 0)

/-- Identify the unique planar basis index of `m1 ∘ m2` by path-tracing distinguishing external ports
    (verified sound on ALL 8 external ports for all 196 diagram pairs by `mulDiag4_sound`). -/
def classifyComposed4 (m1 m2 : Matching8) : Fin 14 :=
  match traceExt4 m1 m2 .p0 with
  | .p1 =>
      match traceExt4 m1 m2 .p2 with
      | .p3 => match traceExt4 m1 m2 .p4 with | .p5 => 0 | _ => 1
      | .p4 => match traceExt4 m1 m2 .p3 with | .p5 => 2 | _ => 3
      | _ => 4
  | .p3 => match traceExt4 m1 m2 .p4 with | .p5 => 5 | _ => 6
  | .p4 =>
      match traceExt4 m1 m2 .p2 with
      | .p1 => match traceExt4 m1 m2 .p3 with | .p5 => 7 | _ => 8
      | .p3 => match traceExt4 m1 m2 .p1 with | .p5 => 9 | _ => 11
      | _ => 10
  | _ => match traceExt4 m1 m2 .p2 with | .p1 => 12 | _ => 13

/-- Diagram multiplication + closed loop count derived directly from topological path-tracing. -/
def mulDiag4 (i j : Fin 14) : Fin 14 × Nat :=
  (classifyComposed4 (diag4Matching i) (diag4Matching j),
   countSeamLoops4 (diag4Matching i) (diag4Matching j))

/-- Markov closure gluing identifying bottom port `i` with top port `i + 4`. -/
def gluePort4 : Port8 → Port8
  | .p0 => .p4 | .p1 => .p5 | .p2 => .p6 | .p3 => .p7
  | .p4 => .p0 | .p5 => .p1 | .p6 => .p2 | .p7 => .p3

def Port8.min (x y : Port8) : Port8 :=
  if x.toFin8.val ≤ y.toFin8.val then x else y

/-- Check whether boundary port `start : Port8` is the canonical minimum vertex of its
    undirected closed loop under Markov closure of `m`. -/
def markovLoopWalk4 (m : Matching8) (start : Port8) : Nat → Port8 → Port8 → Bool
  | 0, _, _ => false
  | fuel + 1, cur, minV =>
      let v := m.apply cur
      let min1 := Port8.min v minV
      let nxt := gluePort4 v
      if nxt == start then min1 == start
      else
        let min2 := Port8.min nxt min1
        markovLoopWalk4 m start fuel nxt min2

/-- Exact closed loop count in the Markov trace closure of diagram `d : Fin 14`,
    computed directly by path-tracing on the 8 boundary ports. -/
def traceLoops4 (d : Fin 14) : Nat :=
  let m := diag4Matching d
  (if markovLoopWalk4 m .p0 8 .p0 .p0 then 1 else 0) +
  (if markovLoopWalk4 m .p1 8 .p1 .p1 then 1 else 0) +
  (if markovLoopWalk4 m .p2 8 .p2 .p2 then 1 else 0) +
  (if markovLoopWalk4 m .p3 8 .p3 .p3 then 1 else 0) +
  (if markovLoopWalk4 m .p4 8 .p4 .p4 then 1 else 0) +
  (if markovLoopWalk4 m .p5 8 .p5 .p5 then 1 else 0) +
  (if markovLoopWalk4 m .p6 8 .p6 .p6 then 1 else 0) +
  (if markovLoopWalk4 m .p7 8 .p7 .p7 then 1 else 0)

/-- Closure soundness: topological composition of any two basis diagrams matches all 8 ports. -/
theorem mulDiag4_sound :
    ∀ i j : Fin 14,
      diag4Matching (mulDiag4 i j).1 = composeMatching4 (diag4Matching i) (diag4Matching j) := by
  decide +kernel

/-- Distinguished basis indices: identity `1`, and Temperley-Lieb generators `e_0, e_1, e_2`. -/
def tl4IdIdx : Fin 14 := ⟨10, by decide⟩
def tl4E0Idx : Fin 14 := ⟨4, by decide⟩
def tl4E1Idx : Fin 14 := ⟨8, by decide⟩
def tl4E2Idx : Fin 14 := ⟨9, by decide⟩

theorem mulDiag4_one_left : ∀ j : Fin 14, mulDiag4 tl4IdIdx j = (j, 0) := by
  decide +kernel

theorem mulDiag4_one_right : ∀ i : Fin 14, mulDiag4 i tl4IdIdx = (i, 0) := by
  decide +kernel

/-- Topological associativity of the 14-diagram planar monoid (diagram + additive loop counts). -/
theorem mulDiag4_assoc :
    ∀ i j k : Fin 14,
      match mulDiag4 i j, mulDiag4 j k with
      | (ij, l1), (jk, r1) =>
          match mulDiag4 ij k, mulDiag4 i jk with
          | (ijk1, l2), (ijk2, r2) => ijk1 = ijk2 ∧ l1 + l2 = r1 + r2 := by
  decide +kernel

/-! ### The 14-Dimensional Temperley-Lieb Algebra `TL_4(phi)` over `Z[zeta_10]` -/

/-- Elements of `TL_4(phi)` over `Z[zeta_10]`, indexed by the `C_4 = 14` planar basis diagrams. -/
abbrev TL4 := Fin 14 → Zeta10

def tl4Zero : TL4 := fun _ => Zeta10.zero

def tl4Basis (d : Fin 14) : TL4 :=
  fun k => if k = d then Zeta10.one else Zeta10.zero

def tl4One : TL4 := tl4Basis tl4IdIdx
def tl4E0 : TL4 := tl4Basis tl4E0Idx
def tl4E1 : TL4 := tl4Basis tl4E1Idx
def tl4E2 : TL4 := tl4Basis tl4E2Idx

def tl4Add (x y : TL4) : TL4 := fun k => Zeta10.add (x k) (y k)
def tl4Sub (x y : TL4) : TL4 := fun k => Zeta10.sub (x k) (y k)
def tl4Smul (r : Zeta10) (x : TL4) : TL4 := fun k => Zeta10.mul r (x k)

/-- Exact bilinear multiplication in `TL_4(phi)` using `mulDiag4` and loop weight `phi^loops`. -/
def tl4Mul (x y : TL4) : TL4 :=
  fun k =>
    finSum (fun i : Fin 14 =>
      finSum (fun j : Fin 14 =>
        let p := mulDiag4 i j
        if p.1 = k then
          Zeta10.mul (Zeta10.mul (x i) (y j)) (Zeta10.pow Zeta10.phi p.2)
        else Zeta10.zero))

/-- Unnormalized exact Markov trace on `TL_4(phi)` using `traceLoops4`. -/
def tl4MarkovTrace (x : TL4) : Zeta10 :=
  finSum (fun d : Fin 14 =>
    Zeta10.mul (x d) (Zeta10.pow Zeta10.phi (traceLoops4 d)))

-- Local `finSum` lemmas over `Zeta10`

private theorem z10_pow_add (x : Zeta10) (m n : Nat) :
    Zeta10.pow x (m + n) = Zeta10.mul (Zeta10.pow x m) (Zeta10.pow x n) := by
  induction n with
  | zero => exact (Zeta10.mul_one _).symm
  | succ k ih =>
      change Zeta10.mul (Zeta10.pow x (m + k)) x = Zeta10.mul (Zeta10.pow x m) (Zeta10.mul (Zeta10.pow x k) x)
      rw [ih, Zeta10.mul_assoc]

private theorem finSum_zero_z10 {n : Nat} : finSum (fun _ : Fin n => Zeta10.zero) = Zeta10.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [finSum]
      rw [ih]
      exact Zeta10.add_zero _

private theorem finSum_congr_z10 {n : Nat} {f g : Fin n → Zeta10} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [finSum]
      rw [ih (fun i => h i.castSucc), h (Fin.last n)]

private theorem finSum_add_z10 {n : Nat} (f g : Fin n → Zeta10) :
    finSum (fun i => Zeta10.add (f i) (g i)) = Zeta10.add (finSum f) (finSum g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [finSum]
      rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
      change Zeta10.add (Zeta10.add (finSum _) (finSum _)) (Zeta10.add (f _) (g _)) =
        Zeta10.add (Zeta10.add (finSum _) (f _)) (Zeta10.add (finSum _) (g _))
      rw [Zeta10.add_assoc, Zeta10.add_assoc]
      congr 1
      rw [← Zeta10.add_assoc (finSum _), Zeta10.add_comm (finSum _), Zeta10.add_assoc]

private theorem finSum_mul_left_z10 {n : Nat} (c : Zeta10) (f : Fin n → Zeta10) :
    finSum (fun i => Zeta10.mul c (f i)) = Zeta10.mul c (finSum f) := by
  induction n with
  | zero => exact (Zeta10.mul_zero c).symm
  | succ n ih =>
      simp only [finSum]
      rw [ih (fun i => f i.castSucc)]
      exact (Zeta10.left_distrib c _ _).symm

private theorem finSum_mul_right_z10 {n : Nat} (f : Fin n → Zeta10) (c : Zeta10) :
    finSum (fun i => Zeta10.mul (f i) c) = Zeta10.mul (finSum f) c := by
  induction n with
  | zero => exact (Zeta10.zero_mul c).symm
  | succ n ih =>
      simp only [finSum]
      rw [ih (fun i => f i.castSucc)]
      exact (Zeta10.right_distrib _ _ c).symm

private theorem finSum_comm_z10 {m n : Nat} (f : Fin m → Fin n → Zeta10) :
    finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero =>
      simp only [finSum]
      exact finSum_zero_z10.symm
  | succ m ih =>
      simp only [finSum]
      rw [ih (fun i j => f i.castSucc j)]
      exact (finSum_add_z10 _ _).symm

private theorem finSum_single_z10 {n : Nat} (k : Fin n) (v : Zeta10) :
    finSum (fun i : Fin n => if i = k then v else Zeta10.zero) = v := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
      simp only [finSum]
      refine Fin.lastCases ?_ ?_ k
      · have hzero : finSum (fun i : Fin n => if i.castSucc = Fin.last n then v else Zeta10.zero) = Zeta10.zero := by
          have hfn : (fun i : Fin n => if i.castSucc = Fin.last n then v else Zeta10.zero) =
              (fun _ => Zeta10.zero) := by
            funext i
            have hne : i.castSucc ≠ Fin.last n := by
              intro h; have hv := congrArg Fin.val h; simp at hv; omega
            simp [hne]
          rw [hfn]
          exact finSum_zero_z10
        rw [hzero]
        simp only [↓reduceIte]
        exact Zeta10.zero_add v
      · intro j
        have hne : Fin.last n ≠ j.castSucc := by
          intro h; have hv := congrArg Fin.val h; simp at hv; omega
        simp only [hne, ↓reduceIte]
        have hcongr : (fun i : Fin n => if i.castSucc = j.castSucc then v else Zeta10.zero) =
            (fun i : Fin n => if i = j then v else Zeta10.zero) := by
          funext i; simp [Fin.castSucc_inj]
        rw [hcongr, ih j]
        exact Zeta10.add_zero v

private theorem finSum_single_right_z10 {n : Nat} (k : Fin n) (v : Zeta10) :
    finSum (fun i : Fin n => if k = i then v else Zeta10.zero) = v := by
  have h : (fun i : Fin n => if k = i then v else Zeta10.zero) =
      (fun i : Fin n => if i = k then v else Zeta10.zero) := by
    funext i
    by_cases hki : k = i
    · subst hki; simp
    · have hik : i ≠ k := fun h => hki h.symm
      simp [hki, hik]
  rw [h]
  exact finSum_single_z10 k v

-- Basis multiplication simplification lemmas

theorem tl4Mul_basis_right (x : TL4) (j : Fin 14) :
    tl4Mul x (tl4Basis j) = fun k =>
      finSum (fun i : Fin 14 =>
        let p := mulDiag4 i j
        if p.1 = k then Zeta10.mul (x i) (Zeta10.pow Zeta10.phi p.2) else Zeta10.zero) := by
  funext k
  unfold tl4Mul tl4Basis
  apply finSum_congr_z10; intro i
  have hinner :
      (fun j' : Fin 14 =>
        let p := mulDiag4 i j'
        if p.1 = k then
          Zeta10.mul (Zeta10.mul (x i) (if j' = j then Zeta10.one else Zeta10.zero))
            (Zeta10.pow Zeta10.phi p.2)
        else Zeta10.zero) =
      (fun j' : Fin 14 =>
        if j' = j then
          (let p := mulDiag4 i j
           if p.1 = k then Zeta10.mul (x i) (Zeta10.pow Zeta10.phi p.2) else Zeta10.zero)
        else Zeta10.zero) := by
    funext j'
    by_cases hj : j' = j
    · subst hj; simp only [↓reduceIte, Zeta10.mul_one]
    · simp only [hj, ↓reduceIte, Zeta10.mul_zero, Zeta10.zero_mul]
      split <;> rfl
  rw [hinner]
  exact finSum_single_z10 j _

theorem tl4Mul_basis_left (i : Fin 14) (y : TL4) :
    tl4Mul (tl4Basis i) y = fun k =>
      finSum (fun j : Fin 14 =>
        let p := mulDiag4 i j
        if p.1 = k then Zeta10.mul (y j) (Zeta10.pow Zeta10.phi p.2) else Zeta10.zero) := by
  funext k
  unfold tl4Mul tl4Basis
  have houter :
      (fun i' : Fin 14 =>
        finSum (fun j : Fin 14 =>
          let p := mulDiag4 i' j
          if p.1 = k then
            Zeta10.mul (Zeta10.mul (if i' = i then Zeta10.one else Zeta10.zero) (y j))
              (Zeta10.pow Zeta10.phi p.2)
          else Zeta10.zero)) =
      (fun i' : Fin 14 =>
        if i' = i then
          finSum (fun j : Fin 14 =>
            let p := mulDiag4 i j
            if p.1 = k then Zeta10.mul (y j) (Zeta10.pow Zeta10.phi p.2) else Zeta10.zero)
        else Zeta10.zero) := by
    funext i'
    by_cases hi : i' = i
    · subst hi
      simp only [↓reduceIte]
      apply finSum_congr_z10; intro j
      simp only [Zeta10.one_mul]
    · simp only [hi, ↓reduceIte]
      have hz : (fun j : Fin 14 =>
          let p := mulDiag4 i' j
          if p.1 = k then
            Zeta10.mul (Zeta10.mul Zeta10.zero (y j)) (Zeta10.pow Zeta10.phi p.2)
          else Zeta10.zero) = (fun _ => Zeta10.zero) := by
        funext j
        simp only [Zeta10.zero_mul]
        split <;> rfl
      rw [hz]
      exact finSum_zero_z10
  rw [houter]
  exact finSum_single_z10 i _

theorem tl4Mul_basis (i j : Fin 14) :
    tl4Mul (tl4Basis i) (tl4Basis j) =
      tl4Smul (Zeta10.pow Zeta10.phi (mulDiag4 i j).2) (tl4Basis (mulDiag4 i j).1) := by
  rw [tl4Mul_basis_right]
  funext k
  unfold tl4Basis tl4Smul
  have hfn :
      (fun i' : Fin 14 =>
        let p := mulDiag4 i' j
        if p.1 = k then
          Zeta10.mul (if i' = i then Zeta10.one else Zeta10.zero) (Zeta10.pow Zeta10.phi p.2)
        else Zeta10.zero) =
      (fun i' : Fin 14 =>
        if i' = i then
          if k = (mulDiag4 i j).1 then Zeta10.pow Zeta10.phi (mulDiag4 i j).2 else Zeta10.zero
        else Zeta10.zero) := by
    funext i'
    by_cases hi : i' = i
    · subst i'
      simp only [↓reduceIte, Zeta10.one_mul]
      by_cases hk : (mulDiag4 i j).1 = k
      · subst hk; simp
      · have hk' : k ≠ (mulDiag4 i j).1 := fun h => hk h.symm
        simp [hk, hk']
    · simp only [hi, ↓reduceIte, Zeta10.zero_mul]
      split <;> rfl
  rw [hfn, finSum_single_z10 i]
  by_cases hk : k = (mulDiag4 i j).1
  · subst hk; simp [Zeta10.mul_one]
  · simp [hk, Zeta10.mul_zero]

/-- Certified `Zeta10Algebra` instance for `TL_4(phi)` derived from `mulDiag4_assoc`,
    automatically endowing `TL_4(phi)` with `kauffman_braid_mul_inv`, `kauffman_artin_braid`,
    `kauffman_far_comm`, `kauffman_sigma_pow10_eq_one`, and `jw2_idempotent`. -/
instance instZeta10AlgebraTL4 : Zeta10Algebra TL4 where
  zero := tl4Zero
  one := tl4One
  add := tl4Add
  mul := tl4Mul
  smul := tl4Smul
  add_assoc x y z := by funext k; exact Zeta10.add_assoc _ _ _
  add_comm x y := by funext k; exact Zeta10.add_comm _ _
  zero_add x := by funext k; exact Zeta10.zero_add _
  mul_assoc x y z := by
    funext m
    unfold tl4Mul
    have hL :
        finSum (fun ab : Fin 14 =>
          finSum (fun k : Fin 14 =>
            let p2 := mulDiag4 ab k
            if p2.1 = m then
              Zeta10.mul
                (Zeta10.mul
                  (finSum (fun i : Fin 14 =>
                    finSum (fun j : Fin 14 =>
                      let p1 := mulDiag4 i j
                      if p1.1 = ab then
                        Zeta10.mul (Zeta10.mul (x i) (y j)) (Zeta10.pow Zeta10.phi p1.2)
                      else Zeta10.zero)))
                  (z k))
                (Zeta10.pow Zeta10.phi p2.2)
            else Zeta10.zero)) =
        finSum (fun i : Fin 14 =>
          finSum (fun j : Fin 14 =>
            finSum (fun k : Fin 14 =>
              let p1 := mulDiag4 i j
              let p2 := mulDiag4 p1.1 k
              if p2.1 = m then
                Zeta10.mul (Zeta10.mul (Zeta10.mul (x i) (y j)) (z k))
                  (Zeta10.pow Zeta10.phi (p1.2 + p2.2))
              else Zeta10.zero))) := by
      have step1 :
          finSum (fun ab : Fin 14 =>
            finSum (fun k : Fin 14 =>
              let p2 := mulDiag4 ab k
              if p2.1 = m then
                Zeta10.mul
                  (Zeta10.mul
                    (finSum (fun i : Fin 14 =>
                      finSum (fun j : Fin 14 =>
                        let p1 := mulDiag4 i j
                        if p1.1 = ab then
                          Zeta10.mul (Zeta10.mul (x i) (y j)) (Zeta10.pow Zeta10.phi p1.2)
                        else Zeta10.zero)))
                    (z k))
                  (Zeta10.pow Zeta10.phi p2.2)
              else Zeta10.zero)) =
          finSum (fun ab : Fin 14 =>
            finSum (fun k : Fin 14 =>
              finSum (fun i : Fin 14 =>
                finSum (fun j : Fin 14 =>
                  let p1 := mulDiag4 i j
                  let p2 := mulDiag4 ab k
                  if p1.1 = ab then
                    if p2.1 = m then
                      Zeta10.mul (Zeta10.mul (Zeta10.mul (x i) (y j)) (z k))
                        (Zeta10.pow Zeta10.phi (p1.2 + p2.2))
                    else Zeta10.zero
                  else Zeta10.zero)))) := by
        apply finSum_congr_z10; intro ab
        apply finSum_congr_z10; intro k
        by_cases hpm : (mulDiag4 ab k).1 = m
        · simp only [hpm, ↓reduceIte]
          rw [← finSum_mul_right_z10, ← finSum_mul_right_z10]
          apply finSum_congr_z10; intro i
          rw [← finSum_mul_right_z10, ← finSum_mul_right_z10]
          apply finSum_congr_z10; intro j
          by_cases hab : (mulDiag4 i j).1 = ab
          · simp only [hab, ↓reduceIte, z10_pow_add]
            rw [Zeta10.mul_assoc (Zeta10.mul (x i) (y j)) _ (z k)]
            rw [Zeta10.mul_comm (Zeta10.pow Zeta10.phi (mulDiag4 i j).2) (z k)]
            rw [← Zeta10.mul_assoc (Zeta10.mul (x i) (y j)) (z k)]
            exact Zeta10.mul_assoc _ _ _
          · simp only [hab, ↓reduceIte, Zeta10.zero_mul]
        · simp only [hpm, ↓reduceIte]
          symm
          have h0 : ∀ i : Fin 14,
              finSum (fun j : Fin 14 =>
                if (mulDiag4 i j).1 = ab then Zeta10.zero else Zeta10.zero) = Zeta10.zero := by
            intro i
            have : (fun j : Fin 14 =>
                if (mulDiag4 i j).1 = ab then Zeta10.zero else Zeta10.zero) =
                (fun _ => Zeta10.zero) := by funext j; split <;> rfl
            rw [this]; exact finSum_zero_z10
          have h00 : (fun i : Fin 14 =>
              finSum (fun j : Fin 14 =>
                if (mulDiag4 i j).1 = ab then Zeta10.zero else Zeta10.zero)) =
              (fun _ => Zeta10.zero) := by funext i; exact h0 i
          rw [h00]; exact finSum_zero_z10
      rw [step1]
      rw [finSum_comm_z10]
      conv => lhs; arg 1; ext k; rw [finSum_comm_z10]
      rw [finSum_comm_z10]
      conv => lhs; arg 1; ext i; rw [finSum_comm_z10]
      conv => lhs; arg 1; ext i; arg 1; ext ab; rw [finSum_comm_z10]
      conv => lhs; arg 1; ext i; rw [finSum_comm_z10]
      apply finSum_congr_z10; intro i
      apply finSum_congr_z10; intro j
      rw [finSum_comm_z10]
      apply finSum_congr_z10; intro k
      have hcoll :
          (fun ab : Fin 14 =>
            if (mulDiag4 i j).1 = ab then
              if (mulDiag4 ab k).1 = m then
                Zeta10.mul (Zeta10.mul (Zeta10.mul (x i) (y j)) (z k))
                  (Zeta10.pow Zeta10.phi ((mulDiag4 i j).2 + (mulDiag4 ab k).2))
              else Zeta10.zero
            else Zeta10.zero) =
          (fun ab : Fin 14 =>
            if (mulDiag4 i j).1 = ab then
              if (mulDiag4 (mulDiag4 i j).1 k).1 = m then
                Zeta10.mul (Zeta10.mul (Zeta10.mul (x i) (y j)) (z k))
                  (Zeta10.pow Zeta10.phi ((mulDiag4 i j).2 + (mulDiag4 (mulDiag4 i j).1 k).2))
              else Zeta10.zero
            else Zeta10.zero) := by
        funext ab
        by_cases h : (mulDiag4 i j).1 = ab
        · subst h; simp
        · simp [h]
      rw [hcoll]
      exact finSum_single_right_z10 (mulDiag4 i j).1 _
    have hR :
        finSum (fun i : Fin 14 =>
          finSum (fun bc : Fin 14 =>
            let p2 := mulDiag4 i bc
            if p2.1 = m then
              Zeta10.mul
                (Zeta10.mul (x i)
                  (finSum (fun j : Fin 14 =>
                    finSum (fun k : Fin 14 =>
                      let p1 := mulDiag4 j k
                      if p1.1 = bc then
                        Zeta10.mul (Zeta10.mul (y j) (z k)) (Zeta10.pow Zeta10.phi p1.2)
                      else Zeta10.zero))))
                (Zeta10.pow Zeta10.phi p2.2)
            else Zeta10.zero)) =
        finSum (fun i : Fin 14 =>
          finSum (fun j : Fin 14 =>
            finSum (fun k : Fin 14 =>
              let p1 := mulDiag4 j k
              let p2 := mulDiag4 i p1.1
              if p2.1 = m then
                Zeta10.mul (Zeta10.mul (Zeta10.mul (x i) (y j)) (z k))
                  (Zeta10.pow Zeta10.phi (p1.2 + p2.2))
              else Zeta10.zero))) := by
      apply finSum_congr_z10; intro i
      have step1 :
          finSum (fun bc : Fin 14 =>
            let p2 := mulDiag4 i bc
            if p2.1 = m then
              Zeta10.mul
                (Zeta10.mul (x i)
                  (finSum (fun j : Fin 14 =>
                    finSum (fun k : Fin 14 =>
                      let p1 := mulDiag4 j k
                      if p1.1 = bc then
                        Zeta10.mul (Zeta10.mul (y j) (z k)) (Zeta10.pow Zeta10.phi p1.2)
                      else Zeta10.zero))))
                (Zeta10.pow Zeta10.phi p2.2)
            else Zeta10.zero) =
          finSum (fun bc : Fin 14 =>
            finSum (fun j : Fin 14 =>
              finSum (fun k : Fin 14 =>
                let p1 := mulDiag4 j k
                let p2 := mulDiag4 i bc
                if p1.1 = bc then
                  if p2.1 = m then
                    Zeta10.mul (Zeta10.mul (Zeta10.mul (x i) (y j)) (z k))
                      (Zeta10.pow Zeta10.phi (p1.2 + p2.2))
                  else Zeta10.zero
                else Zeta10.zero))) := by
        apply finSum_congr_z10; intro bc
        by_cases hpm : (mulDiag4 i bc).1 = m
        · simp only [hpm, ↓reduceIte]
          rw [← finSum_mul_left_z10, ← finSum_mul_right_z10]
          apply finSum_congr_z10; intro j
          rw [← finSum_mul_left_z10, ← finSum_mul_right_z10]
          apply finSum_congr_z10; intro k
          by_cases hbc : (mulDiag4 j k).1 = bc
          · simp only [hbc, ↓reduceIte, z10_pow_add]
            rw [← Zeta10.mul_assoc (x i), ← Zeta10.mul_assoc (x i)]
            exact Zeta10.mul_assoc _ _ _
          · simp only [hbc, ↓reduceIte, Zeta10.mul_zero, Zeta10.zero_mul]
        · simp only [hpm, ↓reduceIte]
          symm
          have h0 : ∀ j : Fin 14,
              finSum (fun k : Fin 14 =>
                if (mulDiag4 j k).1 = bc then Zeta10.zero else Zeta10.zero) = Zeta10.zero := by
            intro j
            have : (fun k : Fin 14 =>
                if (mulDiag4 j k).1 = bc then Zeta10.zero else Zeta10.zero) =
                (fun _ => Zeta10.zero) := by funext k; split <;> rfl
            rw [this]; exact finSum_zero_z10
          have h00 : (fun j : Fin 14 =>
              finSum (fun k : Fin 14 =>
                if (mulDiag4 j k).1 = bc then Zeta10.zero else Zeta10.zero)) =
              (fun _ => Zeta10.zero) := by funext j; exact h0 j
          rw [h00]; exact finSum_zero_z10
      rw [step1]
      rw [finSum_comm_z10]
      apply finSum_congr_z10; intro j
      rw [finSum_comm_z10]
      apply finSum_congr_z10; intro k
      have hcoll :
          (fun bc : Fin 14 =>
            if (mulDiag4 j k).1 = bc then
              if (mulDiag4 i bc).1 = m then
                Zeta10.mul (Zeta10.mul (Zeta10.mul (x i) (y j)) (z k))
                  (Zeta10.pow Zeta10.phi ((mulDiag4 j k).2 + (mulDiag4 i bc).2))
              else Zeta10.zero
            else Zeta10.zero) =
          (fun bc : Fin 14 =>
            if (mulDiag4 j k).1 = bc then
              if (mulDiag4 i (mulDiag4 j k).1).1 = m then
                Zeta10.mul (Zeta10.mul (Zeta10.mul (x i) (y j)) (z k))
                  (Zeta10.pow Zeta10.phi ((mulDiag4 j k).2 + (mulDiag4 i (mulDiag4 j k).1).2))
              else Zeta10.zero
            else Zeta10.zero) := by
        funext bc
        by_cases h : (mulDiag4 j k).1 = bc
        · subst h; simp
        · simp [h]
      rw [hcoll]
      exact finSum_single_right_z10 (mulDiag4 j k).1 _
    rw [hL, hR]
    apply finSum_congr_z10; intro i
    apply finSum_congr_z10; intro j
    apply finSum_congr_z10; intro k
    have hd : (mulDiag4 (mulDiag4 i j).1 k).1 = (mulDiag4 i (mulDiag4 j k).1).1 :=
      (mulDiag4_assoc i j k).1
    have hl : (mulDiag4 i j).2 + (mulDiag4 (mulDiag4 i j).1 k).2 =
        (mulDiag4 j k).2 + (mulDiag4 i (mulDiag4 j k).1).2 :=
      (mulDiag4_assoc i j k).2
    simp only [hd, hl]
  one_mul x := by
    change tl4Mul (tl4Basis tl4IdIdx) x = x
    rw [tl4Mul_basis_left]
    funext k
    have hfn :
        (fun j : Fin 14 =>
          let p := mulDiag4 tl4IdIdx j
          if p.1 = k then Zeta10.mul (x j) (Zeta10.pow Zeta10.phi p.2) else Zeta10.zero) =
        (fun j : Fin 14 => if j = k then x k else Zeta10.zero) := by
      funext j
      rw [mulDiag4_one_left j]
      by_cases hj : j = k
      · subst hj; simp [Zeta10.pow, Zeta10.mul_one]
      · simp [hj]
    rw [hfn]
    exact finSum_single_z10 k (x k)
  mul_one x := by
    change tl4Mul x (tl4Basis tl4IdIdx) = x
    rw [tl4Mul_basis_right]
    funext k
    have hfn :
        (fun i : Fin 14 =>
          let p := mulDiag4 i tl4IdIdx
          if p.1 = k then Zeta10.mul (x i) (Zeta10.pow Zeta10.phi p.2) else Zeta10.zero) =
        (fun i : Fin 14 => if i = k then x k else Zeta10.zero) := by
      funext i
      rw [mulDiag4_one_right i]
      by_cases hi : i = k
      · subst hi; simp [Zeta10.pow, Zeta10.mul_one]
      · simp [hi]
    rw [hfn]
    exact finSum_single_z10 k (x k)
  left_distrib x y z := by
    funext k
    unfold tl4Mul tl4Add
    rw [← finSum_add_z10]
    apply finSum_congr_z10; intro i
    rw [← finSum_add_z10]
    apply finSum_congr_z10; intro j
    by_cases hk : (mulDiag4 i j).1 = k
    · simp only [hk, ↓reduceIte, Zeta10.left_distrib, Zeta10.right_distrib]
    · simp only [hk, ↓reduceIte, Zeta10.add_zero]
  right_distrib x y z := by
    funext k
    unfold tl4Mul tl4Add
    rw [← finSum_add_z10]
    apply finSum_congr_z10; intro i
    rw [← finSum_add_z10]
    apply finSum_congr_z10; intro j
    by_cases hk : (mulDiag4 i j).1 = k
    · simp only [hk, ↓reduceIte, Zeta10.right_distrib]
    · simp only [hk, ↓reduceIte, Zeta10.add_zero]
  smul_zero r := by funext k; exact Zeta10.mul_zero r
  zero_smul x := by funext k; exact Zeta10.zero_mul (x k)
  one_smul x := by funext k; exact Zeta10.one_mul (x k)
  smul_add r x y := by funext k; exact Zeta10.left_distrib r (x k) (y k)
  add_smul r s x := by funext k; exact Zeta10.right_distrib r s (x k)
  mul_smul r s x := by funext k; exact Zeta10.mul_assoc r s (x k)
  smul_mul_assoc r x y := by
    funext k
    unfold tl4Mul tl4Smul
    rw [← finSum_mul_left_z10]
    apply finSum_congr_z10; intro i
    rw [← finSum_mul_left_z10]
    apply finSum_congr_z10; intro j
    by_cases hk : (mulDiag4 i j).1 = k
    · simp only [hk, ↓reduceIte, Zeta10.mul_assoc]
    · simp only [hk, ↓reduceIte, Zeta10.mul_zero]
  mul_smul_comm r x y := by
    funext k
    unfold tl4Mul tl4Smul
    rw [← finSum_mul_left_z10]
    apply finSum_congr_z10; intro i
    rw [← finSum_mul_left_z10]
    apply finSum_congr_z10; intro j
    by_cases hk : (mulDiag4 i j).1 = k
    · simp only [hk, ↓reduceIte]
      rw [← Zeta10.mul_assoc (x i) r (y j), Zeta10.mul_comm (x i) r,
          Zeta10.mul_assoc r (x i) (y j), Zeta10.mul_assoc]
    · simp only [hk, ↓reduceIte, Zeta10.mul_zero]

/-! ### Exact Temperley-Lieb Generator Relations in `TL_4(phi)` -/

theorem tl4_e0_sq : tl4Mul tl4E0 tl4E0 = tl4Smul Zeta10.phi tl4E0 := by
  change tl4Mul (tl4Basis tl4E0Idx) (tl4Basis tl4E0Idx) = tl4Smul Zeta10.phi (tl4Basis tl4E0Idx)
  rw [tl4Mul_basis]; rfl

theorem tl4_e1_sq : tl4Mul tl4E1 tl4E1 = tl4Smul Zeta10.phi tl4E1 := by
  change tl4Mul (tl4Basis tl4E1Idx) (tl4Basis tl4E1Idx) = tl4Smul Zeta10.phi (tl4Basis tl4E1Idx)
  rw [tl4Mul_basis]; rfl

theorem tl4_e2_sq : tl4Mul tl4E2 tl4E2 = tl4Smul Zeta10.phi tl4E2 := by
  change tl4Mul (tl4Basis tl4E2Idx) (tl4Basis tl4E2Idx) = tl4Smul Zeta10.phi (tl4Basis tl4E2Idx)
  rw [tl4Mul_basis]; rfl

theorem tl4_e_sq :
    tl4Mul tl4E0 tl4E0 = tl4Smul Zeta10.phi tl4E0 ∧
    tl4Mul tl4E1 tl4E1 = tl4Smul Zeta10.phi tl4E1 ∧
    tl4Mul tl4E2 tl4E2 = tl4Smul Zeta10.phi tl4E2 :=
  ⟨tl4_e0_sq, tl4_e1_sq, tl4_e2_sq⟩

private theorem tl4_basis_triple (i j k : Fin 14) :
    tl4Mul (tl4Mul (tl4Basis i) (tl4Basis j)) (tl4Basis k) =
      tl4Smul (Zeta10.pow Zeta10.phi ((mulDiag4 i j).2 + (mulDiag4 (mulDiag4 i j).1 k).2))
        (tl4Basis (mulDiag4 (mulDiag4 i j).1 k).1) := by
  rw [tl4Mul_basis]
  change Zeta10Algebra.mul (Zeta10Algebra.smul _ _) _ = _
  rw [Zeta10Algebra.smul_mul_assoc]
  change tl4Smul _ (tl4Mul (tl4Basis _) (tl4Basis _)) = _
  rw [tl4Mul_basis]
  change Zeta10Algebra.smul _ (Zeta10Algebra.smul _ _) = _
  rw [← Zeta10Algebra.mul_smul, ← z10_pow_add]
  rfl

theorem tl4_jones_rel :
    tl4Mul (tl4Mul tl4E0 tl4E1) tl4E0 = tl4E0 ∧
    tl4Mul (tl4Mul tl4E1 tl4E0) tl4E1 = tl4E1 ∧
    tl4Mul (tl4Mul tl4E1 tl4E2) tl4E1 = tl4E1 ∧
    tl4Mul (tl4Mul tl4E2 tl4E1) tl4E2 = tl4E2 ∧
    tl4Mul tl4E0 tl4E2 = tl4Mul tl4E2 tl4E0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change tl4Mul (tl4Mul (tl4Basis tl4E0Idx) (tl4Basis tl4E1Idx)) (tl4Basis tl4E0Idx) = tl4Basis tl4E0Idx
    rw [tl4_basis_triple]
    have hd : (mulDiag4 (mulDiag4 tl4E0Idx tl4E1Idx).1 tl4E0Idx).1 = tl4E0Idx := by decide +kernel
    have hl : (mulDiag4 tl4E0Idx tl4E1Idx).2 + (mulDiag4 (mulDiag4 tl4E0Idx tl4E1Idx).1 tl4E0Idx).2 = 0 := by decide +kernel
    rw [hd, hl]; exact Zeta10Algebra.one_smul _
  · change tl4Mul (tl4Mul (tl4Basis tl4E1Idx) (tl4Basis tl4E0Idx)) (tl4Basis tl4E1Idx) = tl4Basis tl4E1Idx
    rw [tl4_basis_triple]
    have hd : (mulDiag4 (mulDiag4 tl4E1Idx tl4E0Idx).1 tl4E1Idx).1 = tl4E1Idx := by decide +kernel
    have hl : (mulDiag4 tl4E1Idx tl4E0Idx).2 + (mulDiag4 (mulDiag4 tl4E1Idx tl4E0Idx).1 tl4E1Idx).2 = 0 := by decide +kernel
    rw [hd, hl]; exact Zeta10Algebra.one_smul _
  · change tl4Mul (tl4Mul (tl4Basis tl4E1Idx) (tl4Basis tl4E2Idx)) (tl4Basis tl4E1Idx) = tl4Basis tl4E1Idx
    rw [tl4_basis_triple]
    have hd : (mulDiag4 (mulDiag4 tl4E1Idx tl4E2Idx).1 tl4E1Idx).1 = tl4E1Idx := by decide +kernel
    have hl : (mulDiag4 tl4E1Idx tl4E2Idx).2 + (mulDiag4 (mulDiag4 tl4E1Idx tl4E2Idx).1 tl4E1Idx).2 = 0 := by decide +kernel
    rw [hd, hl]; exact Zeta10Algebra.one_smul _
  · change tl4Mul (tl4Mul (tl4Basis tl4E2Idx) (tl4Basis tl4E1Idx)) (tl4Basis tl4E2Idx) = tl4Basis tl4E2Idx
    rw [tl4_basis_triple]
    have hd : (mulDiag4 (mulDiag4 tl4E2Idx tl4E1Idx).1 tl4E2Idx).1 = tl4E2Idx := by decide +kernel
    have hl : (mulDiag4 tl4E2Idx tl4E1Idx).2 + (mulDiag4 (mulDiag4 tl4E2Idx tl4E1Idx).1 tl4E2Idx).2 = 0 := by decide +kernel
    rw [hd, hl]; exact Zeta10Algebra.one_smul _
  · change tl4Mul (tl4Basis tl4E0Idx) (tl4Basis tl4E2Idx) = tl4Mul (tl4Basis tl4E2Idx) (tl4Basis tl4E0Idx)
    rw [tl4Mul_basis, tl4Mul_basis]
    have h : mulDiag4 tl4E0Idx tl4E2Idx = mulDiag4 tl4E2Idx tl4E0Idx := by decide +kernel
    rw [h]

/-- Exact topological Markov loop counts on the identity (`4` loops) and generators `e_0, e_1, e_2` (`3` loops each). -/
theorem traceLoops4_id_and_e :
    traceLoops4 tl4IdIdx = 4 ∧
    traceLoops4 tl4E0Idx = 3 ∧
    traceLoops4 tl4E1Idx = 3 ∧
    traceLoops4 tl4E2Idx = 3 := by
  decide +kernel

/-- Concrete 4-strand Kauffman-Artin braid group relations and order-10 torsion in `TL_4(phi)`,
    inherited directly from `instZeta10AlgebraTL4`. -/
theorem tl4_braid_relations :
    let s0 := Zeta10Algebra.kauffmanSigma tl4E0
    let s1 := Zeta10Algebra.kauffmanSigma tl4E1
    let s2 := Zeta10Algebra.kauffmanSigma tl4E2
    tl4Mul (tl4Mul s0 s1) s0 = tl4Mul (tl4Mul s1 s0) s1 ∧
    tl4Mul (tl4Mul s1 s2) s1 = tl4Mul (tl4Mul s2 s1) s2 ∧
    tl4Mul s0 s2 = tl4Mul s2 s0 ∧
    Zeta10Algebra.pow s0 10 = tl4One ∧
    Zeta10Algebra.pow s1 10 = tl4One ∧
    Zeta10Algebra.pow s2 10 = tl4One := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Zeta10Algebra.kauffman_artin_braid tl4E0 tl4E1 tl4_e0_sq tl4_e1_sq
      tl4_jones_rel.1 tl4_jones_rel.2.1
  · exact Zeta10Algebra.kauffman_artin_braid tl4E1 tl4E2 tl4_e1_sq tl4_e2_sq
      tl4_jones_rel.2.2.1 tl4_jones_rel.2.2.2.1
  · exact Zeta10Algebra.kauffman_far_comm tl4E0 tl4E2 tl4_jones_rel.2.2.2.2
  · exact Zeta10Algebra.kauffman_sigma_pow10_eq_one tl4E0 tl4_e0_sq
  · exact Zeta10Algebra.kauffman_sigma_pow10_eq_one tl4E1 tl4_e1_sq
  · exact Zeta10Algebra.kauffman_sigma_pow10_eq_one tl4E2 tl4_e2_sq

/-! ### Exact Wenzl Recursion for `JW_4` & Machine-Checked Kernel Certificate -/

/-- Wenzl recursion step 1: `JW_2 = 1 - phi^{-1} • e_0`. -/
def tl4JW2 : TL4 := tl4Sub tl4One (tl4Smul Zeta10.phiInv tl4E0)

/-- Wenzl recursion step 2: `JW_3 = JW_2 - 1 • (JW_2 * e_1 * JW_2)`. -/
def tl4JW3 : TL4 := tl4Sub tl4JW2 (tl4Mul (tl4Mul tl4JW2 tl4E1) tl4JW2)

/-- Wenzl recursion step 3: `JW_4 = JW_3 - phi • (JW_3 * e_2 * JW_3)`. -/
def jw4 : TL4 := tl4Sub tl4JW3 (tl4Smul Zeta10.phi (tl4Mul (tl4Mul tl4JW3 tl4E2) tl4JW3))

-- Concrete coefficient functions (cutting nested closure re-evaluation in proofs)

private def jw2Coeffs (k : Fin 14) : Zeta10 :=
  match k.val with
  | 4  => Zeta10.neg Zeta10.phiInv
  | 10 => Zeta10.one
  | _  => Zeta10.zero

private def jw3Coeffs (k : Fin 14) : Zeta10 :=
  match k.val with
  | 3  => Zeta10.phiInv
  | 4  => Zeta10.neg Zeta10.one
  | 8  => Zeta10.neg Zeta10.one
  | 10 => Zeta10.one
  | 12 => Zeta10.phiInv
  | _  => Zeta10.zero

private def jw4Coeffs (k : Fin 14) : Zeta10 :=
  match k.val with
  | 0  => Zeta10.add Zeta10.one Zeta10.phi
  | 1  => Zeta10.neg Zeta10.phi
  | 2  => Zeta10.neg Zeta10.one
  | 3  => Zeta10.phi
  | 4  => Zeta10.neg Zeta10.phi
  | 5  => Zeta10.neg Zeta10.phi
  | 6  => Zeta10.one
  | 7  => Zeta10.phi
  | 8  => Zeta10.neg (Zeta10.add Zeta10.one Zeta10.phi)
  | 9  => Zeta10.neg Zeta10.phi
  | 10 => Zeta10.one
  | 11 => Zeta10.phi
  | 12 => Zeta10.phi
  | _  => Zeta10.neg Zeta10.one

private theorem tl4JW2_eq : tl4JW2 = jw2Coeffs := by
  funext k
  have h : ∀ i : Fin 14, tl4JW2 i = jw2Coeffs i := by decide +kernel
  exact h k

private theorem tl4Mul_jw2_e1_eq :
    tl4Mul tl4JW2 tl4E1 =
      fun k => match k.val with
        | 8  => Zeta10.one
        | 12 => Zeta10.neg Zeta10.phiInv
        | _  => Zeta10.zero := by
  rw [tl4JW2_eq]
  change tl4Mul jw2Coeffs (tl4Basis tl4E1Idx) = _
  rw [tl4Mul_basis_right]
  funext k
  have h : ∀ i : Fin 14,
      finSum (fun a : Fin 14 =>
        let p := mulDiag4 a tl4E1Idx
        if p.1 = i then Zeta10.mul (jw2Coeffs a) (Zeta10.pow Zeta10.phi p.2) else Zeta10.zero) =
      (match i.val with
        | 8  => Zeta10.one
        | 12 => Zeta10.neg Zeta10.phiInv
        | _  => Zeta10.zero) := by decide +kernel
  exact h k

private theorem tl4JW3_eq : tl4JW3 = jw3Coeffs := by
  unfold tl4JW3
  rw [tl4Mul_jw2_e1_eq]
  have hjw2_lin : tl4JW2 = tl4Add (tl4Basis tl4IdIdx) (tl4Smul (Zeta10.neg Zeta10.phiInv) (tl4Basis tl4E0Idx)) := by
    funext k
    have h : ∀ i : Fin 14,
        tl4JW2 i = tl4Add (tl4Basis tl4IdIdx) (tl4Smul (Zeta10.neg Zeta10.phiInv) (tl4Basis tl4E0Idx)) i := by
      decide +kernel
    exact h k
  let m21 : TL4 := fun k => match k.val with
    | 8  => Zeta10.one
    | 12 => Zeta10.neg Zeta10.phiInv
    | _  => Zeta10.zero
  have hprod : tl4Mul m21 tl4JW2 =
      tl4Add (tl4Mul m21 (tl4Basis tl4IdIdx))
        (tl4Smul (Zeta10.neg Zeta10.phiInv) (tl4Mul m21 (tl4Basis tl4E0Idx))) := by
    rw [hjw2_lin]
    change Zeta10Algebra.mul m21 (Zeta10Algebra.add _ (Zeta10Algebra.smul _ _)) = _
    rw [Zeta10Algebra.left_distrib, Zeta10Algebra.mul_smul_comm]
    rfl
  change tl4Sub tl4JW2 (tl4Mul m21 tl4JW2) = jw3Coeffs
  rw [hprod, tl4JW2_eq, tl4Mul_basis_right m21 tl4IdIdx, tl4Mul_basis_right m21 tl4E0Idx]
  funext k
  have h : ∀ i : Fin 14,
      tl4Sub jw2Coeffs
        (tl4Add
          (fun x => finSum (fun a : Fin 14 =>
            let p := mulDiag4 a tl4IdIdx
            if p.1 = x then Zeta10.mul (m21 a) (Zeta10.pow Zeta10.phi p.2) else Zeta10.zero))
          (tl4Smul (Zeta10.neg Zeta10.phiInv)
            (fun x => finSum (fun a : Fin 14 =>
              let p := mulDiag4 a tl4E0Idx
              if p.1 = x then Zeta10.mul (m21 a) (Zeta10.pow Zeta10.phi p.2) else Zeta10.zero)))) i =
      jw3Coeffs i := by decide +kernel
  exact h k

private theorem tl4Mul_jw3_e2_eq :
    tl4Mul tl4JW3 tl4E2 =
      fun k => match k.val with
        | 0  => Zeta10.neg Zeta10.one
        | 1  => Zeta10.phiInv
        | 9  => Zeta10.one
        | 11 => Zeta10.neg Zeta10.one
        | 13 => Zeta10.phiInv
        | _  => Zeta10.zero := by
  rw [tl4JW3_eq]
  change tl4Mul jw3Coeffs (tl4Basis tl4E2Idx) = _
  rw [tl4Mul_basis_right]
  funext k
  have h : ∀ i : Fin 14,
      finSum (fun a : Fin 14 =>
        let p := mulDiag4 a tl4E2Idx
        if p.1 = i then Zeta10.mul (jw3Coeffs a) (Zeta10.pow Zeta10.phi p.2) else Zeta10.zero) =
      (match i.val with
        | 0  => Zeta10.neg Zeta10.one
        | 1  => Zeta10.phiInv
        | 9  => Zeta10.one
        | 11 => Zeta10.neg Zeta10.one
        | 13 => Zeta10.phiInv
        | _  => Zeta10.zero) := by decide +kernel
  exact h k

private theorem tl4JW4_eq : jw4 = jw4Coeffs := by
  unfold jw4
  rw [tl4Mul_jw3_e2_eq]
  have hjw3_lin : tl4JW3 =
      tl4Add (tl4Smul Zeta10.phiInv (tl4Basis ⟨3, by decide⟩))
        (tl4Add (tl4Smul (Zeta10.neg Zeta10.one) (tl4Basis ⟨4, by decide⟩))
          (tl4Add (tl4Smul (Zeta10.neg Zeta10.one) (tl4Basis ⟨8, by decide⟩))
            (tl4Add (tl4Basis ⟨10, by decide⟩)
              (tl4Smul Zeta10.phiInv (tl4Basis ⟨12, by decide⟩))))) := by
    rw [tl4JW3_eq]
    funext k
    have h : ∀ i : Fin 14,
        jw3Coeffs i =
        tl4Add (tl4Smul Zeta10.phiInv (tl4Basis ⟨3, by decide⟩))
          (tl4Add (tl4Smul (Zeta10.neg Zeta10.one) (tl4Basis ⟨4, by decide⟩))
            (tl4Add (tl4Smul (Zeta10.neg Zeta10.one) (tl4Basis ⟨8, by decide⟩))
              (tl4Add (tl4Basis ⟨10, by decide⟩)
                (tl4Smul Zeta10.phiInv (tl4Basis ⟨12, by decide⟩))))) i := by decide +kernel
    exact h k
  let m32 : TL4 := fun k => match k.val with
    | 0  => Zeta10.neg Zeta10.one
    | 1  => Zeta10.phiInv
    | 9  => Zeta10.one
    | 11 => Zeta10.neg Zeta10.one
    | 13 => Zeta10.phiInv
    | _  => Zeta10.zero
  have hprod : tl4Mul m32 tl4JW3 =
      tl4Add (tl4Smul Zeta10.phiInv (tl4Mul m32 (tl4Basis ⟨3, by decide⟩)))
        (tl4Add (tl4Smul (Zeta10.neg Zeta10.one) (tl4Mul m32 (tl4Basis ⟨4, by decide⟩)))
          (tl4Add (tl4Smul (Zeta10.neg Zeta10.one) (tl4Mul m32 (tl4Basis ⟨8, by decide⟩)))
            (tl4Add (tl4Mul m32 (tl4Basis ⟨10, by decide⟩))
              (tl4Smul Zeta10.phiInv (tl4Mul m32 (tl4Basis ⟨12, by decide⟩)))))) := by
    rw [hjw3_lin]
    change Zeta10Algebra.mul m32
      (Zeta10Algebra.add (Zeta10Algebra.smul _ _)
        (Zeta10Algebra.add (Zeta10Algebra.smul _ _)
          (Zeta10Algebra.add (Zeta10Algebra.smul _ _)
            (Zeta10Algebra.add _ (Zeta10Algebra.smul _ _))))) = _
    simp only [Zeta10Algebra.left_distrib, Zeta10Algebra.mul_smul_comm]
    rfl
  change tl4Sub tl4JW3 (tl4Smul Zeta10.phi (tl4Mul m32 tl4JW3)) = jw4Coeffs
  rw [hprod, tl4JW3_eq,
      tl4Mul_basis_right m32 ⟨3, by decide⟩,
      tl4Mul_basis_right m32 ⟨4, by decide⟩,
      tl4Mul_basis_right m32 ⟨8, by decide⟩,
      tl4Mul_basis_right m32 ⟨10, by decide⟩,
      tl4Mul_basis_right m32 ⟨12, by decide⟩]
  funext k
  have h : ∀ i : Fin 14,
      tl4Sub jw3Coeffs
        (tl4Smul Zeta10.phi
          (tl4Add (tl4Smul Zeta10.phiInv
              (fun x => finSum (fun a : Fin 14 =>
                let p := mulDiag4 a ⟨3, by decide⟩
                if p.1 = x then Zeta10.mul (m32 a) (Zeta10.pow Zeta10.phi p.2) else Zeta10.zero)))
            (tl4Add (tl4Smul (Zeta10.neg Zeta10.one)
                (fun x => finSum (fun a : Fin 14 =>
                  let p := mulDiag4 a ⟨4, by decide⟩
                  if p.1 = x then Zeta10.mul (m32 a) (Zeta10.pow Zeta10.phi p.2) else Zeta10.zero)))
              (tl4Add (tl4Smul (Zeta10.neg Zeta10.one)
                  (fun x => finSum (fun a : Fin 14 =>
                    let p := mulDiag4 a ⟨8, by decide⟩
                    if p.1 = x then Zeta10.mul (m32 a) (Zeta10.pow Zeta10.phi p.2) else Zeta10.zero)))
                (tl4Add
                  (fun x => finSum (fun a : Fin 14 =>
                    let p := mulDiag4 a ⟨10, by decide⟩
                    if p.1 = x then Zeta10.mul (m32 a) (Zeta10.pow Zeta10.phi p.2) else Zeta10.zero))
                  (tl4Smul Zeta10.phiInv
                    (fun x => finSum (fun a : Fin 14 =>
                      let p := mulDiag4 a ⟨12, by decide⟩
                      if p.1 = x then Zeta10.mul (m32 a) (Zeta10.pow Zeta10.phi p.2) else Zeta10.zero)))))))) i =
      jw4Coeffs i := by decide +kernel
  exact h k

-- Direct generator annihilation (3 generators left + 3 generators right)

private theorem jw4_annih_e0_left : tl4Mul tl4E0 jw4 = tl4Zero := by
  rw [tl4JW4_eq]
  change tl4Mul (tl4Basis tl4E0Idx) jw4Coeffs = tl4Zero
  rw [tl4Mul_basis_left]
  funext k
  have h : ∀ b : Fin 14,
      finSum (fun j : Fin 14 =>
        let p := mulDiag4 tl4E0Idx j
        if p.1 = b then Zeta10.mul (jw4Coeffs j) (Zeta10.pow Zeta10.phi p.2) else Zeta10.zero) =
      Zeta10.zero := by decide +kernel
  exact h k

private theorem jw4_annih_e1_left : tl4Mul tl4E1 jw4 = tl4Zero := by
  rw [tl4JW4_eq]
  change tl4Mul (tl4Basis tl4E1Idx) jw4Coeffs = tl4Zero
  rw [tl4Mul_basis_left]
  funext k
  have h : ∀ b : Fin 14,
      finSum (fun j : Fin 14 =>
        let p := mulDiag4 tl4E1Idx j
        if p.1 = b then Zeta10.mul (jw4Coeffs j) (Zeta10.pow Zeta10.phi p.2) else Zeta10.zero) =
      Zeta10.zero := by decide +kernel
  exact h k

private theorem jw4_annih_e2_left : tl4Mul tl4E2 jw4 = tl4Zero := by
  rw [tl4JW4_eq]
  change tl4Mul (tl4Basis tl4E2Idx) jw4Coeffs = tl4Zero
  rw [tl4Mul_basis_left]
  funext k
  have h : ∀ b : Fin 14,
      finSum (fun j : Fin 14 =>
        let p := mulDiag4 tl4E2Idx j
        if p.1 = b then Zeta10.mul (jw4Coeffs j) (Zeta10.pow Zeta10.phi p.2) else Zeta10.zero) =
      Zeta10.zero := by decide +kernel
  exact h k

private theorem jw4_annih_e0_right : tl4Mul jw4 tl4E0 = tl4Zero := by
  rw [tl4JW4_eq]
  change tl4Mul jw4Coeffs (tl4Basis tl4E0Idx) = tl4Zero
  rw [tl4Mul_basis_right]
  funext k
  have h : ∀ b : Fin 14,
      finSum (fun i : Fin 14 =>
        let p := mulDiag4 i tl4E0Idx
        if p.1 = b then Zeta10.mul (jw4Coeffs i) (Zeta10.pow Zeta10.phi p.2) else Zeta10.zero) =
      Zeta10.zero := by decide +kernel
  exact h k

private theorem jw4_annih_e1_right : tl4Mul jw4 tl4E1 = tl4Zero := by
  rw [tl4JW4_eq]
  change tl4Mul jw4Coeffs (tl4Basis tl4E1Idx) = tl4Zero
  rw [tl4Mul_basis_right]
  funext k
  have h : ∀ b : Fin 14,
      finSum (fun i : Fin 14 =>
        let p := mulDiag4 i tl4E1Idx
        if p.1 = b then Zeta10.mul (jw4Coeffs i) (Zeta10.pow Zeta10.phi p.2) else Zeta10.zero) =
      Zeta10.zero := by decide +kernel
  exact h k

private theorem jw4_annih_e2_right : tl4Mul jw4 tl4E2 = tl4Zero := by
  rw [tl4JW4_eq]
  change tl4Mul jw4Coeffs (tl4Basis tl4E2Idx) = tl4Zero
  rw [tl4Mul_basis_right]
  funext k
  have h : ∀ b : Fin 14,
      finSum (fun i : Fin 14 =>
        let p := mulDiag4 i tl4E2Idx
        if p.1 = b then Zeta10.mul (jw4Coeffs i) (Zeta10.pow Zeta10.phi p.2) else Zeta10.zero) =
      Zeta10.zero := by decide +kernel
  exact h k

/-- Every non-identity planar diagram in `TL_4` has a bottom cup (`d * e_i = phi • d`). -/
theorem tl4_nonid_has_bottom_cup :
    ∀ d : Fin 14, d ≠ tl4IdIdx →
      mulDiag4 d tl4E0Idx = (d, 1) ∨ mulDiag4 d tl4E1Idx = (d, 1) ∨ mulDiag4 d tl4E2Idx = (d, 1) := by
  decide +kernel

/-- Every non-identity planar diagram in `TL_4` has a top cap (`e_j * d = phi • d`). -/
theorem tl4_nonid_has_top_cap :
    ∀ d : Fin 14, d ≠ tl4IdIdx →
      mulDiag4 tl4E0Idx d = (d, 1) ∨ mulDiag4 tl4E1Idx d = (d, 1) ∨ mulDiag4 tl4E2Idx d = (d, 1) := by
  decide +kernel

/-- Every non-identity basis diagram left-annihilates `JW_4`; the identity preserves `JW_4`. -/
theorem jw4_basis_left (d : Fin 14) :
    tl4Mul (tl4Basis d) jw4 = if d = tl4IdIdx then jw4 else tl4Zero := by
  by_cases hd : d = tl4IdIdx
  · subst hd
    simp only [↓reduceIte]
    exact Zeta10Algebra.one_mul jw4
  · simp only [hd, ↓reduceIte]
    have hkill : ∀ g : Fin 14, mulDiag4 d g = (d, 1) → tl4Mul (tl4Basis g) jw4 = tl4Zero →
        tl4Mul (tl4Basis d) jw4 = tl4Zero := by
      intro g hdg hgj
      have hfac : tl4Mul (tl4Basis d) (tl4Basis g) = tl4Smul Zeta10.phi (tl4Basis d) := by
        rw [tl4Mul_basis, hdg]; rfl
      have hbd : tl4Basis d = tl4Smul Zeta10.phiInv (tl4Mul (tl4Basis d) (tl4Basis g)) := by
        rw [hfac]
        change tl4Basis d = Zeta10Algebra.smul Zeta10.phiInv (Zeta10Algebra.smul Zeta10.phi (tl4Basis d))
        rw [← Zeta10Algebra.mul_smul, Zeta10.mul_comm Zeta10.phiInv Zeta10.phi, Zeta10.phi_mul_phiInv]
        exact (Zeta10Algebra.one_smul _).symm
      rw [hbd]
      change Zeta10Algebra.mul (Zeta10Algebra.smul Zeta10.phiInv
        (Zeta10Algebra.mul (tl4Basis d) (tl4Basis g))) jw4 = Zeta10Algebra.zero
      rw [Zeta10Algebra.smul_mul_assoc, Zeta10Algebra.mul_assoc]
      change Zeta10Algebra.smul Zeta10.phiInv (Zeta10Algebra.mul (tl4Basis d) (tl4Mul (tl4Basis g) jw4)) = _
      rw [hgj]
      change Zeta10Algebra.smul Zeta10.phiInv (Zeta10Algebra.mul (tl4Basis d) Zeta10Algebra.zero) = _
      rw [Zeta10Algebra.mul_zero, Zeta10Algebra.smul_zero]
    rcases tl4_nonid_has_bottom_cup d hd with h0 | h1 | h2
    · exact hkill tl4E0Idx h0 jw4_annih_e0_left
    · exact hkill tl4E1Idx h1 jw4_annih_e1_left
    · exact hkill tl4E2Idx h2 jw4_annih_e2_left

/-- Every non-identity basis diagram right-annihilates `JW_4`; the identity preserves `JW_4`. -/
theorem jw4_basis_right (d : Fin 14) :
    tl4Mul jw4 (tl4Basis d) = if d = tl4IdIdx then jw4 else tl4Zero := by
  by_cases hd : d = tl4IdIdx
  · subst hd
    simp only [↓reduceIte]
    exact Zeta10Algebra.mul_one jw4
  · simp only [hd, ↓reduceIte]
    have hkill : ∀ g : Fin 14, mulDiag4 g d = (d, 1) → tl4Mul jw4 (tl4Basis g) = tl4Zero →
        tl4Mul jw4 (tl4Basis d) = tl4Zero := by
      intro g hgd hjg
      have hfac : tl4Mul (tl4Basis g) (tl4Basis d) = tl4Smul Zeta10.phi (tl4Basis d) := by
        rw [tl4Mul_basis, hgd]; rfl
      have hbd : tl4Basis d = tl4Smul Zeta10.phiInv (tl4Mul (tl4Basis g) (tl4Basis d)) := by
        rw [hfac]
        change tl4Basis d = Zeta10Algebra.smul Zeta10.phiInv (Zeta10Algebra.smul Zeta10.phi (tl4Basis d))
        rw [← Zeta10Algebra.mul_smul, Zeta10.mul_comm Zeta10.phiInv Zeta10.phi, Zeta10.phi_mul_phiInv]
        exact (Zeta10Algebra.one_smul _).symm
      rw [hbd]
      change Zeta10Algebra.mul jw4 (Zeta10Algebra.smul Zeta10.phiInv
        (Zeta10Algebra.mul (tl4Basis g) (tl4Basis d))) = Zeta10Algebra.zero
      rw [Zeta10Algebra.mul_smul_comm, ← Zeta10Algebra.mul_assoc]
      change Zeta10Algebra.smul Zeta10.phiInv (Zeta10Algebra.mul (tl4Mul jw4 (tl4Basis g)) (tl4Basis d)) = _
      rw [hjg]
      change Zeta10Algebra.smul Zeta10.phiInv (Zeta10Algebra.mul Zeta10Algebra.zero (tl4Basis d)) = _
      rw [Zeta10Algebra.zero_mul, Zeta10Algebra.smul_zero]
    rcases tl4_nonid_has_top_cap d hd with h0 | h1 | h2
    · exact hkill tl4E0Idx h0 jw4_annih_e0_right
    · exact hkill tl4E1Idx h1 jw4_annih_e1_right
    · exact hkill tl4E2Idx h2 jw4_annih_e2_right

/-- Universal left-absorption: for EVERY `x in TL_4(phi)`, `x * JW_4 = (x id) • JW_4`. -/
theorem jw4_absorbs_left (x : TL4) :
    tl4Mul x jw4 = tl4Smul (x tl4IdIdx) jw4 := by
  funext k
  unfold tl4Mul tl4Smul
  have hstep :
      (fun i : Fin 14 =>
        finSum (fun j : Fin 14 =>
          let p := mulDiag4 i j
          if p.1 = k then
            Zeta10.mul (Zeta10.mul (x i) (jw4 j)) (Zeta10.pow Zeta10.phi p.2)
          else Zeta10.zero)) =
      (fun i : Fin 14 =>
        if i = tl4IdIdx then Zeta10.mul (x tl4IdIdx) (jw4 k) else Zeta10.zero) := by
    funext i
    have hfactor :
        finSum (fun j : Fin 14 =>
          let p := mulDiag4 i j
          if p.1 = k then
            Zeta10.mul (Zeta10.mul (x i) (jw4 j)) (Zeta10.pow Zeta10.phi p.2)
          else Zeta10.zero) =
        Zeta10.mul (x i) (tl4Mul (tl4Basis i) jw4 k) := by
      rw [tl4Mul_basis_left, ← finSum_mul_left_z10]
      apply finSum_congr_z10; intro j
      by_cases hk : (mulDiag4 i j).1 = k
      · simp only [hk, ↓reduceIte, Zeta10.mul_assoc]
      · simp only [hk, ↓reduceIte, Zeta10.mul_zero]
    rw [hfactor, jw4_basis_left i]
    by_cases hi : i = tl4IdIdx
    · subst hi; simp
    · simp only [hi, ↓reduceIte, tl4Zero, Zeta10.mul_zero]
  rw [hstep]
  exact finSum_single_z10 tl4IdIdx _

/-- Universal right-absorption: for EVERY `x in TL_4(phi)`, `JW_4 * x = (x id) • JW_4`. -/
theorem jw4_absorbs_right (x : TL4) :
    tl4Mul jw4 x = tl4Smul (x tl4IdIdx) jw4 := by
  funext k
  unfold tl4Mul tl4Smul
  rw [finSum_comm_z10]
  have hstep :
      (fun j : Fin 14 =>
        finSum (fun i : Fin 14 =>
          let p := mulDiag4 i j
          if p.1 = k then
            Zeta10.mul (Zeta10.mul (jw4 i) (x j)) (Zeta10.pow Zeta10.phi p.2)
          else Zeta10.zero)) =
      (fun j : Fin 14 =>
        if j = tl4IdIdx then Zeta10.mul (x tl4IdIdx) (jw4 k) else Zeta10.zero) := by
    funext j
    have hfactor :
        finSum (fun i : Fin 14 =>
          let p := mulDiag4 i j
          if p.1 = k then
            Zeta10.mul (Zeta10.mul (jw4 i) (x j)) (Zeta10.pow Zeta10.phi p.2)
          else Zeta10.zero) =
        Zeta10.mul (x j) (tl4Mul jw4 (tl4Basis j) k) := by
      rw [tl4Mul_basis_right, ← finSum_mul_left_z10]
      apply finSum_congr_z10; intro i
      by_cases hk : (mulDiag4 i j).1 = k
      · simp only [hk, ↓reduceIte]
        rw [Zeta10.mul_comm (jw4 i) (x j), Zeta10.mul_assoc]
      · simp only [hk, ↓reduceIte, Zeta10.mul_zero]
    rw [hfactor, jw4_basis_right j]
    by_cases hj : j = tl4IdIdx
    · subst hj; simp
    · simp only [hj, ↓reduceIte, tl4Zero, Zeta10.mul_zero]
  rw [hstep]
  exact finSum_single_z10 tl4IdIdx _

-- Flagship `JW_4` Kernel Certificates

theorem jw4_id_coeff : jw4 tl4IdIdx = Zeta10.one := by
  rw [tl4JW4_eq]; rfl

theorem jw4_nonzero : jw4 ≠ tl4Zero := by
  intro h
  have h1 := congrFun h tl4IdIdx
  rw [jw4_id_coeff] at h1
  exact (by decide : Zeta10.one ≠ Zeta10.zero) h1

theorem jw4_idempotent : tl4Mul jw4 jw4 = jw4 := by
  rw [jw4_absorbs_left jw4, jw4_id_coeff]
  exact Zeta10Algebra.one_smul jw4

theorem jw4_central (x : TL4) : tl4Mul x jw4 = tl4Mul jw4 x := by
  rw [jw4_absorbs_left x, jw4_absorbs_right x]

theorem jw4_annihilates_all_e :
    (tl4Mul tl4E0 jw4 = tl4Zero ∧ tl4Mul tl4E1 jw4 = tl4Zero ∧ tl4Mul tl4E2 jw4 = tl4Zero) ∧
    (tl4Mul jw4 tl4E0 = tl4Zero ∧ tl4Mul jw4 tl4E1 = tl4Zero ∧ tl4Mul jw4 tl4E2 = tl4Zero) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · exact jw4_basis_left tl4E0Idx
  · exact jw4_basis_left tl4E1Idx
  · exact jw4_basis_left tl4E2Idx
  · exact jw4_basis_right tl4E0Idx
  · exact jw4_basis_right tl4E1Idx
  · exact jw4_basis_right tl4E2Idx

/-- Exact Markov trace vanishing `tr_Markov(JW_4) = Delta_4 = 0`. -/
theorem jw4_markov_trace_zero : tl4MarkovTrace jw4 = Zeta10.zero := by
  rw [tl4JW4_eq]
  decide +kernel

/-- Full two-sided Markov radical certificate:
    for EVERY `x in TL_4(phi)`, `tr_Markov(x * JW_4) = 0` and `tr_Markov(JW_4 * x) = 0`. -/
theorem jw4_in_markov_radical (x : TL4) :
    tl4MarkovTrace (tl4Mul x jw4) = Zeta10.zero ∧
    tl4MarkovTrace (tl4Mul jw4 x) = Zeta10.zero := by
  have hsmul : ∀ r : Zeta10, tl4MarkovTrace (tl4Smul r jw4) = Zeta10.zero := by
    intro r
    unfold tl4MarkovTrace tl4Smul
    have hpull :
        finSum (fun d : Fin 14 =>
          Zeta10.mul (Zeta10.mul r (jw4 d)) (Zeta10.pow Zeta10.phi (traceLoops4 d))) =
        Zeta10.mul r (tl4MarkovTrace jw4) := by
      unfold tl4MarkovTrace
      rw [← finSum_mul_left_z10]
      apply finSum_congr_z10; intro d
      exact Zeta10.mul_assoc r (jw4 d) _
    rw [hpull, jw4_markov_trace_zero, Zeta10.mul_zero]
  rw [jw4_absorbs_left x, jw4_absorbs_right x]
  exact ⟨hsmul (x tl4IdIdx), hsmul (x tl4IdIdx)⟩

end PvPCore

/-! ### Axiom Audit (must be strictly standard Lean 4 axioms / zero `sorryAx`) -/

-- Suite 1: Z[phi], anisotropic norm floor, Galois-hyperbolic witnesses, order-10 Kauffman braid
#print axioms PvPCore.ZPhi.toZeta10_mul
#print axioms PvPCore.ZPhi.toZeta10_injective
#print axioms PvPCore.ZPhi.toZeta10_conj
#print axioms PvPCore.ZPhi.mul_conj_eq_norm
#print axioms PvPCore.ZPhi.norm_mul
#print axioms PvPCore.ZPhi.norm_eq_zero_iff
#print axioms PvPCore.ZPhi.galois_hyperbolic_floor
#print axioms PvPCore.ZPhi.galois_hyperbolic_floor_zeta10
#print axioms PvPCore.ZPhi.isPos_trichotomy
#print axioms PvPCore.ZPhi.tr_w1_norm
#print axioms PvPCore.ZPhi.tr_w1_conj_sub2_gt_29
#print axioms PvPCore.ZPhi.tr_sk0_norm
#print axioms PvPCore.ZPhi.tr_sk0_conj_sub2_gt_199
#print axioms PvPCore.Mat2Z10.evalBraid_preserves_H
#print axioms PvPCore.Mat2Z10.evalBraid_tau_preserves_HTau
#print axioms PvPCore.Mat2Z10.w1Word_trace_eq
#print axioms PvPCore.Mat2Z10.skPair0Word_trace_eq
#print axioms PvPCore.Zeta10Algebra.kauffman_sigma_pow10_eq_one

-- Suite 2: Exact 14-diagram TL_4(phi) and JW_4 Markov radical certificate
#print axioms PvPCore.diag4_isPlanar
#print axioms PvPCore.diag4_injective
#print axioms PvPCore.mulDiag4_sound
#print axioms PvPCore.mulDiag4_assoc
#print axioms PvPCore.tl4_e_sq
#print axioms PvPCore.tl4_jones_rel
#print axioms PvPCore.traceLoops4_id_and_e
#print axioms PvPCore.tl4_braid_relations
#print axioms PvPCore.jw4_nonzero
#print axioms PvPCore.jw4_idempotent
#print axioms PvPCore.jw4_central
#print axioms PvPCore.jw4_annihilates_all_e
#print axioms PvPCore.jw4_markov_trace_zero
#print axioms PvPCore.jw4_in_markov_radical
