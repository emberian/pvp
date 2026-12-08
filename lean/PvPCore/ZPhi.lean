/-
  PvPCore/ZPhi.lean
  The golden integer ring `Z[phi]`, `phi = (1 + sqrt(5))/2`: ring structure, Galois conjugation and
  field norm, the Galois-equivariant embedding into `Z[zeta_10]`, anisotropy of the norm form
  (irrationality of `sqrt(5)` by mod-5 descent) with the norm floor `|N(tr - 2)| >= 1`, the exact
  real order making `ZPhi` a `LinearOrderedCommRing`, golden quantum dimensions, and the
  Solovay-Kitaev trace witnesses.
-/

import PvPCore.GoldenTL
import PvPCore.QuadraticOrder

namespace PvPCore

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
/-- `phi^2 = 1 + phi`, the loop value `D = delta^2` at level `r = 5`. -/
def phiSq : ZPhi := ⟨1, 1⟩

def add (x y : ZPhi) : ZPhi := ⟨x.a + y.a, x.b + y.b⟩
def neg (x : ZPhi) : ZPhi := ⟨-x.a, -x.b⟩
def sub (x y : ZPhi) : ZPhi := ⟨x.a - y.a, x.b - y.b⟩

/-- Product modulo `phi^2 = phi + 1`:
    `(a + b*phi)(c + d*phi) = (ac + bd) + (ad + bc + bd)*phi`. -/
def mul (x y : ZPhi) : ZPhi :=
  ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩

instance : Zero ZPhi := ⟨zero⟩
instance : One ZPhi := ⟨one⟩
instance : Add ZPhi := ⟨add⟩
instance : Sub ZPhi := ⟨sub⟩
instance : Neg ZPhi := ⟨neg⟩
instance : Mul ZPhi := ⟨mul⟩

theorem zero_def : (0 : ZPhi) = zero := rfl
theorem one_def : (1 : ZPhi) = one := rfl
theorem add_def (x y : ZPhi) : x + y = add x y := rfl
theorem neg_def (x : ZPhi) : -x = neg x := rfl
theorem sub_def (x y : ZPhi) : x - y = sub x y := rfl
theorem mul_def (x y : ZPhi) : x * y = mul x y := rfl

def pow (x : ZPhi) : Nat → ZPhi
  | 0 => one
  | k + 1 => mul (pow x k) x

/-- Galois automorphism `tau(a + b*phi) = a + b*(1 - phi) = (a + b) - b*phi`
    generating `Gal(Q(sqrt(5))/Q)`. -/
def conj (x : ZPhi) : ZPhi := ⟨x.a + x.b, -x.b⟩

/-- Algebraic field norm `N_{Q(sqrt(5))/Q}(a + b*phi) = a^2 + a*b - b^2`. -/
def norm (x : ZPhi) : Int := x.a * x.a + x.a * x.b - x.b * x.b

/-- Canonical ring embedding `Z[phi] -> Z[zeta_10]` sending `1 |-> 1`, `phi |-> 1 + z^2 - z^3`. -/
def toZeta10 (x : ZPhi) : Zeta10 := ⟨x.a + x.b, 0, x.b, -x.b⟩

/-- Componentwise `ZPhi` (and `ZPhi -> Zeta10`) identities: split every `ZPhi` local into its
    two `Int` coordinates, unfold the operations, and close each coordinate with `poly_ring_r`. -/
macro "zphi_ring" : tactic => `(tactic| (
  cases_type ZPhi
  try simp only [ZPhi.zero_def, ZPhi.one_def, ZPhi.add_def, ZPhi.neg_def, ZPhi.sub_def,
    ZPhi.mul_def, ZPhi.add, ZPhi.neg, ZPhi.sub, ZPhi.mul, ZPhi.zero, ZPhi.one, ZPhi.conj,
    ZPhi.norm, ZPhi.toZeta10, ZPhi.mk.injEq, Zeta10.add, Zeta10.neg, Zeta10.sub, Zeta10.mul,
    Zeta10.galoisTau, Zeta10.conj, Zeta10.mk.injEq]
  repeat' (first | apply And.intro | exact True.intro | poly_ring_r)))

instance : CommRingOps ZPhi where
  add_comm x y := by zphi_ring
  add_assoc x y z := by zphi_ring
  zero_add x := by zphi_ring
  add_neg x := by zphi_ring
  sub_eq_add_neg x y := by zphi_ring
  mul_comm x y := by zphi_ring
  mul_assoc x y z := by zphi_ring
  one_mul x := by zphi_ring
  left_distrib x y z := by zphi_ring

theorem phi_sq : mul phi phi = add phi one := rfl

theorem phi_mul_phiInv : mul phi phiInv = one := rfl

theorem sub_eq_zero_iff (x y : ZPhi) : sub x y = zero ↔ x = y := by
  cases x with | mk a1 b1 =>
  cases y with | mk a2 b2 =>
  simp only [sub, zero, ZPhi.mk.injEq]
  constructor
  · rintro ⟨ha, hb⟩
    exact ⟨Int.sub_eq_zero.mp ha, Int.sub_eq_zero.mp hb⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨Int.sub_self _, Int.sub_self _⟩

/-! ### Embedding `toZeta10 : ZPhi -> Zeta10` -/

theorem toZeta10_zero : toZeta10 zero = Zeta10.zero := rfl
theorem toZeta10_one : toZeta10 one = Zeta10.one := rfl
theorem toZeta10_phi : toZeta10 phi = Zeta10.phi := rfl
theorem toZeta10_phiInv : toZeta10 phiInv = Zeta10.phiInv := rfl

theorem toZeta10_ofInt (n : Int) : toZeta10 (ofInt n) = ⟨n, 0, 0, 0⟩ := by
  simp [toZeta10, ofInt]

theorem toZeta10_add (x y : ZPhi) :
    toZeta10 (add x y) = Zeta10.add (toZeta10 x) (toZeta10 y) := by zphi_ring

theorem toZeta10_neg (x : ZPhi) : toZeta10 (neg x) = Zeta10.neg (toZeta10 x) := by zphi_ring

theorem toZeta10_sub (x y : ZPhi) :
    toZeta10 (sub x y) = Zeta10.sub (toZeta10 x) (toZeta10 y) := by zphi_ring

theorem toZeta10_mul (x y : ZPhi) :
    toZeta10 (mul x y) = Zeta10.mul (toZeta10 x) (toZeta10 y) := by zphi_ring

theorem toZeta10_pow (x : ZPhi) (n : Nat) :
    toZeta10 (pow x n) = Zeta10.pow (toZeta10 x) n := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [pow, Zeta10.pow, toZeta10_mul, ih]

theorem toZeta10_injective (x y : ZPhi) (h : toZeta10 x = toZeta10 y) : x = y := by
  cases x with | mk a1 b1 =>
  cases y with | mk a2 b2 =>
  simp only [toZeta10, Zeta10.mk.injEq] at h
  rcases h with ⟨hab, _, hb, _⟩
  subst hb
  have ha : a1 = a2 :=
    calc a1 = a1 + b1 - b1 := (Int.add_sub_cancel a1 b1).symm
      _ = a2 + b1 - b1 := by rw [hab]
      _ = a2 := Int.add_sub_cancel a2 b1
  subst ha
  rfl

/-- `ZPhi.conj` is the restriction of `Zeta10.galoisTau` to the real subring `Z[phi]`. -/
theorem toZeta10_conj (x : ZPhi) : toZeta10 (conj x) = Zeta10.galoisTau (toZeta10 x) := by
  zphi_ring

/-- Every element of `Z[phi]` is real (fixed by complex conjugation `Zeta10.conj`). -/
theorem toZeta10_fixed_by_complex_conj (x : ZPhi) :
    Zeta10.conj (toZeta10 x) = toZeta10 x := by zphi_ring

/-! ### Galois conjugation and the multiplicative norm -/

theorem conj_involutive (x : ZPhi) : conj (conj x) = x := by zphi_ring

theorem conj_add (x y : ZPhi) : conj (add x y) = add (conj x) (conj y) := by zphi_ring

theorem conj_neg (x : ZPhi) : conj (neg x) = neg (conj x) := by zphi_ring

theorem conj_sub (x y : ZPhi) : conj (sub x y) = sub (conj x) (conj y) := by zphi_ring

theorem conj_mul (x y : ZPhi) : conj (mul x y) = mul (conj x) (conj y) := by zphi_ring

theorem conj_pow (x : ZPhi) (n : Nat) : conj (pow x n) = pow (conj x) n := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [pow, conj_mul, ih]

theorem conj_phi : conj phi = neg phiInv := rfl
theorem conj_phiInv : conj phiInv = neg phi := rfl

theorem mul_conj_eq_norm (x : ZPhi) : mul x (conj x) = ⟨norm x, 0⟩ := by zphi_ring

theorem norm_mul (x y : ZPhi) : norm (mul x y) = norm x * norm y := by zphi_ring

theorem norm_conj (x : ZPhi) : norm (conj x) = norm x := by zphi_ring

/-! ### Anisotropic Norm Floor (`sqrt(5)` Irrationality via Mod-5 Infinite Descent) -/

private theorem five_dvd_of_five_dvd_sq {n : Nat} (h : (n * n) % 5 = 0) : n % 5 = 0 := by
  rw [Nat.mul_mod] at h
  have hr : n % 5 < 5 := Nat.mod_lt n (by decide)
  generalize n % 5 = r at h hr
  match r, hr with
  | 0, _ => rfl
  | 1, _ | 2, _ | 3, _ | 4, _ => exact absurd h (by decide)

/-- Mod-5 infinite descent: `n^2 = 5 m^2` has only the trivial solution in `Nat`. -/
theorem nat_sq_eq_five_mul_sq (m : Nat) :
    ∀ n : Nat, n * n = 5 * (m * m) → n = 0 ∧ m = 0 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
      intro n h
      cases m with
      | zero =>
          cases n with
          | zero => exact ⟨rfl, rfl⟩
          | succ k => simp [Nat.succ_mul] at h
      | succ m =>
          obtain ⟨q, rfl⟩ : ∃ q, n = 5 * q :=
            ⟨n / 5, by have := five_dvd_of_five_dvd_sq (n := n) (by omega); omega⟩
          rw [Nat.mul_mul_mul_comm, Nat.mul_assoc] at h
          have hmq : (m + 1) * (m + 1) = 5 * (q * q) := by omega
          have hq_lt : q < m + 1 := by
            refine Nat.lt_of_not_le fun hle => ?_
            have := Nat.mul_le_mul hle hle
            have hpos : 0 < (m + 1) * (m + 1) := Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos m)
            omega
          exact absurd (ih q hq_lt (m + 1) hmq).1 (Nat.succ_ne_zero m)

/-- Irrationality of `sqrt(5)` over `Int`: `u^2 = 5 v^2` forces `u = v = 0`. -/
theorem int_sq_eq_five_mul_sq (u v : Int) (h : u * u = 5 * (v * v)) : u = 0 ∧ v = 0 := by
  have hnat : u.natAbs * u.natAbs = 5 * (v.natAbs * v.natAbs) := by
    have h1 := congrArg Int.natAbs h
    simp only [Int.natAbs_mul] at h1
    exact h1
  have ⟨hu, hv⟩ := nat_sq_eq_five_mul_sq v.natAbs u.natAbs hnat
  exact ⟨Int.natAbs_eq_zero.mp hu, Int.natAbs_eq_zero.mp hv⟩

/-- Anisotropic quadratic form over `Int` (equivalent to irrationality of `sqrt(5)`):
    `a^2 + a*b - b^2 = 0` has only the trivial integer solution `a = 0, b = 0`. -/
theorem int_quadratic_anisotropic (a b : Int) (h : a * a + a * b - b * b = 0) :
    a = 0 ∧ b = 0 := by
  have hu : (2 * a + b) * (2 * a + b) = 5 * (b * b) := by
    have hid : (2 * a + b) * (2 * a + b) = 4 * (a * a + a * b - b * b) + 5 * (b * b) := by
      poly_ring_r
    rw [hid, h]; omega
  have ⟨hu0, hb0⟩ := int_sq_eq_five_mul_sq _ _ hu
  exact ⟨by omega, hb0⟩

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

/-- Diophantine Galois-hyperbolic obstruction: for every trace `tr ∈ Z[phi]` with `tr ≠ 2`,
    the integer norm `N(tr - 2) = (tr - 2) * conj(tr - 2)` satisfies `|N(tr - 2)| >= 1`. -/
theorem galois_hyperbolic_floor (tr : ZPhi) (hne : tr ≠ ⟨2, 0⟩) :
    1 ≤ (norm (sub tr ⟨2, 0⟩)).natAbs := by
  have hsub : sub tr ⟨2, 0⟩ ≠ zero := fun h => hne ((sub_eq_zero_iff tr ⟨2, 0⟩).mp h)
  have hnorm : norm (sub tr ⟨2, 0⟩) ≠ 0 := fun h => hsub ((norm_eq_zero_iff _).mp h)
  match h : norm (sub tr ⟨2, 0⟩) with
  | Int.ofNat 0 => exact absurd h hnorm
  | Int.ofNat (n + 1) => exact Nat.succ_le_succ (Nat.zero_le n)
  | Int.negSucc n => exact Nat.succ_le_succ (Nat.zero_le n)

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

/-! ### Exact Real Order on `Z[phi]`

`2 * (a + b*phi) = (2a + b) + b * sqrt(5)`, and positivity is the generic quadratic
signed-square test with `d = 5`. -/

/-- Exact real-embedding positivity `a + b * phi > 0`, decidable over `Int`. -/
def isPos (x : ZPhi) : Prop :=
  quadPos 5 (2 * x.a + x.b) x.b

instance (x : ZPhi) : Decidable (isPos x) := by
  unfold isPos; infer_instance

/-- Exact strict order `x < y` under the real embedding `Z[phi] ⊂ R`. -/
def lt (x y : ZPhi) : Prop := isPos (sub y x)

instance (x y : ZPhi) : Decidable (lt x y) := by
  unfold lt; infer_instance

instance : LT ZPhi := ⟨lt⟩

instance (x y : ZPhi) : Decidable (x < y) := inferInstanceAs (Decidable (lt x y))

theorem isPos_add {x y : ZPhi} (hx : isPos x) (hy : isPos y) : isPos (add x y) := by
  unfold isPos add at *
  have hu : 2 * (x.a + y.a) + (x.b + y.b) = (2 * x.a + x.b) + (2 * y.a + y.b) := by
    poly_ring_r
  rw [hu]
  exact quadPos_add (by decide) hx hy

theorem isPos_mul {x y : ZPhi} (hx : isPos x) (hy : isPos y) : isPos (mul x y) := by
  unfold isPos quadPos mul at *
  dsimp only
  have h2 := quadPos_mul (d := 5) (by decide) hx hy
  unfold quadPos at h2
  have hu : (2 * x.a + x.b) * (2 * y.a + y.b) + 5 * x.b * y.b =
      2 * (2 * (x.a * y.a + x.b * y.b) + (x.a * y.b + x.b * y.a + x.b * y.b)) := by
    poly_ring_r
  have hv : (2 * x.a + x.b) * y.b + x.b * (2 * y.a + y.b) =
      2 * (x.a * y.b + x.b * y.a + x.b * y.b) := by poly_ring_r
  have hs : ∀ n : Int, sgnSq (2 * n) = 4 * sgnSq n := fun n =>
    sgnSq_mul_pos (by decide) n
  rw [hu, hv, hs, hs] at h2
  omega

/-- Exact trichotomy under the real embedding; the zero case uses irrationality of `sqrt(5)`. -/
theorem isPos_trichotomy (x : ZPhi) : isPos x ∨ x = zero ∨ isPos (neg x) := by
  rcases quadPos_trichotomy (d := 5) (u := 2 * x.a + x.b) (v := x.b)
    (by decide) int_sq_eq_five_mul_sq with hp | hzero | hn
  · exact Or.inl hp
  · right; left
    cases x with | mk a b =>
    rcases hzero with ⟨h2a, rfl⟩
    rw [Int.add_zero] at h2a
    have ha : a = 0 := (Int.mul_eq_zero.mp h2a).elim (fun h2 => absurd h2 (by decide)) id
    subst ha
    rfl
  · right; right
    show isPos (neg x)
    unfold isPos neg
    dsimp only
    rw [show 2 * -x.a + -x.b = -(2 * x.a + x.b) by poly_ring_r]
    exact hn

/-- `Z[phi]` with its real-embedding order is a `LinearOrderedCommRing`. -/
instance : LinearOrderedCommRing ZPhi where
  zero_lt_one := by decide
  lt_irrefl x := by
    show ¬ isPos (sub x x)
    rw [show sub x x = zero by zphi_ring]
    decide
  lt_trans {a b c} hab hbc := by
    have hsum := isPos_add hab hbc
    rwa [show add (sub b a) (sub c b) = sub c a by zphi_ring] at hsum
  lt_trichotomy a b := by
    rcases isPos_trichotomy (sub b a) with hp | h0 | hn
    · exact Or.inl hp
    · right; left
      exact ((sub_eq_zero_iff b a).mp h0).symm
    · right; right
      show isPos (sub a b)
      rwa [show neg (sub b a) = sub a b by zphi_ring] at hn
  add_lt_add_left {a b} hab c := by
    show isPos (sub (add c b) (add c a))
    rw [show sub (add c b) (add c a) = sub b a by zphi_ring]
    exact hab
  mul_pos {a b} ha hb := by
    show isPos (sub (mul a b) zero)
    have ha' : isPos a := by
      have h : isPos (sub a zero) := ha
      rwa [show sub a zero = a by zphi_ring] at h
    have hb' : isPos b := by
      have h : isPos (sub b zero) := hb
      rwa [show sub b zero = b by zphi_ring] at h
    rw [show sub (mul a b) zero = mul a b by zphi_ring]
    exact isPos_mul ha' hb'

/-! ### Golden quantum dimensions -/

/-- Quantum dimensions `Delta_m` in `Z[phi]` at `delta = phi`:
    `Delta_0 = 1`, `Delta_1 = phi`, `Delta_{m+2} = phi * Delta_{m+1} - Delta_m`. -/
def qdim : Nat → ZPhi
  | 0 => one
  | 1 => phi
  | m + 2 => sub (mul phi (qdim (m + 1))) (qdim m)

theorem toZeta10_qdim (k : Nat) : toZeta10 (qdim k) = Zeta10.qdim k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
      match k with
      | 0 => rfl
      | 1 => rfl
      | m + 2 =>
          simp only [qdim, Zeta10.qdim]
          rw [toZeta10_sub, toZeta10_mul, toZeta10_phi, ih (m + 1) (by omega), ih m (by omega)]

/-! ### Solovay-Kitaev Near-Kernel Witnesses -/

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

end PvPCore
