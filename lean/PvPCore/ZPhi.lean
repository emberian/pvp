/-
  PvPCore/ZPhi.lean
  The golden integer ring `Z[phi]`, `phi = (1 + sqrt(5))/2`: ring structure, Galois conjugation and
  field norm, the Galois-equivariant embedding into `Z[zeta_10]`, anisotropy of the norm form
  (irrationality of `sqrt(5)` by mod-5 descent) with the norm floor `|N(tr - 2)| >= 1`, the exact
  real order making `ZPhi` a `LinearOrderedCommRing`, golden quantum dimensions, and the
  Solovay-Kitaev trace witnesses.
-/

import PvPCore.GoldenTL

namespace PvPCore

/-- `0 ≤ a * a` over `Int`. -/
theorem int_mul_self_nonneg (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · have := Int.mul_nonneg (Int.neg_nonneg_of_nonpos h) (Int.neg_nonneg_of_nonpos h)
    rwa [Int.neg_mul_neg] at this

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

`2 * (a + b*phi) = (2a + b) + b * sqrt(5)`, and `u + v * sqrt(5) > 0` iff
`u * |u| + 5 * v * |v| > 0`, since `t |-> t * |t|` is strictly increasing. -/

/-- Signed square `sgnSq n = n * |n|`. -/
def sgnSq (n : Int) : Int :=
  if 0 ≤ n then n * n else -(n * n)

/-- Exact real-embedding positivity `a + b * phi > 0`, decidable over `Int`. -/
def isPos (x : ZPhi) : Prop :=
  0 < sgnSq (2 * x.a + x.b) + 5 * sgnSq x.b

instance (x : ZPhi) : Decidable (isPos x) := by
  unfold isPos; infer_instance

/-- Exact strict order `x < y` under the real embedding `Z[phi] ⊂ R`. -/
def lt (x y : ZPhi) : Prop := isPos (sub y x)

instance (x y : ZPhi) : Decidable (lt x y) := by
  unfold lt; infer_instance

instance : LT ZPhi := ⟨lt⟩

instance (x y : ZPhi) : Decidable (x < y) := inferInstanceAs (Decidable (lt x y))

private theorem int_le_or_lt (a b : Int) : a ≤ b ∨ b < a := by omega

private theorem sgnSq_neg (n : Int) : sgnSq (-n) = -sgnSq n := by
  unfold sgnSq
  have hsq : -n * -n = n * n := by poly_ring_r
  rcases Int.lt_trichotomy n 0 with h | h | h
  · simp only [show 0 ≤ -n by omega, show ¬ 0 ≤ n by omega, ↓reduceIte, hsq, Int.neg_neg]
  · subst h; rfl
  · simp only [show ¬ 0 ≤ -n by omega, show 0 ≤ n by omega, ↓reduceIte, hsq]

private theorem sgnSq_of_nonneg {n : Int} (h : 0 ≤ n) : sgnSq n = n * n := by
  simp [sgnSq, h]

private theorem sgnSq_of_neg {n : Int} (h : ¬ 0 ≤ n) : sgnSq n = -(n * n) := by
  simp [sgnSq, h]

private theorem sgnSq_pos_iff (u v : Int) :
    0 < sgnSq u + 5 * sgnSq v ↔
      (0 ≤ u ∧ 0 ≤ v ∧ (0 < u ∨ 0 < v)) ∨
      (0 < u ∧ v < 0 ∧ 5 * (v * v) < u * u) ∨
      (u < 0 ∧ 0 < v ∧ u * u < 5 * (v * v)) := by
  have h1 := int_mul_self_nonneg u
  have h2 := int_mul_self_nonneg v
  by_cases hu : 0 ≤ u <;> by_cases hv : 0 ≤ v
  · rw [sgnSq_of_nonneg hu, sgnSq_of_nonneg hv]
    constructor
    · intro h
      refine Or.inl ⟨hu, hv, ?_⟩
      rcases Int.lt_or_le 0 u with hu' | hu'
      · exact Or.inl hu'
      · have hu0 : u = 0 := by omega
        subst hu0
        rcases Int.lt_or_le 0 v with hv' | hv'
        · exact Or.inr hv'
        · have hv0 : v = 0 := by omega
          subst hv0; omega
    · rintro (⟨_, _, hu' | hv'⟩ | ⟨_, h, _⟩ | ⟨h, _, _⟩)
      · have := Int.mul_pos hu' hu'; omega
      · have := Int.mul_pos hv' hv'; omega
      · omega
      · omega
  · rw [sgnSq_of_nonneg hu, sgnSq_of_neg hv]
    constructor
    · intro h
      have hu' : 0 < u := by
        rcases Int.lt_or_le 0 u with hp | hp
        · exact hp
        · have hu0 : u = 0 := by omega
          subst hu0
          have : 0 < v * v := Int.mul_pos_of_neg_of_neg (by omega) (by omega)
          omega
      exact Or.inr (Or.inl ⟨hu', by omega, by omega⟩)
    · rintro (⟨_, h, _⟩ | ⟨_, _, h⟩ | ⟨h, _, _⟩) <;> omega
  · rw [sgnSq_of_neg hu, sgnSq_of_nonneg hv]
    constructor
    · intro h
      have hv' : 0 < v := by
        rcases Int.lt_or_le 0 v with hp | hp
        · exact hp
        · have hv0 : v = 0 := by omega
          subst hv0
          have : 0 < u * u := Int.mul_pos_of_neg_of_neg (by omega) (by omega)
          omega
      exact Or.inr (Or.inr ⟨by omega, hv', by omega⟩)
    · rintro (⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, _, h⟩) <;> omega
  · rw [sgnSq_of_neg hu, sgnSq_of_neg hv]
    have h1 : 0 < u * u := Int.mul_pos_of_neg_of_neg (by omega) (by omega)
    have h2 : 0 < v * v := Int.mul_pos_of_neg_of_neg (by omega) (by omega)
    constructor
    · intro h; omega
    · rintro (⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, h, _⟩) <;> omega

private theorem sq_lt_of_pos {a b : Int} (ha : 0 < a) (hb : 0 < b) (h : a * a < b * b) :
    a < b := by
  refine Int.not_le.mp fun hle => ?_
  have : b * b ≤ a * a := Int.mul_le_mul hle hle (by omega) (by omega)
  omega

private theorem sq_lt_sq_of_pos {a b : Int} (ha : 0 < a) (h : a < b) : a * a < b * b :=
  Int.lt_trans (Int.mul_lt_mul_of_pos_left h ha) (Int.mul_lt_mul_of_pos_right h (by omega))

private theorem lt_of_mul_lt_mul_left_pos {c a b : Int} (hc : 0 < c) (h : c * a < c * b) :
    a < b := by
  refine Int.not_le.mp fun hle => ?_
  have : c * b ≤ c * a := Int.mul_le_mul_of_nonneg_left hle (by omega)
  omega

private theorem sqrt5Pos_add_mixed {u1 v1 u2 v2 : Int}
    (hu1 : 0 < u1) (hv1 : v1 < 0) (hsq1 : 5 * (v1 * v1) < u1 * u1)
    (hu2 : u2 < 0) (hv2 : 0 < v2) (hsq2 : u2 * u2 < 5 * (v2 * v2)) :
    0 < sgnSq (u1 + u2) + 5 * sgnSq (v1 + v2) := by
  rw [sgnSq_pos_iff]
  have hAD_gt_BC : (-u2) * (-v1) < u1 * v2 := by
    have hm1 : (-u2) * (-u2) * (5 * ((-v1) * (-v1))) < 5 * (v2 * v2) * (5 * ((-v1) * (-v1))) :=
      Int.mul_lt_mul_of_pos_right (by rwa [Int.neg_mul_neg])
        (by have := Int.mul_pos (by omega : 0 < -v1) (by omega : 0 < -v1); omega)
    have hm2 : 5 * (v2 * v2) * (5 * ((-v1) * (-v1))) < 5 * (v2 * v2) * (u1 * u1) :=
      Int.mul_lt_mul_of_pos_left (by rwa [Int.neg_mul_neg]) (by have := Int.mul_pos hv2 hv2; omega)
    have hsq : ((-u2) * (-v1)) * ((-u2) * (-v1)) < (u1 * v2) * (u1 * v2) := by
      have e1 : (-u2) * (-u2) * (5 * ((-v1) * (-v1))) =
          5 * (((-u2) * (-v1)) * ((-u2) * (-v1))) := by poly_ring_r
      have e2 : 5 * (v2 * v2) * (u1 * u1) = 5 * ((u1 * v2) * (u1 * v2)) := by poly_ring_r
      omega
    exact sq_lt_of_pos (Int.mul_pos (by omega) (by omega)) (Int.mul_pos hu1 hv2) hsq
  rcases int_le_or_lt 0 (u1 + u2) with hus | hus
  · rcases int_le_or_lt 0 (v1 + v2) with hvs | hvs
    · left
      refine ⟨hus, hvs, ?_⟩
      rcases Int.lt_or_le 0 (u1 + u2) with h | h
      · exact Or.inl h
      · rcases Int.lt_or_le 0 (v1 + v2) with h' | h'
        · exact Or.inr h'
        · have hequ : u2 = -u1 := by omega
          have heqv : v2 = -v1 := by omega
          subst hequ heqv
          rw [Int.neg_mul_neg, Int.neg_mul_neg] at hsq2
          omega
    · right; left
      have hupos : 0 < u1 + u2 := by
        rcases Int.lt_or_le 0 (u1 + u2) with hp | hp
        · exact hp
        · have hequ : u1 = -u2 := by omega
          rw [hequ] at hAD_gt_BC
          have hvlt : -v1 < v2 := lt_of_mul_lt_mul_left_pos (by omega : 0 < -u2) hAD_gt_BC
          omega
      refine ⟨hupos, hvs, ?_⟩
      have hlin : u1 * (-(v1 + v2)) < (-v1) * (u1 + u2) := by
        have e1 : u1 * (-(v1 + v2)) = (-u2) * (-v1) - u1 * v2 + (-v1) * (u1 + u2) := by
          poly_ring_r
        omega
      have hsq_lin := sq_lt_sq_of_pos (Int.mul_pos hu1 (by omega)) hlin
      have hstep : 5 * ((-v1) * (-v1)) * ((v1 + v2) * (v1 + v2)) <
          (u1 * u1) * ((v1 + v2) * (v1 + v2)) :=
        Int.mul_lt_mul_of_pos_right (by rwa [Int.neg_mul_neg])
          (Int.mul_pos_of_neg_of_neg (by omega) (by omega))
      have htot : ((-v1) * (-v1)) * (5 * ((v1 + v2) * (v1 + v2))) <
          ((-v1) * (-v1)) * ((u1 + u2) * (u1 + u2)) := by
        have e1 : ((-v1) * (-v1)) * (5 * ((v1 + v2) * (v1 + v2))) =
            5 * ((-v1) * (-v1)) * ((v1 + v2) * (v1 + v2)) := by poly_ring_r
        have e2 : (u1 * u1) * ((v1 + v2) * (v1 + v2)) =
            (u1 * (-(v1 + v2))) * (u1 * (-(v1 + v2))) := by poly_ring_r
        have e3 : ((-v1) * (-v1)) * ((u1 + u2) * (u1 + u2)) =
            ((-v1) * (u1 + u2)) * ((-v1) * (u1 + u2)) := by poly_ring_r
        omega
      exact lt_of_mul_lt_mul_left_pos (Int.mul_pos (by omega) (by omega)) htot
  · rcases Int.lt_or_le 0 (v1 + v2) with hvs | hvs
    · right; right
      refine ⟨hus, hvs, ?_⟩
      have hlin : v2 * (-(u1 + u2)) < (-u2) * (v1 + v2) := by
        have e1 : v2 * (-(u1 + u2)) = (-u2) * (-v1) - u1 * v2 + (-u2) * (v1 + v2) := by
          poly_ring_r
        omega
      have hsq_lin := sq_lt_sq_of_pos (Int.mul_pos hv2 (by omega)) hlin
      have hstep : ((-u2) * (-u2)) * ((v1 + v2) * (v1 + v2)) <
          (5 * (v2 * v2)) * ((v1 + v2) * (v1 + v2)) :=
        Int.mul_lt_mul_of_pos_right (by rwa [Int.neg_mul_neg]) (Int.mul_pos hvs hvs)
      have htot : (v2 * v2) * ((u1 + u2) * (u1 + u2)) <
          (v2 * v2) * (5 * ((v1 + v2) * (v1 + v2))) := by
        have e1 : (v2 * v2) * ((u1 + u2) * (u1 + u2)) =
            (v2 * (-(u1 + u2))) * (v2 * (-(u1 + u2))) := by poly_ring_r
        have e2 : ((-u2) * (-u2)) * ((v1 + v2) * (v1 + v2)) =
            ((-u2) * (v1 + v2)) * ((-u2) * (v1 + v2)) := by poly_ring_r
        have e3 : (v2 * v2) * (5 * ((v1 + v2) * (v1 + v2))) =
            (5 * (v2 * v2)) * ((v1 + v2) * (v1 + v2)) := by poly_ring_r
        omega
      exact lt_of_mul_lt_mul_left_pos (Int.mul_pos hv2 hv2) htot
    · exfalso
      have hBC : u1 * v2 ≤ (-u2) * (-v1) :=
        Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
      omega

private theorem sqrt5Pos_add {u1 v1 u2 v2 : Int}
    (h1 : 0 < sgnSq u1 + 5 * sgnSq v1) (h2 : 0 < sgnSq u2 + 5 * sgnSq v2) :
    0 < sgnSq (u1 + u2) + 5 * sgnSq (v1 + v2) := by
  have negsq : ∀ t : Int, (-t) * (-t) = t * t := fun t => by poly_ring_r
  have h1' := (sgnSq_pos_iff u1 v1).mp h1
  have h2' := (sgnSq_pos_iff u2 v2).mp h2
  rcases h1' with ⟨hu1, hv1, hor1⟩ | ⟨hu1, hv1, hsq1⟩ | ⟨hu1, hv1, hsq1⟩
  · rw [sgnSq_pos_iff]
    rcases h2' with ⟨hu2, hv2, _⟩ | ⟨hu2, hv2, hsq2⟩ | ⟨hu2, hv2, hsq2⟩
    · left; exact ⟨by omega, by omega, by omega⟩
    · rcases int_le_or_lt 0 (v1 + v2) with hvs | hvs
      · left; exact ⟨by omega, hvs, Or.inl (by omega)⟩
      · right; left
        refine ⟨by omega, by omega, ?_⟩
        have hA : u2 * u2 ≤ (u1 + u2) * (u1 + u2) :=
          Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
        have hB : (-(v1 + v2)) * (-(v1 + v2)) ≤ (-v2) * (-v2) :=
          Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
        rw [negsq, negsq] at hB
        omega
    · rcases int_le_or_lt 0 (u1 + u2) with hus | hus
      · left; exact ⟨hus, by omega, Or.inr (by omega)⟩
      · right; right
        refine ⟨by omega, by omega, ?_⟩
        have hA : (-(u1 + u2)) * (-(u1 + u2)) ≤ (-u2) * (-u2) :=
          Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
        have hB : v2 * v2 ≤ (v1 + v2) * (v1 + v2) :=
          Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
        rw [negsq, negsq] at hA
        omega
  · rcases h2' with ⟨hu2, hv2, _⟩ | ⟨hu2, hv2, hsq2⟩ | ⟨hu2, hv2, hsq2⟩
    · rw [sgnSq_pos_iff]
      rcases int_le_or_lt 0 (v1 + v2) with hvs | hvs
      · left; exact ⟨by omega, hvs, Or.inl (by omega)⟩
      · right; left
        refine ⟨by omega, by omega, ?_⟩
        have hA : u1 * u1 ≤ (u1 + u2) * (u1 + u2) :=
          Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
        have hB : (-(v1 + v2)) * (-(v1 + v2)) ≤ (-v1) * (-v1) :=
          Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
        rw [negsq, negsq] at hB
        omega
    · rw [sgnSq_pos_iff]; right; left
      refine ⟨by omega, by omega, ?_⟩
      have hprod_sq : (5 * ((-v1) * (-v2))) * (5 * ((-v1) * (-v2))) < (u1 * u2) * (u1 * u2) := by
        have hpos2 : 0 < 5 * (v2 * v2) := by
          have : 0 < v2 * v2 := Int.mul_pos_of_neg_of_neg hv2 hv2; omega
        have hm1 : 5 * (v1 * v1) * (5 * (v2 * v2)) < u1 * u1 * (5 * (v2 * v2)) :=
          Int.mul_lt_mul_of_pos_right hsq1 hpos2
        have hm2 : u1 * u1 * (5 * (v2 * v2)) < u1 * u1 * (u2 * u2) :=
          Int.mul_lt_mul_of_pos_left hsq2 (Int.mul_pos hu1 hu1)
        have e1 : (5 * ((-v1) * (-v2))) * (5 * ((-v1) * (-v2))) =
            5 * (v1 * v1) * (5 * (v2 * v2)) := by poly_ring_r
        have e2 : (u1 * u2) * (u1 * u2) = u1 * u1 * (u2 * u2) := by poly_ring_r
        omega
      have hcross : 5 * ((-v1) * (-v2)) < u1 * u2 :=
        sq_lt_of_pos (by have := Int.mul_pos (by omega : 0 < -v1) (by omega : 0 < -v2); omega)
          (Int.mul_pos hu1 hu2) hprod_sq
      have e1 : (u1 + u2) * (u1 + u2) - 5 * ((v1 + v2) * (v1 + v2)) =
          (u1 * u1 - 5 * (v1 * v1)) + (u2 * u2 - 5 * (v2 * v2)) +
            2 * (u1 * u2 - 5 * ((-v1) * (-v2))) := by poly_ring_r
      omega
    · exact sqrt5Pos_add_mixed hu1 hv1 hsq1 hu2 hv2 hsq2
  · rcases h2' with ⟨hu2, hv2, _⟩ | ⟨hu2, hv2, hsq2⟩ | ⟨hu2, hv2, hsq2⟩
    · rw [sgnSq_pos_iff]
      rcases int_le_or_lt 0 (u1 + u2) with hus | hus
      · left; exact ⟨hus, by omega, Or.inr (by omega)⟩
      · right; right
        refine ⟨by omega, by omega, ?_⟩
        have hA : (-(u1 + u2)) * (-(u1 + u2)) ≤ (-u1) * (-u1) :=
          Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
        have hB : v1 * v1 ≤ (v1 + v2) * (v1 + v2) :=
          Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
        rw [negsq, negsq] at hA
        omega
    · rw [Int.add_comm u1 u2, Int.add_comm v1 v2]
      exact sqrt5Pos_add_mixed hu2 hv2 hsq2 hu1 hv1 hsq1
    · rw [sgnSq_pos_iff]; right; right
      refine ⟨by omega, by omega, ?_⟩
      have hprod_sq : ((-u1) * (-u2)) * ((-u1) * (-u2)) < (5 * (v1 * v2)) * (5 * (v1 * v2)) := by
        have hpos1 : 0 < u1 * u1 := Int.mul_pos_of_neg_of_neg hu1 hu1
        have hpos2 : 0 < 5 * (v2 * v2) := by have := Int.mul_pos hv2 hv2; omega
        have hm1 : u1 * u1 * (u2 * u2) < u1 * u1 * (5 * (v2 * v2)) :=
          Int.mul_lt_mul_of_pos_left hsq2 hpos1
        have hm2 : u1 * u1 * (5 * (v2 * v2)) < (5 * (v1 * v1)) * (5 * (v2 * v2)) :=
          Int.mul_lt_mul_of_pos_right hsq1 hpos2
        have e1 : ((-u1) * (-u2)) * ((-u1) * (-u2)) = u1 * u1 * (u2 * u2) := by poly_ring_r
        have e2 : (5 * (v1 * v2)) * (5 * (v1 * v2)) = (5 * (v1 * v1)) * (5 * (v2 * v2)) := by
          poly_ring_r
        omega
      have hcross : (-u1) * (-u2) < 5 * (v1 * v2) :=
        sq_lt_of_pos (Int.mul_pos (by omega) (by omega))
          (by have := Int.mul_pos hv1 hv2; omega) hprod_sq
      have e1 : 5 * ((v1 + v2) * (v1 + v2)) - (u1 + u2) * (u1 + u2) =
          (5 * (v1 * v1) - u1 * u1) + (5 * (v2 * v2) - u2 * u2) +
            2 * (5 * (v1 * v2) - (-u1) * (-u2)) := by poly_ring_r
      omega

private theorem sqrt5Pos_scale {c u v : Int} (hc : 0 < c) (h : 0 < sgnSq u + 5 * sgnSq v) :
    0 < sgnSq (c * u) + 5 * sgnSq (c * v) := by
  have h1 := (sgnSq_pos_iff u v).mp h
  rw [sgnSq_pos_iff]
  have e : ∀ t : Int, (c * t) * (c * t) = (c * c) * (t * t) := fun t => by poly_ring_r
  have hc2 : 0 < c * c := Int.mul_pos hc hc
  rcases h1 with ⟨hu, hv, hor⟩ | ⟨hu, hv, hsq⟩ | ⟨hu, hv, hsq⟩
  · left
    refine ⟨Int.mul_nonneg (by omega) hu, Int.mul_nonneg (by omega) hv, ?_⟩
    rcases hor with hu' | hv'
    · exact Or.inl (Int.mul_pos hc hu')
    · exact Or.inr (Int.mul_pos hc hv')
  · right; left
    refine ⟨Int.mul_pos hc hu, Int.mul_neg_of_pos_of_neg hc hv, ?_⟩
    have hm := Int.mul_lt_mul_of_pos_left hsq hc2
    have e5 : c * c * (5 * (v * v)) = 5 * ((c * c) * (v * v)) := by poly_ring_r
    rw [e, e]; omega
  · right; right
    refine ⟨Int.mul_neg_of_pos_of_neg hc hu, Int.mul_pos hc hv, ?_⟩
    have hm := Int.mul_lt_mul_of_pos_left hsq hc2
    have e5 : c * c * (5 * (v * v)) = 5 * ((c * c) * (v * v)) := by poly_ring_r
    rw [e, e]; omega

private theorem sqrt5Pos_mul_sqrt5 {u v : Int} (h : 0 < sgnSq u + 5 * sgnSq v) :
    0 < sgnSq (5 * v) + 5 * sgnSq u := by
  have h1 := (sgnSq_pos_iff u v).mp h
  rw [sgnSq_pos_iff]
  have e : (5 * v) * (5 * v) = 5 * (5 * (v * v)) := by poly_ring_r
  rcases h1 with ⟨hu, hv, hor⟩ | ⟨hu, hv, hsq⟩ | ⟨hu, hv, hsq⟩
  · left; exact ⟨by omega, hu, by omega⟩
  · right; right; exact ⟨by omega, hu, by omega⟩
  · right; left; exact ⟨by omega, hu, by omega⟩

private theorem sqrt5Pos_mul_nonneg_left {u1 v1 u2 v2 : Int}
    (hu1 : 0 ≤ u1) (hv1 : 0 ≤ v1) (hor1 : 0 < u1 ∨ 0 < v1)
    (h2 : 0 < sgnSq u2 + 5 * sgnSq v2) :
    0 < sgnSq (u1 * u2 + 5 * v1 * v2) + 5 * sgnSq (u1 * v2 + u2 * v1) := by
  rcases Int.lt_or_le 0 u1 with hu1p | hu1p
  · rcases Int.lt_or_le 0 v1 with hv1p | hv1p
    · have hsum := sqrt5Pos_add (sqrt5Pos_scale hu1p h2)
        (sqrt5Pos_scale hv1p (sqrt5Pos_mul_sqrt5 h2))
      have heq1 : u1 * u2 + v1 * (5 * v2) = u1 * u2 + 5 * v1 * v2 := by poly_ring_r
      have heq2 : u1 * v2 + v1 * u2 = u1 * v2 + u2 * v1 := by poly_ring_r
      rwa [heq1, heq2] at hsum
    · have hv10 : v1 = 0 := by omega
      subst hv10
      have heq1 : u1 * u2 + 5 * 0 * v2 = u1 * u2 := by poly_ring_r
      have heq2 : u1 * v2 + u2 * 0 = u1 * v2 := by poly_ring_r
      rw [heq1, heq2]
      exact sqrt5Pos_scale hu1p h2
  · have hu10 : u1 = 0 := by omega
    have hv1p : 0 < v1 := by omega
    subst hu10
    have hB := sqrt5Pos_scale hv1p (sqrt5Pos_mul_sqrt5 h2)
    have heq1 : v1 * (5 * v2) = 0 * u2 + 5 * v1 * v2 := by poly_ring_r
    have heq2 : v1 * u2 = 0 * v2 + u2 * v1 := by poly_ring_r
    rwa [heq1, heq2] at hB

private theorem sqrt5Pos_mul {u1 v1 u2 v2 : Int}
    (h1 : 0 < sgnSq u1 + 5 * sgnSq v1) (h2 : 0 < sgnSq u2 + 5 * sgnSq v2) :
    0 < sgnSq (u1 * u2 + 5 * v1 * v2) + 5 * sgnSq (u1 * v2 + u2 * v1) := by
  have h1' := (sgnSq_pos_iff u1 v1).mp h1
  have h2' := (sgnSq_pos_iff u2 v2).mp h2
  have hnorm : (u1 * u2 + 5 * v1 * v2) * (u1 * u2 + 5 * v1 * v2) -
      5 * ((u1 * v2 + u2 * v1) * (u1 * v2 + u2 * v1)) =
      (u1 * u1 - 5 * (v1 * v1)) * (u2 * u2 - 5 * (v2 * v2)) := by poly_ring_r
  have hcomm1 : u1 * u2 + 5 * v1 * v2 = u2 * u1 + 5 * v2 * v1 := by poly_ring_r
  have hcomm2 : u1 * v2 + u2 * v1 = u2 * v1 + u1 * v2 := by poly_ring_r
  rcases h1' with ⟨hu1, hv1, hor1⟩ | ⟨hu1, hv1, hsq1⟩ | ⟨hu1, hv1, hsq1⟩
  · exact sqrt5Pos_mul_nonneg_left hu1 hv1 hor1 h2
  · rcases h2' with ⟨hu2, hv2, hor2⟩ | ⟨hu2, hv2, hsq2⟩ | ⟨hu2, hv2, hsq2⟩
    · rw [hcomm1, hcomm2]
      exact sqrt5Pos_mul_nonneg_left hu2 hv2 hor2 h1
    · rw [sgnSq_pos_iff]; right; left
      have hA : 0 < u1 * u2 := Int.mul_pos hu1 hu2
      have hB : 0 < v1 * v2 := Int.mul_pos_of_neg_of_neg hv1 hv2
      have hC : u1 * v2 < 0 := Int.mul_neg_of_pos_of_neg hu1 hv2
      have hD : u2 * v1 < 0 := Int.mul_neg_of_pos_of_neg hu2 hv1
      have e : 5 * v1 * v2 = 5 * (v1 * v2) := by poly_ring_r
      have hpos_norm : 0 < (u1 * u1 - 5 * (v1 * v1)) * (u2 * u2 - 5 * (v2 * v2)) :=
        Int.mul_pos (by omega) (by omega)
      exact ⟨by omega, by omega, by omega⟩
    · rw [sgnSq_pos_iff]; right; right
      have hA : u1 * u2 < 0 := Int.mul_neg_of_pos_of_neg hu1 hu2
      have hB : v1 * v2 < 0 := Int.mul_neg_of_neg_of_pos hv1 hv2
      have hC : 0 < u1 * v2 := Int.mul_pos hu1 hv2
      have hD : 0 < u2 * v1 := Int.mul_pos_of_neg_of_neg hu2 hv1
      have e : 5 * v1 * v2 = 5 * (v1 * v2) := by poly_ring_r
      have hneg_norm : (u1 * u1 - 5 * (v1 * v1)) * (u2 * u2 - 5 * (v2 * v2)) < 0 :=
        Int.mul_neg_of_pos_of_neg (by omega) (by omega)
      exact ⟨by omega, by omega, by omega⟩
  · rcases h2' with ⟨hu2, hv2, hor2⟩ | ⟨hu2, hv2, hsq2⟩ | ⟨hu2, hv2, hsq2⟩
    · rw [hcomm1, hcomm2]
      exact sqrt5Pos_mul_nonneg_left hu2 hv2 hor2 h1
    · rw [sgnSq_pos_iff]; right; right
      have hA : u1 * u2 < 0 := Int.mul_neg_of_neg_of_pos hu1 hu2
      have hB : v1 * v2 < 0 := Int.mul_neg_of_pos_of_neg hv1 hv2
      have hC : 0 < u1 * v2 := Int.mul_pos_of_neg_of_neg hu1 hv2
      have hD : 0 < u2 * v1 := Int.mul_pos hu2 hv1
      have e : 5 * v1 * v2 = 5 * (v1 * v2) := by poly_ring_r
      have hneg_norm : (u1 * u1 - 5 * (v1 * v1)) * (u2 * u2 - 5 * (v2 * v2)) < 0 :=
        Int.mul_neg_of_neg_of_pos (by omega) (by omega)
      exact ⟨by omega, by omega, by omega⟩
    · rw [sgnSq_pos_iff]; right; left
      have hA : 0 < u1 * u2 := Int.mul_pos_of_neg_of_neg hu1 hu2
      have hB : 0 < v1 * v2 := Int.mul_pos hv1 hv2
      have hC : u1 * v2 < 0 := Int.mul_neg_of_neg_of_pos hu1 hv2
      have hD : u2 * v1 < 0 := Int.mul_neg_of_neg_of_pos hu2 hv1
      have e : 5 * v1 * v2 = 5 * (v1 * v2) := by poly_ring_r
      have hpos_norm : 0 < (u1 * u1 - 5 * (v1 * v1)) * (u2 * u2 - 5 * (v2 * v2)) :=
        Int.mul_pos_of_neg_of_neg (by omega) (by omega)
      exact ⟨by omega, by omega, by omega⟩

theorem isPos_add {x y : ZPhi} (hx : isPos x) (hy : isPos y) : isPos (add x y) := by
  unfold isPos add at *
  have hu : 2 * (x.a + y.a) + (x.b + y.b) = (2 * x.a + x.b) + (2 * y.a + y.b) := by poly_ring_r
  rw [hu]
  exact sqrt5Pos_add hx hy

theorem isPos_mul {x y : ZPhi} (hx : isPos x) (hy : isPos y) : isPos (mul x y) := by
  unfold isPos mul at *
  dsimp only
  have h2 := sqrt5Pos_mul hx hy
  have hu : (2 * x.a + x.b) * (2 * y.a + y.b) + 5 * x.b * y.b =
      2 * (2 * (x.a * y.a + x.b * y.b) + (x.a * y.b + x.b * y.a + x.b * y.b)) := by poly_ring_r
  have hv : (2 * x.a + x.b) * y.b + (2 * y.a + y.b) * x.b =
      2 * (x.a * y.b + x.b * y.a + x.b * y.b) := by poly_ring_r
  have hs : ∀ n : Int, sgnSq (2 * n) = 4 * sgnSq n := by
    intro n; unfold sgnSq
    have e : 2 * n * (2 * n) = 4 * (n * n) := by poly_ring_r
    rcases int_le_or_lt 0 n with hn | hn
    · simp only [hn, show 0 ≤ 2 * n by omega, ↓reduceIte, e]
    · simp only [show ¬ 0 ≤ n by omega, show ¬ 0 ≤ 2 * n by omega, ↓reduceIte, e]; omega
  rw [hu, hv, hs, hs] at h2
  omega

/-- Exact trichotomy under the real embedding; the zero case uses irrationality of `sqrt(5)`. -/
theorem isPos_trichotomy (x : ZPhi) : isPos x ∨ x = zero ∨ isPos (neg x) := by
  unfold isPos neg
  have hneg : sgnSq (2 * -x.a + -x.b) + 5 * sgnSq (-x.b) =
      -(sgnSq (2 * x.a + x.b) + 5 * sgnSq x.b) := by
    rw [show 2 * -x.a + -x.b = -(2 * x.a + x.b) by poly_ring_r, sgnSq_neg, sgnSq_neg]
    poly_ring_r
  rw [hneg]
  rcases Int.lt_trichotomy 0 (sgnSq (2 * x.a + x.b) + 5 * sgnSq x.b) with hp | h0 | hn
  · exact Or.inl hp
  · right; left
    have huv : 2 * x.a + x.b = 0 ∧ x.b = 0 := by
      generalize 2 * x.a + x.b = u at h0
      generalize x.b = v at h0
      unfold sgnSq at h0
      have h1 := int_mul_self_nonneg u
      have h2 := int_mul_self_nonneg v
      by_cases hu : 0 ≤ u <;> by_cases hv : 0 ≤ v <;> simp only [hu, hv, ↓reduceIte] at h0
      · have h5 : 0 ≤ 5 * (v * v) := Int.mul_nonneg (by decide) h2
        have hu_le : u * u ≤ 0 := by
          have hle := Int.add_le_add_left h5 (u * u)
          rwa [Int.add_zero, ← h0] at hle
        have hu2 : u * u = 0 := Int.le_antisymm hu_le h1
        rw [hu2, Int.zero_add] at h0
        have hv2 : v * v = 0 :=
          (Int.mul_eq_zero.mp h0.symm).elim (fun h5z => absurd h5z (by decide)) id
        exact ⟨(Int.mul_eq_zero.mp hu2).elim id id, (Int.mul_eq_zero.mp hv2).elim id id⟩
      · have heq : u * u = 5 * (v * v) := by
          have hsub : u * u - 5 * (v * v) = 0 := by
            have hid : u * u - 5 * (v * v) = u * u + 5 * -(v * v) := by poly_ring_r
            rw [hid, ← h0]
          exact Int.sub_eq_zero.mp hsub
        exact int_sq_eq_five_mul_sq u v heq
      · have heq : u * u = 5 * (v * v) := by
          have hsub : 5 * (v * v) - u * u = 0 := by
            have hid : 5 * (v * v) - u * u = -(u * u) + 5 * (v * v) := by poly_ring_r
            rw [hid, ← h0]
          exact (Int.sub_eq_zero.mp hsub).symm
        exact int_sq_eq_five_mul_sq u v heq
      · have hpos1 : 0 < u * u := Int.mul_pos_of_neg_of_neg (Int.not_le.mp hu) (Int.not_le.mp hu)
        have hpos2 : 0 < v * v := Int.mul_pos_of_neg_of_neg (Int.not_le.mp hv) (Int.not_le.mp hv)
        have hsum_pos : 0 < u * u + 5 * (v * v) :=
          Int.add_pos hpos1 (Int.mul_pos (by decide) hpos2)
        have hsum_zero : u * u + 5 * (v * v) = 0 := by
          have hid : u * u + 5 * (v * v) = -(-(u * u) + 5 * -(v * v)) := by poly_ring_r
          rw [hid, ← h0]; rfl
        rw [hsum_zero] at hsum_pos
        exact absurd hsum_pos (Int.lt_irrefl 0)
    cases x with | mk a b =>
    rcases huv with ⟨h2a, rfl⟩
    rw [Int.add_zero] at h2a
    have ha : a = 0 := (Int.mul_eq_zero.mp h2a).elim (fun h2 => absurd h2 (by decide)) id
    subst ha
    rfl
  · refine Or.inr (Or.inr ?_)
    have hpos := Int.add_lt_add_left hn (-(sgnSq (2 * x.a + x.b) + 5 * sgnSq x.b))
    rwa [Int.add_left_neg, Int.add_zero] at hpos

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
