/-
  PvPCore/ExactRat.lean
  Constructive `Classical.choice`-free exact rational field `ExactRat` (`ℚ`),
  with `CommRingOps`, `LinearOrderedCommRing`, `DecidableEq`, `DecidableLT`,
  and exact multiplicative inverse / division lemmas.
-/

import PvPCore.Tactics

namespace PvPCore

open CommRingOps LinearOrderedCommRing

/-- Raw rational pair `num / den` with strictly positive denominator `den > 0`. -/
structure ExactRatRep where
  num : Int
  den : Int
  denPos : 0 < den

/-- Cross-multiplication equivalence on `ExactRatRep`. -/
def ExactRatRep.equiv (x y : ExactRatRep) : Prop :=
  x.num * y.den = y.num * x.den

instance : DecidableRel ExactRatRep.equiv := fun x y =>
  inferInstanceAs (Decidable (x.num * y.den = y.num * x.den))

private theorem exactRatRep_equiv_refl (x : ExactRatRep) : ExactRatRep.equiv x x := rfl

private theorem exactRatRep_equiv_symm {x y : ExactRatRep}
    (h : ExactRatRep.equiv x y) : ExactRatRep.equiv y x := h.symm

private theorem exactRatRep_equiv_trans {x y z : ExactRatRep}
    (hxy : ExactRatRep.equiv x y) (hyz : ExactRatRep.equiv y z) :
    ExactRatRep.equiv x z := by
  unfold ExactRatRep.equiv at *
  have hne : y.den ≠ 0 := Int.ne_of_gt y.denPos
  apply Int.eq_of_mul_eq_mul_right hne
  calc x.num * z.den * y.den = (x.num * y.den) * z.den := by poly_ring_r
    _ = (y.num * z.den) * x.den := by rw [hxy]; poly_ring_r
    _ = z.num * x.den * y.den := by rw [hyz]; poly_ring_r

instance exactRatRepSetoid : Setoid ExactRatRep where
  r := ExactRatRep.equiv
  iseqv := ⟨exactRatRep_equiv_refl, exactRatRep_equiv_symm, exactRatRep_equiv_trans⟩

/-- Constructive exact rational field `ℚ` defined as a quotient without `Classical.choice`. -/
abbrev ExactRat : Type := Quotient exactRatRepSetoid

/-- Canonical projection from `ExactRatRep` to `ExactRat`. -/
def exactRatMk (x : ExactRatRep) : ExactRat := Quotient.mk exactRatRepSetoid x

/-- Embed an integer `a : Int` into `ExactRat`. -/
def exactRatOfInt (a : Int) : ExactRat := exactRatMk ⟨a, 1, by decide⟩

/-- Exact rational quotient `a / b` for any integer `a` and nonzero integer `b`. -/
def exactRatDiv (a b : Int) (hb : b ≠ 0) : ExactRat :=
  if hpos : 0 < b then
    exactRatMk ⟨a, b, hpos⟩
  else
    exactRatMk ⟨-a, -b, by
      rcases Int.lt_trichotomy 0 b with h | h | h
      · exact absurd h hpos
      · exact absurd h.symm hb
      · omega⟩

private def exactRatRepNeg (x : ExactRatRep) : ExactRatRep :=
  ⟨-x.num, x.den, x.denPos⟩

private def exactRatRepAdd (x y : ExactRatRep) : ExactRatRep :=
  ⟨x.num * y.den + y.num * x.den, x.den * y.den, Int.mul_pos x.denPos y.denPos⟩

private def exactRatRepMul (x y : ExactRatRep) : ExactRatRep :=
  ⟨x.num * y.num, x.den * y.den, Int.mul_pos x.denPos y.denPos⟩

private def exactRatRepInv (x : ExactRatRep) : ExactRatRep :=
  if hpos : 0 < x.num then ⟨x.den, x.num, hpos⟩
  else if hneg : x.num < 0 then ⟨-x.den, -x.num, by omega⟩
  else ⟨0, 1, by decide⟩

private theorem exactRatRepNeg_congr {x y : ExactRatRep}
    (h : x ≈ y) : exactRatRepNeg x ≈ exactRatRepNeg y := by
  change (-x.num) * y.den = (-y.num) * x.den
  have h' : x.num * y.den = y.num * x.den := h
  calc (-x.num) * y.den = -(x.num * y.den) := by poly_ring_r
    _ = -(y.num * x.den) := by rw [h']
    _ = (-y.num) * x.den := by poly_ring_r

private theorem exactRatRepAdd_congr {x1 y1 x2 y2 : ExactRatRep}
    (hx : x1 ≈ x2) (hy : y1 ≈ y2) : exactRatRepAdd x1 y1 ≈ exactRatRepAdd x2 y2 := by
  change (x1.num * y1.den + y1.num * x1.den) * (x2.den * y2.den) =
         (x2.num * y2.den + y2.num * x2.den) * (x1.den * y1.den)
  have hx' : x1.num * x2.den = x2.num * x1.den := hx
  have hy' : y1.num * y2.den = y2.num * y1.den := hy
  calc (x1.num * y1.den + y1.num * x1.den) * (x2.den * y2.den)
      = (x1.num * x2.den) * (y1.den * y2.den) + (y1.num * y2.den) * (x1.den * x2.den) := by poly_ring_r
    _ = (x2.num * x1.den) * (y1.den * y2.den) + (y2.num * y1.den) * (x1.den * x2.den) := by rw [hx', hy']
    _ = (x2.num * y2.den + y2.num * x2.den) * (x1.den * y1.den) := by poly_ring_r

private theorem exactRatRepMul_congr {x1 y1 x2 y2 : ExactRatRep}
    (hx : x1 ≈ x2) (hy : y1 ≈ y2) : exactRatRepMul x1 y1 ≈ exactRatRepMul x2 y2 := by
  change (x1.num * y1.num) * (x2.den * y2.den) = (x2.num * y2.num) * (x1.den * y1.den)
  have hx' : x1.num * x2.den = x2.num * x1.den := hx
  have hy' : y1.num * y2.den = y2.num * y1.den := hy
  calc (x1.num * y1.num) * (x2.den * y2.den)
      = (x1.num * x2.den) * (y1.num * y2.den) := by poly_ring_r
    _ = (x2.num * x1.den) * (y2.num * y1.den) := by rw [hx', hy']
    _ = (x2.num * y2.num) * (x1.den * y1.den) := by poly_ring_r

private theorem exactRatRepInv_congr {x y : ExactRatRep}
    (h : x ≈ y) : exactRatRepInv x ≈ exactRatRepInv y := by
  have h' : x.num * y.den = y.num * x.den := h
  have hxd : 0 < x.den := x.denPos
  have hyd : 0 < y.den := y.denPos
  unfold exactRatRepInv
  by_cases hxpos : 0 < x.num
  · have hypos : 0 < y.num := by
      have hm : 0 < y.num * x.den := by rw [← h']; exact Int.mul_pos hxpos hyd
      by_cases hy : 0 < y.num
      · exact hy
      · have hle : y.num ≤ 0 := by omega
        have hnp : y.num * x.den ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hle (by omega)
        omega
    simp only [hxpos, hypos, ↓reduceDIte]
    change x.den * y.num = y.den * x.num
    calc x.den * y.num = y.num * x.den := by poly_ring_r
      _ = x.num * y.den := h'.symm
      _ = y.den * x.num := by poly_ring_r
  · by_cases hxneg : x.num < 0
    · have hyneg : y.num < 0 := by
        have hm : y.num * x.den < 0 := by
          rw [← h']
          have := Int.mul_pos (show 0 < -x.num by omega) hyd
          have h1 : (-x.num) * y.den = -(x.num * y.den) := by poly_ring_r
          omega
        by_cases hy : y.num < 0
        · exact hy
        · have hge : 0 ≤ y.num := by omega
          have hnn : 0 ≤ y.num * x.den := Int.mul_nonneg hge (by omega)
          omega
      have hynpos : ¬ (0 < y.num) := by omega
      simp only [hxpos, hxneg, hynpos, hyneg, ↓reduceDIte]
      change (-x.den) * (-y.num) = (-y.den) * (-x.num)
      calc (-x.den) * (-y.num) = y.num * x.den := by poly_ring_r
        _ = x.num * y.den := h'.symm
        _ = (-y.den) * (-x.num) := by poly_ring_r
    · have hx0 : x.num = 0 := by omega
      have hy0 : y.num = 0 := by
        rw [hx0, Int.zero_mul] at h'
        have hne : x.den ≠ 0 := Int.ne_of_gt hxd
        exact Int.eq_of_mul_eq_mul_right hne (by rw [← h', Int.zero_mul])
      have hynpos : ¬ (0 < y.num) := by omega
      have hynneg : ¬ (y.num < 0) := by omega
      simp only [hxpos, hxneg, hynpos, hynneg, ↓reduceDIte]
      rfl

instance : Zero ExactRat := ⟨exactRatOfInt 0⟩
instance : One ExactRat := ⟨exactRatOfInt 1⟩
instance : Neg ExactRat :=
  ⟨Quotient.lift (fun x => exactRatMk (exactRatRepNeg x))
    (fun _ _ h => Quotient.sound (exactRatRepNeg_congr h))⟩
instance : Add ExactRat :=
  ⟨Quotient.lift₂ (fun x y => exactRatMk (exactRatRepAdd x y))
    (fun _ _ _ _ hx hy => Quotient.sound (exactRatRepAdd_congr hx hy))⟩
instance : Sub ExactRat := ⟨fun a b => a + -b⟩
instance : Mul ExactRat :=
  ⟨Quotient.lift₂ (fun x y => exactRatMk (exactRatRepMul x y))
    (fun _ _ _ _ hx hy => Quotient.sound (exactRatRepMul_congr hx hy))⟩

/-- Multiplicative inverse on `ExactRat` (mapping `0` to `0`). -/
def exactRatInv : ExactRat → ExactRat :=
  Quotient.lift (fun x => exactRatMk (exactRatRepInv x))
    (fun _ _ h => Quotient.sound (exactRatRepInv_congr h))

instance : DecidableEq ExactRat := fun p q =>
  Quotient.recOnSubsingleton₂ p q (fun x y =>
    if h : ExactRatRep.equiv x y then isTrue (Quotient.sound h)
    else isFalse (fun heq => h (Quotient.exact heq)))

private theorem exactRatMk_zero : (0 : ExactRat) = exactRatMk ⟨0, 1, by decide⟩ := rfl
private theorem exactRatMk_one : (1 : ExactRat) = exactRatMk ⟨1, 1, by decide⟩ := rfl
private theorem exactRatMk_neg (x : ExactRatRep) :
    -(exactRatMk x) = exactRatMk (exactRatRepNeg x) := rfl
private theorem exactRatMk_add (x y : ExactRatRep) :
    exactRatMk x + exactRatMk y = exactRatMk (exactRatRepAdd x y) := rfl
private theorem exactRatMk_mul (x y : ExactRatRep) :
    exactRatMk x * exactRatMk y = exactRatMk (exactRatRepMul x y) := rfl

instance : CommRingOps ExactRat where
  add_comm a b := by
    induction a using Quotient.ind with
    | _ x =>
      induction b using Quotient.ind with
      | _ y =>
        show exactRatMk x + exactRatMk y = exactRatMk y + exactRatMk x
        rw [exactRatMk_add, exactRatMk_add]
        exact Quotient.sound (by
          change (x.num * y.den + y.num * x.den) * (y.den * x.den) =
                 (y.num * x.den + x.num * y.den) * (x.den * y.den)
          poly_ring_r)
  add_assoc a b c := by
    induction a using Quotient.ind with
    | _ x =>
      induction b using Quotient.ind with
      | _ y =>
        induction c using Quotient.ind with
        | _ z =>
          show exactRatMk x + exactRatMk y + exactRatMk z =
               exactRatMk x + (exactRatMk y + exactRatMk z)
          rw [exactRatMk_add, exactRatMk_add, exactRatMk_add, exactRatMk_add]
          exact Quotient.sound (by
            change ((x.num * y.den + y.num * x.den) * z.den + z.num * (x.den * y.den)) * (x.den * (y.den * z.den)) =
                   (x.num * (y.den * z.den) + (y.num * z.den + z.num * y.den) * x.den) * (x.den * y.den * z.den)
            poly_ring_r)
  zero_add a := by
    induction a using Quotient.ind with
    | _ x =>
      show (0 : ExactRat) + exactRatMk x = exactRatMk x
      rw [exactRatMk_zero, exactRatMk_add]
      exact Quotient.sound (by
        change (0 * x.den + x.num * 1) * x.den = x.num * (1 * x.den)
        poly_ring_r)
  add_neg a := by
    induction a using Quotient.ind with
    | _ x =>
      show exactRatMk x + -(exactRatMk x) = (0 : ExactRat)
      rw [exactRatMk_neg, exactRatMk_add, exactRatMk_zero]
      exact Quotient.sound (by
        change (x.num * x.den + (-x.num) * x.den) * 1 = 0 * (x.den * x.den)
        poly_ring_r)
  sub_eq_add_neg _ _ := rfl
  mul_comm a b := by
    induction a using Quotient.ind with
    | _ x =>
      induction b using Quotient.ind with
      | _ y =>
        show exactRatMk x * exactRatMk y = exactRatMk y * exactRatMk x
        rw [exactRatMk_mul, exactRatMk_mul]
        exact Quotient.sound (by
          change (x.num * y.num) * (y.den * x.den) = (y.num * x.num) * (x.den * y.den)
          poly_ring_r)
  mul_assoc a b c := by
    induction a using Quotient.ind with
    | _ x =>
      induction b using Quotient.ind with
      | _ y =>
        induction c using Quotient.ind with
        | _ z =>
          show exactRatMk x * exactRatMk y * exactRatMk z =
               exactRatMk x * (exactRatMk y * exactRatMk z)
          rw [exactRatMk_mul, exactRatMk_mul, exactRatMk_mul, exactRatMk_mul]
          exact Quotient.sound (by
            change (x.num * y.num * z.num) * (x.den * (y.den * z.den)) =
                   (x.num * (y.num * z.num)) * (x.den * y.den * z.den)
            poly_ring_r)
  one_mul a := by
    induction a using Quotient.ind with
    | _ x =>
      show (1 : ExactRat) * exactRatMk x = exactRatMk x
      rw [exactRatMk_one, exactRatMk_mul]
      exact Quotient.sound (by
        change (1 * x.num) * x.den = x.num * (1 * x.den)
        poly_ring_r)
  left_distrib a b c := by
    induction a using Quotient.ind with
    | _ x =>
      induction b using Quotient.ind with
      | _ y =>
        induction c using Quotient.ind with
        | _ z =>
          show exactRatMk x * (exactRatMk y + exactRatMk z) =
               exactRatMk x * exactRatMk y + exactRatMk x * exactRatMk z
          rw [exactRatMk_add, exactRatMk_mul, exactRatMk_mul, exactRatMk_mul, exactRatMk_add]
          exact Quotient.sound (by
            change (x.num * (y.num * z.den + z.num * y.den)) * ((x.den * y.den) * (x.den * z.den)) =
                   ((x.num * y.num) * (x.den * z.den) + (x.num * z.num) * (x.den * y.den)) * (x.den * (y.den * z.den))
            poly_ring_r)

private def exactRatRepLt (x y : ExactRatRep) : Prop :=
  x.num * y.den < y.num * x.den

private theorem exactRatRepLt_congr {x1 y1 x2 y2 : ExactRatRep}
    (hx : x1 ≈ x2) (hy : y1 ≈ y2) : exactRatRepLt x1 y1 = exactRatRepLt x2 y2 := by
  apply propext
  unfold exactRatRepLt
  have hx' : x1.num * x2.den = x2.num * x1.den := hx
  have hy' : y1.num * y2.den = y2.num * y1.den := hy
  have hp1 : 0 < x2.den * y2.den := Int.mul_pos x2.denPos y2.denPos
  have hp2 : 0 < x1.den * y1.den := Int.mul_pos x1.denPos y1.denPos
  have heqL : (x1.num * y1.den) * (x2.den * y2.den) = (x2.num * y2.den) * (x1.den * y1.den) := by
    calc (x1.num * y1.den) * (x2.den * y2.den) = (x1.num * x2.den) * (y1.den * y2.den) := by poly_ring_r
      _ = (x2.num * x1.den) * (y1.den * y2.den) := by rw [hx']
      _ = (x2.num * y2.den) * (x1.den * y1.den) := by poly_ring_r
  have heqR : (y1.num * x1.den) * (x2.den * y2.den) = (y2.num * x2.den) * (x1.den * y1.den) := by
    calc (y1.num * x1.den) * (x2.den * y2.den) = (y1.num * y2.den) * (x1.den * x2.den) := by poly_ring_r
      _ = (y2.num * y1.den) * (x1.den * x2.den) := by rw [hy']
      _ = (y2.num * x2.den) * (x1.den * y1.den) := by poly_ring_r
  constructor
  · intro hlt
    have h1 : (x1.num * y1.den) * (x2.den * y2.den) < (y1.num * x1.den) * (x2.den * y2.den) :=
      Int.mul_lt_mul_of_pos_right hlt hp1
    rw [heqL, heqR] at h1
    by_cases h2 : x2.num * y2.den < y2.num * x2.den
    · exact h2
    · have hge : y2.num * x2.den ≤ x2.num * y2.den := by omega
      have h3 := Int.mul_le_mul_of_nonneg_right hge (by omega : 0 ≤ x1.den * y1.den)
      omega
  · intro hlt
    have h1 : (x2.num * y2.den) * (x1.den * y1.den) < (y2.num * x2.den) * (x1.den * y1.den) :=
      Int.mul_lt_mul_of_pos_right hlt hp2
    rw [← heqL, ← heqR] at h1
    by_cases h2 : x1.num * y1.den < y1.num * x1.den
    · exact h2
    · have hge : y1.num * x1.den ≤ x1.num * y1.den := by omega
      have h3 := Int.mul_le_mul_of_nonneg_right hge (by omega : 0 ≤ x2.den * y2.den)
      omega

instance : LT ExactRat :=
  ⟨Quotient.lift₂ exactRatRepLt (fun _ _ _ _ hx hy => exactRatRepLt_congr hx hy)⟩

theorem exactRatMk_lt_iff (x y : ExactRatRep) :
    (exactRatMk x < exactRatMk y) ↔ (x.num * y.den < y.num * x.den) := Iff.rfl

instance (p q : ExactRat) : Decidable (p < q) :=
  Quotient.recOnSubsingleton₂ p q (fun x y =>
    inferInstanceAs (Decidable (x.num * y.den < y.num * x.den)))

instance : LinearOrderedCommRing ExactRat where
  zero_lt_one := by
    rw [exactRatMk_zero, exactRatMk_one, exactRatMk_lt_iff]; decide
  lt_irrefl a := by
    induction a using Quotient.ind with
    | _ x =>
      show ¬ (exactRatMk x < exactRatMk x)
      rw [exactRatMk_lt_iff]; exact Int.lt_irrefl _
  lt_trans {a b c} hxy hyz := by
    induction a using Quotient.ind with
    | _ x =>
      induction b using Quotient.ind with
      | _ y =>
        induction c using Quotient.ind with
        | _ z =>
          change exactRatMk x < exactRatMk y at hxy
          change exactRatMk y < exactRatMk z at hyz
          show exactRatMk x < exactRatMk z
          rw [exactRatMk_lt_iff] at hxy hyz ⊢
          have h1 : (x.num * y.den) * z.den < (y.num * x.den) * z.den :=
            Int.mul_lt_mul_of_pos_right hxy z.denPos
          have h2 : (y.num * z.den) * x.den < (z.num * y.den) * x.den :=
            Int.mul_lt_mul_of_pos_right hyz x.denPos
          have hmid : (y.num * x.den) * z.den = (y.num * z.den) * x.den := by poly_ring_r
          have h3 : (x.num * z.den) * y.den < (z.num * x.den) * y.den := by
            calc (x.num * z.den) * y.den = (x.num * y.den) * z.den := by poly_ring_r
              _ < (y.num * x.den) * z.den := h1
              _ = (y.num * z.den) * x.den := hmid
              _ < (z.num * y.den) * x.den := h2
              _ = (z.num * x.den) * y.den := by poly_ring_r
          by_cases hlt : x.num * z.den < z.num * x.den
          · exact hlt
          · have hge : z.num * x.den ≤ x.num * z.den := by omega
            have h4 := Int.mul_le_mul_of_nonneg_right hge (Int.le_of_lt y.denPos)
            omega
  lt_trichotomy a b := by
    induction a using Quotient.ind with
    | _ x =>
      induction b using Quotient.ind with
      | _ y =>
        show (exactRatMk x < exactRatMk y) ∨ exactRatMk x = exactRatMk y ∨ (exactRatMk y < exactRatMk x)
        rw [exactRatMk_lt_iff, exactRatMk_lt_iff]
        rcases Int.lt_trichotomy (x.num * y.den) (y.num * x.den) with hlt | heq | hgt
        · exact Or.inl hlt
        · exact Or.inr (Or.inl (Quotient.sound heq))
        · exact Or.inr (Or.inr hgt)
  add_lt_add_left {a b} hxy c := by
    induction a using Quotient.ind with
    | _ x =>
      induction b using Quotient.ind with
      | _ y =>
        induction c using Quotient.ind with
        | _ z =>
          change exactRatMk x < exactRatMk y at hxy
          show exactRatMk z + exactRatMk x < exactRatMk z + exactRatMk y
          rw [exactRatMk_lt_iff] at hxy
          rw [exactRatMk_add, exactRatMk_add, exactRatMk_lt_iff]
          change (z.num * x.den + x.num * z.den) * (z.den * y.den) <
                 (z.num * y.den + y.num * z.den) * (z.den * x.den)
          have hp : 0 < z.den * z.den := Int.mul_pos z.denPos z.denPos
          have hm := Int.mul_lt_mul_of_pos_right hxy hp
          have hL : (z.num * x.den + x.num * z.den) * (z.den * y.den) =
              z.num * x.den * z.den * y.den + (x.num * y.den) * (z.den * z.den) := by poly_ring_r
          have hR : (z.num * y.den + y.num * z.den) * (z.den * x.den) =
              z.num * x.den * z.den * y.den + (y.num * x.den) * (z.den * z.den) := by poly_ring_r
          rw [hL, hR]; omega
  mul_pos {a b} hx hy := by
    induction a using Quotient.ind with
    | _ x =>
      induction b using Quotient.ind with
      | _ y =>
        change (0 : ExactRat) < exactRatMk x at hx
        change (0 : ExactRat) < exactRatMk y at hy
        show (0 : ExactRat) < exactRatMk x * exactRatMk y
        rw [exactRatMk_zero, exactRatMk_lt_iff] at hx hy
        rw [exactRatMk_zero, exactRatMk_mul, exactRatMk_lt_iff]
        change 0 * (x.den * y.den) < (x.num * y.num) * 1
        dsimp only at hx hy
        have hx' : 0 < x.num := by omega
        have hy' : 0 < y.num := by omega
        have hm := Int.mul_pos hx' hy'
        omega

instance (p q : ExactRat) : Decidable (le p q) := by
  unfold le
  infer_instance

theorem exactRatOfInt_eq_intCast (a : Int) : exactRatOfInt a = (intCast a : ExactRat) := by
  have hnat : ∀ n : Nat, exactRatOfInt (n : Int) = (natCast n : ExactRat) := by
    intro n; induction n with
    | zero => rfl
    | succ k ih =>
        rw [natCast_succ, ← ih]
        show exactRatMk ⟨((k + 1 : Nat) : Int), 1, by decide⟩ =
             exactRatMk ⟨(k : Int), 1, by decide⟩ + exactRatMk ⟨1, 1, by decide⟩
        rw [exactRatMk_add]
        apply Quotient.sound
        change ((k + 1 : Nat) : Int) * (1 * 1) = ((k : Int) * 1 + 1 * 1) * 1
        omega
  cases a with
  | ofNat n => exact hnat n
  | negSucc n =>
      change exactRatOfInt (Int.negSucc n) = -(natCast (n + 1) : ExactRat)
      rw [← hnat (n + 1)]
      show exactRatMk ⟨Int.negSucc n, 1, by decide⟩ = -(exactRatMk ⟨((n + 1 : Nat) : Int), 1, by decide⟩)
      rw [exactRatMk_neg]
      apply Quotient.sound
      change Int.negSucc n * 1 = (-((n + 1 : Nat) : Int)) * 1
      omega

theorem exactRat_mul_inv_cancel {q : ExactRat} (hq : q ≠ 0) : q * exactRatInv q = 1 := by
  induction q using Quotient.ind with
  | _ x =>
    have hne : x.num ≠ 0 := by
      intro h0; apply hq
      rw [exactRatMk_zero]
      apply Quotient.sound
      change x.num * 1 = 0 * x.den; rw [h0]; simp
    show exactRatMk x * exactRatMk (exactRatRepInv x) = (1 : ExactRat)
    rw [exactRatMk_mul, exactRatMk_one]
    apply Quotient.sound
    unfold exactRatRepMul exactRatRepInv
    by_cases hpos : 0 < x.num
    · simp only [hpos, ↓reduceDIte]
      change (x.num * x.den) * 1 = 1 * (x.den * x.num); poly_ring_r
    · have hneg : x.num < 0 := by
        rcases Int.lt_trichotomy x.num 0 with h | h | h
        · exact h
        · exact absurd h hne
        · exact absurd h hpos
      simp only [hpos, hneg, ↓reduceDIte]
      change (x.num * (-x.den)) * 1 = 1 * (x.den * (-x.num)); poly_ring_r

theorem exactRatDiv_mul_cancel (a b : Int) (hb : b ≠ 0) :
    exactRatOfInt b * exactRatDiv a b hb = exactRatOfInt a := by
  unfold exactRatDiv exactRatOfInt
  by_cases hpos : 0 < b
  · simp only [hpos, ↓reduceDIte]
    rw [exactRatMk_mul]
    apply Quotient.sound
    change (b * a) * 1 = a * (1 * b); poly_ring_r
  · simp only [hpos, ↓reduceDIte]
    rw [exactRatMk_mul]
    apply Quotient.sound
    change (b * (-a)) * 1 = a * (1 * (-b)); poly_ring_r

theorem exactRatDiv_eq_mul_inv (a b : Int) (hb : b ≠ 0) :
    exactRatDiv a b hb = exactRatOfInt a * exactRatInv (exactRatOfInt b) := by
  have hbQ : exactRatOfInt b ≠ 0 := by
    intro h0
    have heq := Quotient.exact h0
    change b * 1 = 0 * 1 at heq
    rw [Int.mul_one, Int.zero_mul] at heq
    exact hb heq
  have hmul : exactRatOfInt b * exactRatDiv a b hb =
      exactRatOfInt b * (exactRatOfInt a * exactRatInv (exactRatOfInt b)) := by
    rw [exactRatDiv_mul_cancel a b hb]
    calc exactRatOfInt a = exactRatOfInt a * 1 := (mul_one _).symm
      _ = exactRatOfInt a * (exactRatOfInt b * exactRatInv (exactRatOfInt b)) := by
            rw [exactRat_mul_inv_cancel hbQ]
      _ = exactRatOfInt b * (exactRatOfInt a * exactRatInv (exactRatOfInt b)) := by poly_ring_r
  have h1 := congrArg (exactRatInv (exactRatOfInt b) * ·) hmul
  rw [← mul_assoc, ← mul_assoc, mul_comm (exactRatInv (exactRatOfInt b)),
      exactRat_mul_inv_cancel hbQ, one_mul, one_mul] at h1
  exact h1

theorem exactRatOfInt_pos {a : Int} (ha : 0 < a) : (0 : ExactRat) < exactRatOfInt a := by
  rw [exactRatMk_zero]; unfold exactRatOfInt; rw [exactRatMk_lt_iff]; dsimp only; omega

theorem exactRatOfInt_nonneg {a : Int} (ha : 0 ≤ a) : le (0 : ExactRat) (exactRatOfInt a) := by
  rcases Int.lt_or_eq_of_le ha with hlt | heq
  · exact Or.inl (exactRatOfInt_pos hlt)
  · right; rw [← heq]; rfl

theorem exactRatDiv_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 < b) :
    le (0 : ExactRat) (exactRatDiv a b (Int.ne_of_gt hb)) := by
  unfold exactRatDiv
  simp only [hb, ↓reduceDIte]
  rcases Int.lt_or_eq_of_le ha with hlt | heq
  · left; rw [exactRatMk_zero, exactRatMk_lt_iff]; dsimp only; omega
  · right; rw [exactRatMk_zero]; apply Quotient.sound; change (0 : Int) * b = a * 1; omega

theorem exactRatOfInt_mul (a b : Int) :
    exactRatOfInt (a * b) = exactRatOfInt a * exactRatOfInt b := by
  rw [exactRatOfInt_eq_intCast, exactRatOfInt_eq_intCast, exactRatOfInt_eq_intCast, intCast_mul]

theorem exactRatOfInt_add (a b : Int) :
    exactRatOfInt (a + b) = exactRatOfInt a + exactRatOfInt b := by
  rw [exactRatOfInt_eq_intCast, exactRatOfInt_eq_intCast, exactRatOfInt_eq_intCast, intCast_add]

theorem exactRatOfInt_ne_zero {a : Int} (ha : a ≠ 0) : exactRatOfInt a ≠ 0 := by
  intro h0; have heq := Quotient.exact h0
  change a * 1 = 0 * 1 at heq; omega

theorem exactRatDiv_zero_left (b : Int) (hb : b ≠ 0) : exactRatDiv 0 b hb = 0 := by
  rw [exactRatDiv_eq_mul_inv]
  show (0 : ExactRat) * _ = 0
  exact zero_mul _

theorem exactRatDiv_self (b : Int) (hb : b ≠ 0) : exactRatDiv b b hb = 1 := by
  rw [exactRatDiv_eq_mul_inv]
  exact exactRat_mul_inv_cancel (exactRatOfInt_ne_zero hb)

theorem exactRatInv_pos {q : ExactRat} (hq : (0 : ExactRat) < q) : (0 : ExactRat) < exactRatInv q := by
  rcases lt_trichotomy (0 : ExactRat) (exactRatInv q) with hpos | heq | hneg
  · exact hpos
  · exfalso
    have h1 := exactRat_mul_inv_cancel (ne_of_lt hq).symm
    rw [← heq, mul_zero] at h1
    exact ne_of_lt LinearOrderedCommRing.zero_lt_one h1
  · exfalso
    have hmul := mul_pos hq ((neg_pos_iff _).mpr hneg)
    rw [mul_neg, exactRat_mul_inv_cancel (ne_of_lt hq).symm] at hmul
    exact lt_irrefl (0 : ExactRat) (lt_trans LinearOrderedCommRing.zero_lt_one ((neg_pos_iff 1).mp hmul))

end PvPCore
