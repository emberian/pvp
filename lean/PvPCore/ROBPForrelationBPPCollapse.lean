/-
  PvPCore/ROBPForrelationBPPCollapse.lean
  Poly-Width Permuted ROBP 2-Forrelation and 3-Forrelation PromiseBPP Collapse,
  Van den Nest Doubled-Transfer Fourier Sampling, Poly-k Width-2/3/4 PromiseBQP-Completeness,
  k = 4 CT-State Sign-Problem Barrier, and Derandomization Obstructions (Classical.choice-Free).

  Prior-Art Attribution:
  - Sequential bit-by-bit Fourier sampling for computationally tractable (CT) states and
    importance-sampled overlap estimation follow Van den Nest (arXiv:0911.1624) and
    Schwarz-Van den Nest (arXiv:1210.0974).
  - The k-fold Forrelation compilation from universal quantum circuits reuses the
    Aaronson-Ambainis (STOC 2015) gadgetry already formalized in PvPCore.WhiteBoxForrelation.
  - What is proved here is the sharp k in {2, 3} vs. k = 4 vs. k = poly(n) trichotomy for
    poly-width permuted Read-Once Branching Programs:
      1. Exact O(n w^2) permuted ROBP Walsh transfer-matrix evaluation and row-L1 magnitude bound.
      2. Exact unit second moment (Parseval collapse) and B-sample i.i.d. integer Chebyshev
         concentration for uniform-y estimation of WB-2-FORR(poly-width permuted ROBP, arbitrary g).
      3. Exact doubled-transfer Kronecker marginalization, its O(n w^2) rank-1 quadratic-form
         backward recurrence, exact denominator cancellation in 3-Forrelation importance sampling
         over exact rationals, and B-sample P_1^{otimes B} Chebyshev concentration for
         WB-3-FORR(poly-width permuted ROBP, arbitrary f_2, poly-width permuted ROBP).
      4. Poly-fold (k = poly(n)) constant-gap PromiseBQP-completeness using unpermuted width-2
         (and embedded width-3 / width-4) ROBP layers with zero folding decay.
      5. At k = 4: exact reduction Phi_4(b_m, f_2, f_3, b_m) = Phi_2(b_m xor f_2, b_m xor f_3),
         exact 2^n second-moment blowup for uniform, CT-product, and arbitrary joint (y, z)
         importance distributions, Myhill-Nerode induced-matching / AA15-fold / clock-MUX
         exponential ROBP width lower bounds, and derandomization barriers against raw-estimator
         PRGs and exponentially small-bias distributions.
-/

import PvPCore.PermutedROBPForrelation

namespace PvPCore

open CommRingOps LinearOrderedCommRing

-- ============================================================================
-- Section 1: Constructive Exact Rationals (robpk_Rat) and Batch Summation
-- ============================================================================

private theorem robpk_int_mul_self_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases ha : 0 ≤ a
  · exact Int.mul_nonneg ha ha
  · have h1 : 0 ≤ (-a) * (-a) := Int.mul_nonneg (by omega) (by omega)
    have h2 : (-a) * (-a) = a * a := by poly_ring_r
    omega

private theorem robpk_natCast_int_eq (n : Nat) : (natCast n : Int) = (n : Int) := by
  induction n with
  | zero => rfl
  | succ k ih =>
      rw [natCast_succ, ih]; omega

private theorem robpk_intCast_int_eq (a : Int) : (intCast a : Int) = a := by
  cases a with
  | ofNat n => exact robpk_natCast_int_eq n
  | negSucc n =>
      show -(natCast (n + 1) : Int) = Int.negSucc n
      rw [robpk_natCast_int_eq]; omega

private theorem robpk_cubeSum_finSum_comm {R : Type} [CommRingOps R] {a : Nat} :
    {v : Nat} → (F : (Fin v → Bool) → Fin a → R) →
    cubeSum (fun y => finSum (fun k => F y k)) = finSum (fun k => cubeSum (fun y => F y k))
  | 0, _ => rfl
  | _ + 1, F => by
      simp only [cubeSum]
      rw [robpk_cubeSum_finSum_comm (fun y k => F (bsnoc y false) k),
          robpk_cubeSum_finSum_comm (fun y k => F (bsnoc y true) k), ← finSum_add]

/-- Raw rational pair `num / den` with strictly positive denominator `den > 0`. -/
structure robpk_RatRep where
  num : Int
  den : Int
  denPos : 0 < den

/-- Cross-multiplication equivalence on `robpk_RatRep`. -/
def robpk_RatRep.equiv (x y : robpk_RatRep) : Prop :=
  x.num * y.den = y.num * x.den

instance : DecidableRel robpk_RatRep.equiv := fun x y =>
  inferInstanceAs (Decidable (x.num * y.den = y.num * x.den))

private theorem robpk_ratRep_equiv_refl (x : robpk_RatRep) : robpk_RatRep.equiv x x := rfl

private theorem robpk_ratRep_equiv_symm {x y : robpk_RatRep}
    (h : robpk_RatRep.equiv x y) : robpk_RatRep.equiv y x := h.symm

private theorem robpk_ratRep_equiv_trans {x y z : robpk_RatRep}
    (hxy : robpk_RatRep.equiv x y) (hyz : robpk_RatRep.equiv y z) :
    robpk_RatRep.equiv x z := by
  unfold robpk_RatRep.equiv at *
  have hne : y.den ≠ 0 := Int.ne_of_gt y.denPos
  apply Int.eq_of_mul_eq_mul_right hne
  calc x.num * z.den * y.den = (x.num * y.den) * z.den := by poly_ring_r
    _ = (y.num * z.den) * x.den := by rw [hxy]; poly_ring_r
    _ = z.num * x.den * y.den := by rw [hyz]; poly_ring_r

instance robpk_ratRepSetoid : Setoid robpk_RatRep where
  r := robpk_RatRep.equiv
  iseqv := ⟨robpk_ratRep_equiv_refl, robpk_ratRep_equiv_symm, robpk_ratRep_equiv_trans⟩

/-- Constructive exact rational field `Q` defined as a quotient without `Classical.choice`. -/
abbrev robpk_Rat : Type := Quotient robpk_ratRepSetoid

/-- Canonical projection from `robpk_RatRep` to `robpk_Rat`. -/
def robpk_ratMk (x : robpk_RatRep) : robpk_Rat := Quotient.mk robpk_ratRepSetoid x

/-- Embed an integer `a : Int` into `robpk_Rat`. -/
def robpk_ratOfInt (a : Int) : robpk_Rat := robpk_ratMk ⟨a, 1, by decide⟩

/-- Exact rational quotient `a / b` for any integer `a` and nonzero integer `b`. -/
def robpk_ratDiv (a b : Int) (hb : b ≠ 0) : robpk_Rat :=
  if hpos : 0 < b then
    robpk_ratMk ⟨a, b, hpos⟩
  else
    robpk_ratMk ⟨-a, -b, by omega⟩

private def robpk_ratRepNeg (x : robpk_RatRep) : robpk_RatRep :=
  ⟨-x.num, x.den, x.denPos⟩

private def robpk_ratRepAdd (x y : robpk_RatRep) : robpk_RatRep :=
  ⟨x.num * y.den + y.num * x.den, x.den * y.den, Int.mul_pos x.denPos y.denPos⟩

private def robpk_ratRepMul (x y : robpk_RatRep) : robpk_RatRep :=
  ⟨x.num * y.num, x.den * y.den, Int.mul_pos x.denPos y.denPos⟩

private def robpk_ratRepInv (x : robpk_RatRep) : robpk_RatRep :=
  if hpos : 0 < x.num then ⟨x.den, x.num, hpos⟩
  else if hneg : x.num < 0 then ⟨-x.den, -x.num, by omega⟩
  else ⟨0, 1, by decide⟩

private theorem robpk_ratRepNeg_congr {x y : robpk_RatRep}
    (h : x ≈ y) : robpk_ratRepNeg x ≈ robpk_ratRepNeg y := by
  change (-x.num) * y.den = (-y.num) * x.den
  have h' : x.num * y.den = y.num * x.den := h
  calc (-x.num) * y.den = -(x.num * y.den) := by poly_ring_r
    _ = -(y.num * x.den) := by rw [h']
    _ = (-y.num) * x.den := by poly_ring_r

private theorem robpk_ratRepAdd_congr {x1 y1 x2 y2 : robpk_RatRep}
    (hx : x1 ≈ x2) (hy : y1 ≈ y2) : robpk_ratRepAdd x1 y1 ≈ robpk_ratRepAdd x2 y2 := by
  change (x1.num * y1.den + y1.num * x1.den) * (x2.den * y2.den) =
         (x2.num * y2.den + y2.num * x2.den) * (x1.den * y1.den)
  have hx' : x1.num * x2.den = x2.num * x1.den := hx
  have hy' : y1.num * y2.den = y2.num * y1.den := hy
  calc (x1.num * y1.den + y1.num * x1.den) * (x2.den * y2.den)
      = (x1.num * x2.den) * (y1.den * y2.den) + (y1.num * y2.den) * (x1.den * x2.den) := by poly_ring_r
    _ = (x2.num * x1.den) * (y1.den * y2.den) + (y2.num * y1.den) * (x1.den * x2.den) := by rw [hx', hy']
    _ = (x2.num * y2.den + y2.num * x2.den) * (x1.den * y1.den) := by poly_ring_r

private theorem robpk_ratRepMul_congr {x1 y1 x2 y2 : robpk_RatRep}
    (hx : x1 ≈ x2) (hy : y1 ≈ y2) : robpk_ratRepMul x1 y1 ≈ robpk_ratRepMul x2 y2 := by
  change (x1.num * y1.num) * (x2.den * y2.den) = (x2.num * y2.num) * (x1.den * y1.den)
  have hx' : x1.num * x2.den = x2.num * x1.den := hx
  have hy' : y1.num * y2.den = y2.num * y1.den := hy
  calc (x1.num * y1.num) * (x2.den * y2.den)
      = (x1.num * x2.den) * (y1.num * y2.den) := by poly_ring_r
    _ = (x2.num * x1.den) * (y2.num * y1.den) := by rw [hx', hy']
    _ = (x2.num * y2.num) * (x1.den * y1.den) := by poly_ring_r

private theorem robpk_ratRepInv_congr {x y : robpk_RatRep}
    (h : x ≈ y) : robpk_ratRepInv x ≈ robpk_ratRepInv y := by
  have h' : x.num * y.den = y.num * x.den := h
  have hxd : 0 < x.den := x.denPos
  have hyd : 0 < y.den := y.denPos
  unfold robpk_ratRepInv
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

instance : Zero robpk_Rat := ⟨robpk_ratOfInt 0⟩
instance : One robpk_Rat := ⟨robpk_ratOfInt 1⟩
instance : Neg robpk_Rat :=
  ⟨Quotient.lift (fun x => robpk_ratMk (robpk_ratRepNeg x))
    (fun _ _ h => Quotient.sound (robpk_ratRepNeg_congr h))⟩
instance : Add robpk_Rat :=
  ⟨Quotient.lift₂ (fun x y => robpk_ratMk (robpk_ratRepAdd x y))
    (fun _ _ _ _ hx hy => Quotient.sound (robpk_ratRepAdd_congr hx hy))⟩
instance : Sub robpk_Rat := ⟨fun a b => a + -b⟩
instance : Mul robpk_Rat :=
  ⟨Quotient.lift₂ (fun x y => robpk_ratMk (robpk_ratRepMul x y))
    (fun _ _ _ _ hx hy => Quotient.sound (robpk_ratRepMul_congr hx hy))⟩

/-- Multiplicative inverse on `robpk_Rat` (mapping `0` to `0`). -/
def robpk_ratInv : robpk_Rat → robpk_Rat :=
  Quotient.lift (fun x => robpk_ratMk (robpk_ratRepInv x))
    (fun _ _ h => Quotient.sound (robpk_ratRepInv_congr h))

instance : DecidableEq robpk_Rat := fun p q =>
  Quotient.recOnSubsingleton₂ p q (fun x y =>
    if h : robpk_RatRep.equiv x y then isTrue (Quotient.sound h)
    else isFalse (fun heq => h (Quotient.exact heq)))

private theorem robpk_ratMk_zero : (0 : robpk_Rat) = robpk_ratMk ⟨0, 1, by decide⟩ := rfl
private theorem robpk_ratMk_one : (1 : robpk_Rat) = robpk_ratMk ⟨1, 1, by decide⟩ := rfl
private theorem robpk_ratMk_neg (x : robpk_RatRep) :
    -(robpk_ratMk x) = robpk_ratMk (robpk_ratRepNeg x) := rfl
private theorem robpk_ratMk_add (x y : robpk_RatRep) :
    robpk_ratMk x + robpk_ratMk y = robpk_ratMk (robpk_ratRepAdd x y) := rfl
private theorem robpk_ratMk_mul (x y : robpk_RatRep) :
    robpk_ratMk x * robpk_ratMk y = robpk_ratMk (robpk_ratRepMul x y) := rfl

instance : CommRingOps robpk_Rat where
  add_comm a b := by
    induction a using Quotient.ind with
    | _ x =>
      induction b using Quotient.ind with
      | _ y =>
        show robpk_ratMk x + robpk_ratMk y = robpk_ratMk y + robpk_ratMk x
        rw [robpk_ratMk_add, robpk_ratMk_add]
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
          show robpk_ratMk x + robpk_ratMk y + robpk_ratMk z =
               robpk_ratMk x + (robpk_ratMk y + robpk_ratMk z)
          rw [robpk_ratMk_add, robpk_ratMk_add, robpk_ratMk_add, robpk_ratMk_add]
          exact Quotient.sound (by
            change ((x.num * y.den + y.num * x.den) * z.den + z.num * (x.den * y.den)) * (x.den * (y.den * z.den)) =
                   (x.num * (y.den * z.den) + (y.num * z.den + z.num * y.den) * x.den) * (x.den * y.den * z.den)
            poly_ring_r)
  zero_add a := by
    induction a using Quotient.ind with
    | _ x =>
      show (0 : robpk_Rat) + robpk_ratMk x = robpk_ratMk x
      rw [robpk_ratMk_zero, robpk_ratMk_add]
      exact Quotient.sound (by
        change (0 * x.den + x.num * 1) * x.den = x.num * (1 * x.den)
        poly_ring_r)
  add_neg a := by
    induction a using Quotient.ind with
    | _ x =>
      show robpk_ratMk x + -(robpk_ratMk x) = (0 : robpk_Rat)
      rw [robpk_ratMk_neg, robpk_ratMk_add, robpk_ratMk_zero]
      exact Quotient.sound (by
        change (x.num * x.den + (-x.num) * x.den) * 1 = 0 * (x.den * x.den)
        poly_ring_r)
  sub_eq_add_neg _ _ := rfl
  mul_comm a b := by
    induction a using Quotient.ind with
    | _ x =>
      induction b using Quotient.ind with
      | _ y =>
        show robpk_ratMk x * robpk_ratMk y = robpk_ratMk y * robpk_ratMk x
        rw [robpk_ratMk_mul, robpk_ratMk_mul]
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
          show robpk_ratMk x * robpk_ratMk y * robpk_ratMk z =
               robpk_ratMk x * (robpk_ratMk y * robpk_ratMk z)
          rw [robpk_ratMk_mul, robpk_ratMk_mul, robpk_ratMk_mul, robpk_ratMk_mul]
          exact Quotient.sound (by
            change (x.num * y.num * z.num) * (x.den * (y.den * z.den)) =
                   (x.num * (y.num * z.num)) * (x.den * y.den * z.den)
            poly_ring_r)
  one_mul a := by
    induction a using Quotient.ind with
    | _ x =>
      show (1 : robpk_Rat) * robpk_ratMk x = robpk_ratMk x
      rw [robpk_ratMk_one, robpk_ratMk_mul]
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
          show robpk_ratMk x * (robpk_ratMk y + robpk_ratMk z) =
               robpk_ratMk x * robpk_ratMk y + robpk_ratMk x * robpk_ratMk z
          rw [robpk_ratMk_add, robpk_ratMk_mul, robpk_ratMk_mul, robpk_ratMk_mul, robpk_ratMk_add]
          exact Quotient.sound (by
            change (x.num * (y.num * z.den + z.num * y.den)) * ((x.den * y.den) * (x.den * z.den)) =
                   ((x.num * y.num) * (x.den * z.den) + (x.num * z.num) * (x.den * y.den)) * (x.den * (y.den * z.den))
            poly_ring_r)

private def robpk_ratRepLt (x y : robpk_RatRep) : Prop :=
  x.num * y.den < y.num * x.den

private theorem robpk_ratRepLt_congr {x1 y1 x2 y2 : robpk_RatRep}
    (hx : x1 ≈ x2) (hy : y1 ≈ y2) : robpk_ratRepLt x1 y1 = robpk_ratRepLt x2 y2 := by
  apply propext
  unfold robpk_ratRepLt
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

instance : LT robpk_Rat :=
  ⟨Quotient.lift₂ robpk_ratRepLt (fun _ _ _ _ hx hy => robpk_ratRepLt_congr hx hy)⟩

private theorem robpk_ratMk_lt_iff (x y : robpk_RatRep) :
    (robpk_ratMk x < robpk_ratMk y) ↔ (x.num * y.den < y.num * x.den) := Iff.rfl

instance (p q : robpk_Rat) : Decidable (p < q) :=
  Quotient.recOnSubsingleton₂ p q (fun x y =>
    inferInstanceAs (Decidable (x.num * y.den < y.num * x.den)))

instance : LinearOrderedCommRing robpk_Rat where
  zero_lt_one := by
    rw [robpk_ratMk_zero, robpk_ratMk_one, robpk_ratMk_lt_iff]; decide
  lt_irrefl a := by
    induction a using Quotient.ind with
    | _ x =>
      show ¬ (robpk_ratMk x < robpk_ratMk x)
      rw [robpk_ratMk_lt_iff]; exact Int.lt_irrefl _
  lt_trans {a b c} hxy hyz := by
    induction a using Quotient.ind with
    | _ x =>
      induction b using Quotient.ind with
      | _ y =>
        induction c using Quotient.ind with
        | _ z =>
          change robpk_ratMk x < robpk_ratMk y at hxy
          change robpk_ratMk y < robpk_ratMk z at hyz
          show robpk_ratMk x < robpk_ratMk z
          rw [robpk_ratMk_lt_iff] at hxy hyz ⊢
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
        show (robpk_ratMk x < robpk_ratMk y) ∨ robpk_ratMk x = robpk_ratMk y ∨ (robpk_ratMk y < robpk_ratMk x)
        rw [robpk_ratMk_lt_iff, robpk_ratMk_lt_iff]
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
          change robpk_ratMk x < robpk_ratMk y at hxy
          show robpk_ratMk z + robpk_ratMk x < robpk_ratMk z + robpk_ratMk y
          rw [robpk_ratMk_lt_iff] at hxy
          rw [robpk_ratMk_add, robpk_ratMk_add, robpk_ratMk_lt_iff]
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
        change (0 : robpk_Rat) < robpk_ratMk x at hx
        change (0 : robpk_Rat) < robpk_ratMk y at hy
        show (0 : robpk_Rat) < robpk_ratMk x * robpk_ratMk y
        rw [robpk_ratMk_zero, robpk_ratMk_lt_iff] at hx hy
        rw [robpk_ratMk_zero, robpk_ratMk_mul, robpk_ratMk_lt_iff]
        change 0 * (x.den * y.den) < (x.num * y.num) * 1
        dsimp only at hx hy
        have hx' : 0 < x.num := by omega
        have hy' : 0 < y.num := by omega
        have hm := Int.mul_pos hx' hy'
        omega

instance (p q : robpk_Rat) : Decidable (le p q) := by
  unfold le
  infer_instance

theorem robpk_ratOfInt_eq_intCast (a : Int) : robpk_ratOfInt a = (intCast a : robpk_Rat) := by
  have hnat : ∀ n : Nat, robpk_ratOfInt (n : Int) = (natCast n : robpk_Rat) := by
    intro n; induction n with
    | zero => rfl
    | succ k ih =>
        rw [natCast_succ, ← ih]
        show robpk_ratMk ⟨((k + 1 : Nat) : Int), 1, by decide⟩ =
             robpk_ratMk ⟨(k : Int), 1, by decide⟩ + robpk_ratMk ⟨1, 1, by decide⟩
        rw [robpk_ratMk_add]
        apply Quotient.sound
        change ((k + 1 : Nat) : Int) * (1 * 1) = ((k : Int) * 1 + 1 * 1) * 1
        omega
  cases a with
  | ofNat n => exact hnat n
  | negSucc n =>
      change robpk_ratOfInt (Int.negSucc n) = -(natCast (n + 1) : robpk_Rat)
      rw [← hnat (n + 1)]
      show robpk_ratMk ⟨Int.negSucc n, 1, by decide⟩ = -(robpk_ratMk ⟨((n + 1 : Nat) : Int), 1, by decide⟩)
      rw [robpk_ratMk_neg]
      apply Quotient.sound
      change Int.negSucc n * 1 = (-((n + 1 : Nat) : Int)) * 1
      omega

theorem robpk_rat_mul_inv_cancel {q : robpk_Rat} (hq : q ≠ 0) : q * robpk_ratInv q = 1 := by
  induction q using Quotient.ind with
  | _ x =>
    have hne : x.num ≠ 0 := by
      intro h0; apply hq
      rw [robpk_ratMk_zero]
      apply Quotient.sound
      change x.num * 1 = 0 * x.den; rw [h0]; simp
    show robpk_ratMk x * robpk_ratMk (robpk_ratRepInv x) = (1 : robpk_Rat)
    rw [robpk_ratMk_mul, robpk_ratMk_one]
    apply Quotient.sound
    unfold robpk_ratRepMul robpk_ratRepInv
    by_cases hpos : 0 < x.num
    · simp only [hpos, ↓reduceDIte]
      change (x.num * x.den) * 1 = 1 * (x.den * x.num); poly_ring_r
    · have hneg : x.num < 0 := by omega
      simp only [hpos, hneg, ↓reduceDIte]
      change (x.num * (-x.den)) * 1 = 1 * (x.den * (-x.num)); poly_ring_r

theorem robpk_ratDiv_mul_cancel (a b : Int) (hb : b ≠ 0) :
    robpk_ratOfInt b * robpk_ratDiv a b hb = robpk_ratOfInt a := by
  unfold robpk_ratDiv robpk_ratOfInt
  by_cases hpos : 0 < b
  · simp only [hpos, ↓reduceDIte]
    rw [robpk_ratMk_mul]
    apply Quotient.sound
    change (b * a) * 1 = a * (1 * b); poly_ring_r
  · simp only [hpos, ↓reduceDIte]
    rw [robpk_ratMk_mul]
    apply Quotient.sound
    change (b * (-a)) * 1 = a * (1 * (-b)); poly_ring_r

theorem robpk_ratDiv_eq_mul_inv (a b : Int) (hb : b ≠ 0) :
    robpk_ratDiv a b hb = robpk_ratOfInt a * robpk_ratInv (robpk_ratOfInt b) := by
  have hbQ : robpk_ratOfInt b ≠ 0 := by
    intro h0
    have heq := Quotient.exact h0
    change b * 1 = 0 * 1 at heq; omega
  have hmul : robpk_ratOfInt b * robpk_ratDiv a b hb =
      robpk_ratOfInt b * (robpk_ratOfInt a * robpk_ratInv (robpk_ratOfInt b)) := by
    rw [robpk_ratDiv_mul_cancel a b hb]
    calc robpk_ratOfInt a = robpk_ratOfInt a * 1 := (mul_one _).symm
      _ = robpk_ratOfInt a * (robpk_ratOfInt b * robpk_ratInv (robpk_ratOfInt b)) := by
            rw [robpk_rat_mul_inv_cancel hbQ]
      _ = robpk_ratOfInt b * (robpk_ratOfInt a * robpk_ratInv (robpk_ratOfInt b)) := by poly_ring_r
  have h1 := congrArg (robpk_ratInv (robpk_ratOfInt b) * ·) hmul
  rw [← mul_assoc, ← mul_assoc, mul_comm (robpk_ratInv (robpk_ratOfInt b)),
      robpk_rat_mul_inv_cancel hbQ, one_mul, one_mul] at h1
  exact h1

theorem robpk_ratOfInt_pos {a : Int} (ha : 0 < a) : (0 : robpk_Rat) < robpk_ratOfInt a := by
  rw [robpk_ratMk_zero]; unfold robpk_ratOfInt; rw [robpk_ratMk_lt_iff]; dsimp only; omega

theorem robpk_ratOfInt_nonneg {a : Int} (ha : 0 ≤ a) : le (0 : robpk_Rat) (robpk_ratOfInt a) := by
  rcases Int.lt_or_eq_of_le ha with hlt | heq
  · exact Or.inl (robpk_ratOfInt_pos hlt)
  · right; rw [← heq]; rfl

theorem robpk_ratDiv_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 < b) :
    le (0 : robpk_Rat) (robpk_ratDiv a b (Int.ne_of_gt hb)) := by
  unfold robpk_ratDiv
  simp only [hb, ↓reduceDIte]
  rcases Int.lt_or_eq_of_le ha with hlt | heq
  · left; rw [robpk_ratMk_zero, robpk_ratMk_lt_iff]; dsimp only; omega
  · right; rw [robpk_ratMk_zero]; apply Quotient.sound; change (0 : Int) * b = a * 1; omega

theorem robpk_ratOfInt_mul (a b : Int) :
    robpk_ratOfInt (a * b) = robpk_ratOfInt a * robpk_ratOfInt b := by
  rw [robpk_ratOfInt_eq_intCast, robpk_ratOfInt_eq_intCast, robpk_ratOfInt_eq_intCast, intCast_mul]

theorem robpk_ratOfInt_add (a b : Int) :
    robpk_ratOfInt (a + b) = robpk_ratOfInt a + robpk_ratOfInt b := by
  rw [robpk_ratOfInt_eq_intCast, robpk_ratOfInt_eq_intCast, robpk_ratOfInt_eq_intCast, intCast_add]

theorem robpk_ratInv_pos {q : robpk_Rat} (hq : (0 : robpk_Rat) < q) : (0 : robpk_Rat) < robpk_ratInv q := by
  rcases lt_trichotomy (0 : robpk_Rat) (robpk_ratInv q) with hpos | heq | hneg
  · exact hpos
  · exfalso
    have h1 := robpk_rat_mul_inv_cancel (ne_of_lt hq).symm
    rw [← heq, mul_zero] at h1
    exact ne_of_lt LinearOrderedCommRing.zero_lt_one h1
  · exfalso
    have hmul := mul_pos hq ((neg_pos_iff _).mpr hneg)
    rw [mul_neg, robpk_rat_mul_inv_cancel (ne_of_lt hq).symm] at hmul
    exact lt_irrefl (0 : robpk_Rat) (lt_trans LinearOrderedCommRing.zero_lt_one ((neg_pos_iff 1).mp hmul))

-- Polymorphic ordered-ring helpers over `cubeSum`

theorem robpk_cubeSum_nonneg {R : Type} [LinearOrderedCommRing R] :
    {n : Nat} → {F : (Fin n → Bool) → R} → (∀ x, le 0 (F x)) → le 0 (cubeSum F)
  | 0, _, h => h _
  | _ + 1, _, h => add_nonneg (robpk_cubeSum_nonneg (fun x => h (bsnoc x false)))
                              (robpk_cubeSum_nonneg (fun x => h (bsnoc x true)))

theorem robpk_cubeSum_mono {R : Type} [LinearOrderedCommRing R] {n : Nat}
    {F G : (Fin n → Bool) → R} (h : ∀ x, le (F x) (G x)) : le (cubeSum F) (cubeSum G) := by
  rw [le_iff_sub_nonneg]
  have hsub : cubeSum G - cubeSum F = cubeSum (fun x => G x - F x) := by
    rw [sub_eq_add_neg, ← cubeSum_neg, ← cubeSum_add]
    congr 1; funext x; exact (sub_eq_add_neg _ _).symm
  rw [hsub]
  exact robpk_cubeSum_nonneg (fun x => (le_iff_sub_nonneg _ _).mp (h x))

theorem robpk_cubeSum_const {R : Type} [CommRingOps R] :
    (n : Nat) → (c : R) → cubeSum (fun _ : Fin n → Bool => c) = intCast ((2 ^ n : Nat) : Int) * c
  | 0, c => by
      simp only [cubeSum, Nat.pow_zero]
      rw [intCast_ofNat, natCast_one, one_mul]
  | n + 1, c => by
      simp only [cubeSum, robpk_cubeSum_const n c, Nat.pow_succ, Int.natCast_mul, intCast_mul]
      have h2 : (intCast ((2 : Nat) : Int) : R) = 1 + 1 := by
        show natCast 2 = 1 + 1
        simp only [natCast, zero_add]
      rw [h2]; poly_ring_r

-- Constructive finite batch summation over `Fin B → (Fin n → Bool)`

/-- Append an element `y` at the last position of a length-`B` tuple `ys : Fin B → α`. -/
def robpk_vecSnoc {α : Type} {B : Nat} (ys : Fin B → α) (y : α) : Fin (B + 1) → α :=
  fun i => if h : i.val < B then ys ⟨i.val, h⟩ else y

theorem robpk_vecSnoc_castSucc {α : Type} {B : Nat} (ys : Fin B → α) (y : α) (j : Fin B) :
    robpk_vecSnoc ys y j.castSucc = ys j := by
  unfold robpk_vecSnoc; simp [j.isLt]

theorem robpk_vecSnoc_last {α : Type} {B : Nat} (ys : Fin B → α) (y : α) :
    robpk_vecSnoc ys y (Fin.last B) = y := by
  unfold robpk_vecSnoc; simp

/-- Constructive sum over all `2^(n * B)` batches `Fin B → (Fin n → Bool)` over any `CommRingOps R`. -/
def robpk_batchSum {R : Type} [CommRingOps R] {n : Nat} :
    {B : Nat} → ((Fin B → (Fin n → Bool)) → R) → R
  | 0, F => F (fun k => k.elim0)
  | _ + 1, F =>
      cubeSum (fun y : Fin n → Bool =>
        robpk_batchSum (fun ys => F (robpk_vecSnoc ys y)))

/-- Product weight `∏_{j=0}^{B-1} p(ys_j)` of a batch under a single-sample weight `p`. -/
def robpk_batchWeight {R : Type} [CommRingOps R] {n B : Nat}
    (p : (Fin n → Bool) → R) (ys : Fin B → (Fin n → Bool)) : R :=
  finProd (fun j => p (ys j))

theorem robpk_batchSum_add {R : Type} [CommRingOps R] {n : Nat} :
    {B : Nat} → (F G : (Fin B → (Fin n → Bool)) → R) →
    robpk_batchSum (fun ys => F ys + G ys) = robpk_batchSum F + robpk_batchSum G
  | 0, _, _ => rfl
  | _ + 1, F, G => by
      simp only [robpk_batchSum]
      have h : (fun y : Fin n → Bool => robpk_batchSum (fun ys => F (robpk_vecSnoc ys y) + G (robpk_vecSnoc ys y))) =
          (fun y => robpk_batchSum (fun ys => F (robpk_vecSnoc ys y)) +
                    robpk_batchSum (fun ys => G (robpk_vecSnoc ys y))) :=
        funext fun y => robpk_batchSum_add (fun ys => F (robpk_vecSnoc ys y)) (fun ys => G (robpk_vecSnoc ys y))
      rw [h, cubeSum_add]

theorem robpk_batchSum_mul_left {R : Type} [CommRingOps R] {n : Nat} :
    {B : Nat} → (c : R) → (F : (Fin B → (Fin n → Bool)) → R) →
    robpk_batchSum (fun ys => c * F ys) = c * robpk_batchSum F
  | 0, _, _ => rfl
  | _ + 1, c, F => by
      simp only [robpk_batchSum]
      have h : (fun y : Fin n → Bool => robpk_batchSum (fun ys => c * F (robpk_vecSnoc ys y))) =
          (fun y => c * robpk_batchSum (fun ys => F (robpk_vecSnoc ys y))) :=
        funext fun y => robpk_batchSum_mul_left c (fun ys => F (robpk_vecSnoc ys y))
      rw [h, cubeSum_mul_left]

theorem robpk_batchSum_neg {R : Type} [CommRingOps R] {n : Nat} :
    {B : Nat} → (F : (Fin B → (Fin n → Bool)) → R) →
    robpk_batchSum (fun ys => -F ys) = -robpk_batchSum F
  | 0, _ => rfl
  | _ + 1, F => by
      simp only [robpk_batchSum]
      have h : (fun y : Fin n → Bool => robpk_batchSum (fun ys => -F (robpk_vecSnoc ys y))) =
          (fun y => -robpk_batchSum (fun ys => F (robpk_vecSnoc ys y))) :=
        funext fun y => robpk_batchSum_neg (fun ys => F (robpk_vecSnoc ys y))
      rw [h, cubeSum_neg]

theorem robpk_batchSum_nonneg {R : Type} [LinearOrderedCommRing R] {n : Nat} :
    {B : Nat} → {F : (Fin B → (Fin n → Bool)) → R} →
    (∀ ys, le 0 (F ys)) → le 0 (robpk_batchSum F)
  | 0, _, h => h _
  | _ + 1, _, h => robpk_cubeSum_nonneg (fun y => robpk_batchSum_nonneg (fun ys => h (robpk_vecSnoc ys y)))

theorem robpk_batchSum_mono {R : Type} [LinearOrderedCommRing R] {n B : Nat}
    {F G : (Fin B → (Fin n → Bool)) → R} (h : ∀ ys, le (F ys) (G ys)) :
    le (robpk_batchSum F) (robpk_batchSum G) := by
  rw [le_iff_sub_nonneg]
  have hsub : robpk_batchSum G - robpk_batchSum F = robpk_batchSum (fun ys => G ys - F ys) := by
    rw [sub_eq_add_neg, ← robpk_batchSum_neg, ← robpk_batchSum_add]
    congr 1; funext ys; exact (sub_eq_add_neg _ _).symm
  rw [hsub]
  exact robpk_batchSum_nonneg (fun ys => (le_iff_sub_nonneg _ _).mp (h ys))

theorem robpk_batchSum_weight {R : Type} [CommRingOps R] {n : Nat}
    (p : (Fin n → Bool) → R) :
    (B : Nat) → robpk_batchSum (robpk_batchWeight p (B := B)) = npow (cubeSum p) B
  | 0 => rfl
  | B + 1 => by
      simp only [robpk_batchSum, robpk_batchWeight]
      have hstep : ∀ y : Fin n → Bool,
          robpk_batchSum (fun ys : Fin B → (Fin n → Bool) =>
            finProd (fun j : Fin (B + 1) => p (robpk_vecSnoc ys y j))) =
          p y * robpk_batchSum (robpk_batchWeight p (B := B)) := by
        intro y
        have hrew : (fun ys : Fin B → (Fin n → Bool) =>
            finProd (fun j : Fin (B + 1) => p (robpk_vecSnoc ys y j))) =
            (fun ys => p y * robpk_batchWeight p ys) := by
          funext ys
          simp only [finProd, robpk_vecSnoc_last, robpk_batchWeight]
          have hpre : (fun j : Fin B => p (robpk_vecSnoc ys y j.castSucc)) = (fun j => p (ys j)) :=
            funext fun j => by rw [robpk_vecSnoc_castSucc]
          rw [hpre, mul_comm]
        rw [hrew, robpk_batchSum_mul_left]
      simp only [hstep, robpk_batchSum_weight p B, cubeSum_mul_right]
      have hnp : npow (cubeSum p) (B + 1) = npow (cubeSum p) B * cubeSum p := rfl
      rw [hnp, mul_comm]

theorem robpk_batchWeight_const_one {R : Type} [CommRingOps R] {n : Nat} :
    (B : Nat) → (ys : Fin B → (Fin n → Bool)) →
    robpk_batchWeight (fun _ => (1 : R)) ys = 1
  | 0, _ => rfl
  | B + 1, ys => by
      unfold robpk_batchWeight; simp only [finProd]
      change robpk_batchWeight (fun _ => (1 : R)) (fun j : Fin B => ys j.castSucc) * 1 = 1
      rw [robpk_batchWeight_const_one B (fun j => ys j.castSucc), mul_one]

theorem robpk_batchSum_const_one (n B : Nat) :
    robpk_batchSum (R := Int) (n := n) (B := B) (fun _ => (1 : Int)) = ((2 ^ (n * B) : Nat) : Int) := by
  have h1 : (fun _ : Fin B → (Fin n → Bool) => (1 : Int)) = robpk_batchWeight (fun _ => (1 : Int)) :=
    funext fun ys => (robpk_batchWeight_const_one (R := Int) B ys).symm
  rw [h1, robpk_batchSum_weight, robpk_cubeSum_const n (1 : Int), mul_one, robpk_intCast_int_eq]
  have hpow : ∀ k : Nat, npow (((2 ^ n : Nat) : Int)) k = ((2 ^ (n * k) : Nat) : Int) := by
    intro k; induction k with
    | zero => rw [Nat.mul_zero]; rfl
    | succ k ih =>
        change npow (((2 ^ n : Nat) : Int)) k * ((2 ^ n : Nat) : Int) = _
        rw [ih, Nat.mul_succ, Nat.pow_add, Int.natCast_mul]
  exact hpow B

/-- Exact polymorphic i.i.d. centered batch-sum second-moment law over any `CommRingOps R`.
    For any single-sample weight `p` with total mass `S_p = cubeSum p` and any centered
    observable `D` (`cubeSum (p * D) = 0`),
    `S_p * ∑_{ys} (∏_j p(ys_j)) * (∑_j D(ys_j))^2 = B * S_p^B * ∑_y p(y) D(y)^2`. -/
theorem robpk_iid_centered_batch_sq {R : Type} [CommRingOps R] {n : Nat}
    (p D : (Fin n → Bool) → R) (hmean : cubeSum (fun y => p y * D y) = 0) :
    (B : Nat) →
    cubeSum p *
      robpk_batchSum (fun ys : Fin B → (Fin n → Bool) =>
        robpk_batchWeight p ys * (finSum (fun j => D (ys j)) * finSum (fun j => D (ys j)))) =
      intCast (B : Int) * npow (cubeSum p) B * cubeSum (fun y => p y * (D y * D y))
  | 0 => by
      simp only [robpk_batchSum, finSum, mul_zero]
      rw [intCast_ofNat, natCast_zero, zero_mul, zero_mul]
  | B + 1 => by
      simp only [robpk_batchSum]
      have hinner : ∀ y : Fin n → Bool,
          robpk_batchSum (fun ys : Fin B → (Fin n → Bool) =>
            robpk_batchWeight p (robpk_vecSnoc ys y) *
              (finSum (fun j : Fin (B + 1) => D (robpk_vecSnoc ys y j)) *
               finSum (fun j : Fin (B + 1) => D (robpk_vecSnoc ys y j)))) =
          p y * robpk_batchSum (fun ys : Fin B → (Fin n → Bool) => robpk_batchWeight p ys *
                  (finSum (fun j : Fin B => D (ys j)) * finSum (fun j : Fin B => D (ys j)))) +
          (p y * D y) * robpk_batchSum (fun ys : Fin B → (Fin n → Bool) => robpk_batchWeight p ys *
                  ((1 + 1) * finSum (fun j : Fin B => D (ys j)))) +
          (p y * (D y * D y)) * robpk_batchSum (robpk_batchWeight p (B := B)) := by
        intro y
        have hrew : (fun ys : Fin B → (Fin n → Bool) =>
            robpk_batchWeight p (robpk_vecSnoc ys y) *
              (finSum (fun j : Fin (B + 1) => D (robpk_vecSnoc ys y j)) *
               finSum (fun j : Fin (B + 1) => D (robpk_vecSnoc ys y j)))) =
            (fun ys =>
              (p y * (robpk_batchWeight p ys * (finSum (fun j => D (ys j)) * finSum (fun j => D (ys j)))) +
               (p y * D y) * (robpk_batchWeight p ys * ((1 + 1) * finSum (fun j => D (ys j))))) +
              (p y * (D y * D y)) * robpk_batchWeight p ys) := by
          funext ys
          have hw : robpk_batchWeight p (robpk_vecSnoc ys y) = p y * robpk_batchWeight p ys := by
            unfold robpk_batchWeight; simp only [finProd, robpk_vecSnoc_last]
            have hpre : (fun j : Fin B => p (robpk_vecSnoc ys y j.castSucc)) = (fun j => p (ys j)) :=
              funext fun j => by rw [robpk_vecSnoc_castSucc]
            rw [hpre, mul_comm]
          have hs : finSum (fun j : Fin (B + 1) => D (robpk_vecSnoc ys y j)) =
              finSum (fun j : Fin B => D (ys j)) + D y := by
            simp only [finSum, robpk_vecSnoc_last]
            have hpre : (fun j : Fin B => D (robpk_vecSnoc ys y j.castSucc)) = (fun j => D (ys j)) :=
              funext fun j => by rw [robpk_vecSnoc_castSucc]
            rw [hpre]
          rw [hw, hs]; poly_ring_r
        rw [hrew, robpk_batchSum_add, robpk_batchSum_add,
            robpk_batchSum_mul_left, robpk_batchSum_mul_left, robpk_batchSum_mul_left]
      simp only [hinner, cubeSum_add, cubeSum_mul_right, hmean, zero_mul, add_zero,
                 robpk_batchSum_weight]
      have hih := robpk_iid_centered_batch_sq p D hmean B
      have hnp : npow (cubeSum p) (B + 1) = npow (cubeSum p) B * cubeSum p := rfl
      have hB : (intCast ((B + 1 : Nat) : Int) : R) = intCast (B : Int) + 1 := by
        show natCast (B + 1) = natCast B + 1; rfl
      rw [left_distrib, ← mul_assoc, mul_comm (cubeSum p) (cubeSum p), mul_assoc, hih, hnp, hB]
      poly_ring_r

-- ============================================================================
-- Section 2: Pillar 1 -- Exact O(n w^2) Permuted ROBP Walsh Transfer Matrix
-- ============================================================================

/-- Permuted Boolean evaluation of `P : ROBP n w` reading input bit `σ t` at layer `t`. -/
def robpk_permEval {n w : Nat} (P : ROBP n w) (σ : Fin n → Fin n) (x : Fin n → Bool) : Bool :=
  P.eval (fun t => x (σ t))

/-- Single-layer integer Walsh transfer matrix `M_i(b) = A^{(i)}_0 + (-1)^b A^{(i)}_1`. -/
def robpk_walshLayerMatBit {n w : Nat} (P : ROBP n w) (i : Fin n) (b : Bool) : Mat w w Int :=
  matAdd (P.transMat i false) (matScale (bsign b) (P.transMat i true))

/-- Layer-`i` integer Walsh transfer matrix of `P : ROBP n w` at frequency `α : Fin n → Bool`. -/
def robpk_walshLayerMat {n w : Nat} (P : ROBP n w) (α : Fin n → Bool) (i : Fin n) : Mat w w Int :=
  robpk_walshLayerMatBit P i (α i)

/-- Exact `n`-step `w × w` integer Walsh transfer-matrix product `∏_{i=0}^{n-1} M_i(α_i)`. -/
def robpk_walshTransferProd :
    {n w : Nat} → ROBP n w → (Fin n → Bool) → Mat w w Int
  | 0, w, _, _ => matId w
  | _ + 1, _, P, α =>
      matMul (robpk_walshTransferProd P.dropLast (fun j => α j.castSucc))
             (robpk_walshLayerMat P α (Fin.last _))

/-- Weight function `wt(i, b) = (-1)^{b ∧ α_i}` encoding the Walsh character `(-1)^{x · α}`. -/
def robpk_walshWeight {n : Nat} (α : Fin n → Bool) (i : Fin n) (b : Bool) : Int :=
  if b then bsign (α i) else 1

theorem robpk_walshLayerMat_eq_weightedLayerMat {n w : Nat}
    (P : ROBP n w) (α : Fin n → Bool) (i : Fin n) :
    robpk_walshLayerMat P α i = robpWeightedLayerMat (R := Int) P (robpk_walshWeight α) i := by
  funext s t
  unfold robpk_walshLayerMat robpk_walshLayerMatBit robpWeightedLayerMat robpk_walshWeight
  unfold matAdd matScale
  simp only [Bool.false_eq_true, ↓reduceIte, Int.one_mul]

theorem robpk_walshTransferProd_eq_weightedProd :
    {n w : Nat} → (P : ROBP n w) → (α : Fin n → Bool) →
    robpk_walshTransferProd P α = robpWeightedProd (R := Int) P (robpk_walshWeight α)
  | 0, _, _, _ => rfl
  | n + 1, _, P, α => by
      simp only [robpk_walshTransferProd, robpWeightedProd]
      have hwt : (fun j : Fin n => robpk_walshWeight α j.castSucc) =
          robpk_walshWeight (fun j : Fin n => α j.castSucc) := rfl
      rw [hwt, robpk_walshTransferProd_eq_weightedProd P.dropLast (fun j => α j.castSucc),
          robpk_walshLayerMat_eq_weightedLayerMat]

private theorem robpk_finProd_walshWeight :
    {n : Nat} → (x α : Fin n → Bool) →
    finProd (fun i : Fin n => robpk_walshWeight α i (x i)) = bsign (bitVecDot x α)
  | 0, _, _ => rfl
  | n + 1, x, α => by
      simp only [finProd, bitVecDot, finXor, bsign_xor]
      have hpre : (fun i : Fin n => robpk_walshWeight α i.castSucc (x i.castSucc)) =
          (fun i : Fin n => robpk_walshWeight (fun j => α j.castSucc) i (x i.castSucc)) := rfl
      rw [hpre, robpk_finProd_walshWeight (fun j => x j.castSucc) (fun j => α j.castSucc)]
      congr 1
      unfold robpk_walshWeight
      cases x (Fin.last n) <;> cases α (Fin.last n) <;> rfl

/-- Exact `O(n w^2)` unpermuted ROBP Walsh transfer-matrix theorem:
    `boolWalshInt P.eval α = ∑_t (∏_i M_i(α_i))_{start, t} * (-1)^{accept(t)}`. -/
theorem robpk_walsh_eq_transfer_prod {n w : Nat} (P : ROBP n w) (α : Fin n → Bool) :
    boolWalshInt P.eval α =
      finSum (fun t : Fin w => robpk_walshTransferProd P α P.start t * bsign (P.accept t)) := by
  rw [robpk_walshTransferProd_eq_weightedProd]
  have hphase : ∀ b : Bool, bsign b = (phaseR b : Int) := fun b => by cases b <;> rfl
  have h1 : finSum (fun t : Fin w =>
      robpWeightedProd (R := Int) P (robpk_walshWeight α) P.start t * bsign (P.accept t)) =
      finSum (fun t : Fin w =>
      robpWeightedProd (R := Int) P (robpk_walshWeight α) P.start t * (phaseR (P.accept t) : Int)) := by
    apply finSum_congr; intro t; rw [hphase]
  rw [h1, ← robpWeightedSum_eq_prod (R := Int) P (robpk_walshWeight α)]
  unfold boolWalshInt
  congr 1; funext x
  rw [bsign_xor, hphase (P.eval x), robpk_finProd_walshWeight]

/-- Exact `O(n w^2)` permuted ROBP Walsh transfer-matrix theorem (`robpk_permuted_walsh_eq_transfer_prod`):
    for any `P : ROBP n w`, any wire bijection `(σ, σ_inv)` on `Fin n`, and any `y : Fin n → Bool`,
    the integer Walsh coefficient `boolWalshInt (fun x => P.eval (fun t => x (σ t))) y` equals
    the native-order `n`-step `w × w` transfer-matrix product evaluated at `t ↦ y (σ t)`. -/
theorem robpk_permuted_walsh_eq_transfer_prod {n w : Nat}
    (P : ROBP n w) (σ σ_inv : Fin n → Fin n)
    (hL : ∀ i, σ_inv (σ i) = i) (hR : ∀ i, σ (σ_inv i) = i)
    (y : Fin n → Bool) :
    boolWalshInt (robpk_permEval P σ) y =
      finSum (fun t : Fin w =>
        robpk_walshTransferProd P (fun i => y (σ i)) P.start t * bsign (P.accept t)) := by
  have hperm : boolWalshInt (robpk_permEval P σ) y = boolWalshInt P.eval (fun i => y (σ i)) := by
    unfold boolWalshInt robpk_permEval
    let act : (Fin n → Bool) → (Fin n → Bool) := fun x i => x (σ i)
    let inv : (Fin n → Bool) → (Fin n → Bool) := fun x i => x (σ_inv i)
    have hactL : ∀ x, inv (act x) = x := fun x => funext fun i => by dsimp [act, inv]; rw [hR i]
    have hactR : ∀ x, act (inv x) = x := fun x => funext fun i => by dsimp [act, inv]; rw [hL i]
    rw [← cubeSum_bijection inv act hactR hactL]
    congr 1; funext x
    have hx : (fun t => inv x (σ t)) = x := hactR x
    have hdot : bitVecDot (inv x) y = bitVecDot x (act y) := by
      have h := bitVecDot_perm σ σ_inv hL hR (inv x) y
      rw [hx] at h; exact h.symm
    rw [hx, hdot]
  rw [hperm, robpk_walsh_eq_transfer_prod]

/-- Helper: `intAbs` satisfies the triangle inequality. -/
theorem robpk_intAbs_add_le (a b : Int) : intAbs (a + b) ≤ intAbs a + intAbs b := by
  unfold intAbs; omega

/-- Helper: `intAbs` is multiplicative. -/
theorem robpk_intAbs_mul (a b : Int) : intAbs (a * b) = intAbs a * intAbs b := by
  unfold intAbs
  rw [Int.natAbs_mul, Int.natCast_mul]

private theorem robpk_finSum_intAbs_le :
    {m : Nat} → (f : Fin m → Int) → intAbs (finSum f) ≤ finSum (fun i => intAbs (f i))
  | 0, _ => Int.le_refl 0
  | m + 1, f => by
      simp only [finSum]
      have htri := robpk_intAbs_add_le (finSum (fun i : Fin m => f i.castSucc)) (f (Fin.last m))
      have hih := robpk_finSum_intAbs_le (fun i : Fin m => f i.castSucc)
      exact Int.le_trans htri (Int.add_le_add_right hih _)

private theorem robpk_finSum_le_of_pointwise :
    {m : Nat} → {f g : Fin m → Int} → (∀ i, f i ≤ g i) → finSum f ≤ finSum g
  | 0, _, _, _ => Int.le_refl 0
  | m + 1, _, _, h => by
      simp only [finSum]
      have h1 := robpk_finSum_le_of_pointwise (fun i : Fin m => h i.castSucc)
      have h2 := h (Fin.last m)
      omega

/-- Row-L1 bound on `robpk_walshTransferProd`: every row sums in absolute value to at most `2^n`,
    certifying that every intermediate entry fits in signed `(n + 2)`-bit arithmetic. -/
theorem robpk_walshTransferProd_row_l1_le :
    {n w : Nat} → (P : ROBP n w) → (α : Fin n → Bool) → (s : Fin w) →
    finSum (fun t : Fin w => intAbs (robpk_walshTransferProd P α s t)) ≤ ((2 ^ n : Nat) : Int)
  | 0, w, _, _, s => by
      simp only [robpk_walshTransferProd, matId, Nat.pow_zero]
      rw [finSum_eq_single s (fun t ht => by
        have hne : s ≠ t := fun h => ht h.symm
        rw [ite_eq_right hne]; rfl)]
      rw [ite_eq_left rfl]
      exact Int.le_refl 1
  | n + 1, w, P, α, s => by
      have hstep : ∀ t : Fin w,
          intAbs (robpk_walshTransferProd P α s t) ≤
            finSum (fun m : Fin w =>
              intAbs (robpk_walshTransferProd P.dropLast (fun j => α j.castSucc) s m) *
              intAbs (robpk_walshLayerMat P α (Fin.last n) m t)) := by
        intro t
        simp only [robpk_walshTransferProd, matMul]
        have htri := robpk_finSum_intAbs_le (fun m : Fin w =>
          robpk_walshTransferProd P.dropLast (fun j => α j.castSucc) s m *
          robpk_walshLayerMat P α (Fin.last n) m t)
        have hrew : (fun m : Fin w =>
            intAbs (robpk_walshTransferProd P.dropLast (fun j => α j.castSucc) s m *
              robpk_walshLayerMat P α (Fin.last n) m t)) =
            (fun m : Fin w =>
              intAbs (robpk_walshTransferProd P.dropLast (fun j => α j.castSucc) s m) *
              intAbs (robpk_walshLayerMat P α (Fin.last n) m t)) :=
          funext fun m => robpk_intAbs_mul _ _
        rw [hrew] at htri
        exact htri
      have hsum1 := robpk_finSum_le_of_pointwise hstep
      rw [finSum_comm] at hsum1
      have hrow_layer : ∀ m : Fin w,
          finSum (fun t : Fin w => intAbs (robpk_walshLayerMat P α (Fin.last n) m t)) ≤ 2 := by
        intro m
        have hpt : ∀ t : Fin w,
            intAbs (robpk_walshLayerMat P α (Fin.last n) m t) ≤
              (if P.step (Fin.last n) false m = t then (1 : Int) else 0) +
              (if P.step (Fin.last n) true m = t then (1 : Int) else 0) := by
          intro t
          unfold robpk_walshLayerMat robpk_walshLayerMatBit matAdd matScale ROBP.transMat
          have htri := robpk_intAbs_add_le
            (if P.step (Fin.last n) false m = t then (1 : Int) else 0)
            (bsign (α (Fin.last n)) * (if P.step (Fin.last n) true m = t then (1 : Int) else 0))
          have ha1 : intAbs (if P.step (Fin.last n) false m = t then (1 : Int) else 0) =
              if P.step (Fin.last n) false m = t then (1 : Int) else 0 := by
            by_cases h : P.step (Fin.last n) false m = t
            · rw [ite_eq_left h]; rfl
            · rw [ite_eq_right h]; rfl
          have ha2 : intAbs (bsign (α (Fin.last n)) * (if P.step (Fin.last n) true m = t then (1 : Int) else 0)) =
              if P.step (Fin.last n) true m = t then (1 : Int) else 0 := by
            rw [robpk_intAbs_mul]
            have hbs : intAbs (bsign (α (Fin.last n))) = 1 := by cases α (Fin.last n) <;> rfl
            rw [hbs, Int.one_mul]
            by_cases h : P.step (Fin.last n) true m = t
            · rw [ite_eq_left h]; rfl
            · rw [ite_eq_right h]; rfl
          rw [ha1, ha2] at htri; exact htri
        have hs := robpk_finSum_le_of_pointwise hpt
        rw [finSum_add] at hs
        have hs0 : finSum (fun t : Fin w => if P.step (Fin.last n) false m = t then (1 : Int) else 0) = 1 := by
          rw [finSum_eq_single (P.step (Fin.last n) false m) (fun t ht => by
            have hne : P.step (Fin.last n) false m ≠ t := fun h => ht h.symm
            simp [hne])]
          simp
        have hs1 : finSum (fun t : Fin w => if P.step (Fin.last n) true m = t then (1 : Int) else 0) = 1 := by
          rw [finSum_eq_single (P.step (Fin.last n) true m) (fun t ht => by
            have hne : P.step (Fin.last n) true m ≠ t := fun h => ht h.symm
            simp [hne])]
          simp
        rw [hs0, hs1] at hs; exact hs
      have hsum2 : finSum (fun m : Fin w =>
          finSum (fun t : Fin w =>
            intAbs (robpk_walshTransferProd P.dropLast (fun j => α j.castSucc) s m) *
            intAbs (robpk_walshLayerMat P α (Fin.last n) m t))) ≤
          2 * finSum (fun m : Fin w =>
            intAbs (robpk_walshTransferProd P.dropLast (fun j => α j.castSucc) s m)) := by
        rw [← finSum_mul_left]
        apply robpk_finSum_le_of_pointwise; intro m
        rw [finSum_mul_left, Int.mul_comm 2]
        have hann : 0 ≤ intAbs (robpk_walshTransferProd P.dropLast (fun j => α j.castSucc) s m) :=
          Int.natCast_nonneg _
        exact Int.mul_le_mul_of_nonneg_left (hrow_layer m) hann
      have hih := robpk_walshTransferProd_row_l1_le P.dropLast (fun j => α j.castSucc) s
      have h2pow : ((2 ^ (n + 1) : Nat) : Int) = 2 * ((2 ^ n : Nat) : Int) := by
        rw [Nat.pow_succ, Int.natCast_mul]; exact Int.mul_comm _ _
      rw [h2pow]
      omega

theorem robpk_walshTransferProd_entry_abs_le {n w : Nat}
    (P : ROBP n w) (α : Fin n → Bool) (s t : Fin w) :
    intAbs (robpk_walshTransferProd P α s t) ≤ ((2 ^ n : Nat) : Int) := by
  have hrow := robpk_walshTransferProd_row_l1_le P α s
  have hle : intAbs (robpk_walshTransferProd P α s t) ≤
      finSum (fun k : Fin w => intAbs (robpk_walshTransferProd P α s k)) := by
    have hpt : ∀ k : Fin w,
        (if k = t then intAbs (robpk_walshTransferProd P α s t) else 0) ≤
          intAbs (robpk_walshTransferProd P α s k) := by
      intro k; by_cases hk : k = t
      · subst hk; rw [ite_eq_left rfl]; exact Int.le_refl _
      · rw [ite_eq_right hk]; exact Int.natCast_nonneg _
    have hs := robpk_finSum_le_of_pointwise hpt
    rw [finSum_single] at hs
    exact hs
  omega

-- ============================================================================
-- Section 3: Pillar 2 -- 2-Forrelation Uniform-y Estimator and Parseval Collapse
-- ============================================================================

/-- Unnormalized integer uniform-`y` `2`-Forrelation estimator `X_int(y) = W(f, y) * (-1)^{g(y)}`. -/
def robpk_2forrEstimatorInt {n : Nat} (f g : (Fin n → Bool) → Bool) (y : Fin n → Bool) : Int :=
  boolWalshInt f y * bsign (g y)

/-- Exact first moment of the uniform-`y` `2`-Forrelation estimator:
    `cubeSum X_int = ∑_{x, y} (-1)^{f(x) ⊕ x · y ⊕ g(y)}` and
    `(1/√2)^{3n} * cubeSum X_int = twoForrAmplitude f g`. -/
theorem robpk_2forr_estimator_expectation {n : Nat} (f g : (Fin n → Bool) → Bool) :
    cubeSum (robpk_2forrEstimatorInt f g) = phaseSum (forrelationPhase f g) ∧
    npow invSqrt2Q (3 * n) * intCast (cubeSum (robpk_2forrEstimatorInt f g)) = twoForrAmplitude f g := by
  have h1 : cubeSum (robpk_2forrEstimatorInt f g) = phaseSum (forrelationPhase f g) :=
    (forrelation_eq_walsh_dot f g).symm
  refine ⟨h1, ?_⟩
  unfold twoForrAmplitude; rw [h1]

/-- Exact unit second moment of the uniform-`y` `2`-Forrelation estimator (Parseval collapse):
    `cubeSum (fun y => X_int y * X_int y) = 2^{2n}`, hence
    `E_{y ~ Unif}[(2^{-n/2} X_int(y))^2] = 1` identically for all `f` and `g`. -/
theorem robpk_2forr_estimator_second_moment_eq_one {n : Nat} (f g : (Fin n → Bool) → Bool) :
    cubeSum (fun y => robpk_2forrEstimatorInt f g y * robpk_2forrEstimatorInt f g y) =
      (2 ^ (2 * n) : Int) ∧
    npow halfQ (2 * n) *
      intCast (cubeSum (fun y => robpk_2forrEstimatorInt f g y * robpk_2forrEstimatorInt f g y)) =
      (1 : DyadicQ) := by
  have hsq : ∀ y : Fin n → Bool,
      robpk_2forrEstimatorInt f g y * robpk_2forrEstimatorInt f g y =
        boolWalshInt f y * boolWalshInt f y := by
    intro y
    unfold robpk_2forrEstimatorInt
    have hbg : bsign (g y) * bsign (g y) = 1 := by cases g y <;> rfl
    calc boolWalshInt f y * bsign (g y) * (boolWalshInt f y * bsign (g y))
        = (boolWalshInt f y * boolWalshInt f y) * (bsign (g y) * bsign (g y)) := by poly_ring_r
      _ = boolWalshInt f y * boolWalshInt f y := by rw [hbg, Int.mul_one]
  have h1 : cubeSum (fun y => robpk_2forrEstimatorInt f g y * robpk_2forrEstimatorInt f g y) =
      (2 ^ (2 * n) : Int) := by
    simp only [hsq]
    exact walsh_parseval_int f
  refine ⟨h1, ?_⟩
  rw [h1]
  have h2pow_half : ∀ r : Nat, npow halfQ r * (intCast ((2 ^ r : Nat) : Int) : DyadicQ) = 1 := by
    intro r; induction r with
    | zero => change (1 : DyadicQ) * intCast 1 = 1; rw [intCast_one, one_mul]
    | succ k ih =>
        rw [Nat.pow_succ, Int.natCast_mul, intCast_mul]
        have hnp : npow halfQ (k + 1) = npow halfQ k * halfQ := rfl
        have h2h : halfQ * (intCast ((2 : Nat) : Int) : DyadicQ) = 1 := by
          show DyadicQ.mk Dyadic.half * DyadicQ.mk (Dyadic.ofInt 2) = 1
          rw [← DyadicQ.mk_mul, ← DyadicQ.mk_one]; exact Quotient.sound (by decide)
        rw [hnp]
        calc npow halfQ k * halfQ * (intCast ((2 ^ k : Nat) : Int) * intCast ((2 : Nat) : Int))
            = (npow halfQ k * intCast ((2 ^ k : Nat) : Int)) *
              (halfQ * intCast ((2 : Nat) : Int)) := by poly_ring_r
          _ = 1 := by rw [ih, h2h, one_mul]
  have hcast : ((2 ^ (2 * n) : Int) : Int) = ((2 ^ (2 * n) : Nat) : Int) := by norm_cast
  rw [hcast]
  exact h2pow_half (2 * n)

/-- Exact integer variance identity for `D(y) = 2^n * X_int(y) - S(f, g)`:
    `∑_y D(y)^2 = 2^n * (2^{3n} - S^2) ≤ 2^{4n}`. -/
theorem robpk_2forr_estimator_variance_int {n : Nat} (f g : (Fin n → Bool) → Bool) :
    let S := phaseSum (forrelationPhase f g)
    let D := fun y : Fin n → Bool => ((2 ^ n : Nat) : Int) * robpk_2forrEstimatorInt f g y - S
    cubeSum D = 0 ∧
    cubeSum (fun y => D y * D y) = ((2 ^ n : Nat) : Int) * (((2 ^ (3 * n) : Nat) : Int) - S * S) ∧
    cubeSum (fun y => D y * D y) ≤ ((2 ^ (4 * n) : Nat) : Int) := by
  intro S D
  have hX := (robpk_2forr_estimator_expectation f g).1
  have hX2 := (robpk_2forr_estimator_second_moment_eq_one f g).1
  have hconst : ∀ c : Int, cubeSum (fun _ : Fin n → Bool => c) = ((2 ^ n : Nat) : Int) * c := by
    intro c
    have hc := robpk_cubeSum_const (R := Int) n c
    rwa [robpk_intCast_int_eq] at hc
  have hmean : cubeSum D = 0 := by
    dsimp only [D]
    have hsub : (fun y : Fin n → Bool => ((2 ^ n : Nat) : Int) * robpk_2forrEstimatorInt f g y - S) =
        (fun y => ((2 ^ n : Nat) : Int) * robpk_2forrEstimatorInt f g y + (-S)) :=
      funext fun y => sub_eq_add_neg _ _
    rw [hsub, cubeSum_add, cubeSum_mul_left, hconst (-S), hX]
    dsimp only [S]; poly_ring_r
  have hsq_eq : cubeSum (fun y => D y * D y) =
      ((2 ^ n : Nat) : Int) * (((2 ^ (3 * n) : Nat) : Int) - S * S) := by
    have hexp : (fun y : Fin n → Bool => D y * D y) =
        (fun y =>
          (((2 ^ n : Nat) : Int) * ((2 ^ n : Nat) : Int)) *
            (robpk_2forrEstimatorInt f g y * robpk_2forrEstimatorInt f g y) +
          (-2 * ((2 ^ n : Nat) : Int) * S) * robpk_2forrEstimatorInt f g y +
          S * S) := by
      funext y; dsimp only [D]; poly_ring_r
    rw [hexp, cubeSum_add, cubeSum_add, cubeSum_mul_left, cubeSum_mul_left, hX2, hX, hconst (S * S)]
    have hpow2 : (2 ^ (2 * n) : Int) = ((2 ^ (2 * n) : Nat) : Int) := by norm_cast
    have hpow3 : ((2 ^ n : Nat) : Int) * ((2 ^ (2 * n) : Nat) : Int) = ((2 ^ (3 * n) : Nat) : Int) := by
      rw [← Int.natCast_mul, ← Nat.pow_add]; congr 1; congr 1; omega
    rw [hpow2]
    calc ((2 ^ n : Nat) : Int) * ((2 ^ n : Nat) : Int) * ((2 ^ (2 * n) : Nat) : Int) +
         (-2 * ((2 ^ n : Nat) : Int) * S) * S + ((2 ^ n : Nat) : Int) * (S * S)
        = ((2 ^ n : Nat) : Int) * (((2 ^ n : Nat) : Int) * ((2 ^ (2 * n) : Nat) : Int) - S * S) := by poly_ring_r
      _ = ((2 ^ n : Nat) : Int) * (((2 ^ (3 * n) : Nat) : Int) - S * S) := by rw [hpow3]
  refine ⟨hmean, hsq_eq, ?_⟩
  rw [hsq_eq]
  have hpow4 : ((2 ^ n : Nat) : Int) * ((2 ^ (3 * n) : Nat) : Int) = ((2 ^ (4 * n) : Nat) : Int) := by
    rw [← Int.natCast_mul, ← Nat.pow_add]; congr 1; congr 1; omega
  have hS2 : 0 ≤ S * S := robpk_int_mul_self_nonneg S
  have h2n : (0 : Int) ≤ ((2 ^ n : Nat) : Int) := Int.natCast_nonneg _
  have hle : ((2 ^ n : Nat) : Int) * (((2 ^ (3 * n) : Nat) : Int) - S * S) ≤
      ((2 ^ n : Nat) : Int) * ((2 ^ (3 * n) : Nat) : Int) :=
    Int.mul_le_mul_of_nonneg_left (by omega) h2n
  omega

/-- Predicate marking a `B`-sample batch whose empirical mean deviates from `Phi(f, g)` by at
    least `ε_num / ε_den`, written in exact squared integer arithmetic without square roots. -/
def robpk_2forrBadBatch {n B : Nat} (f g : (Fin n → Bool) → Bool)
    (ε_num ε_den : Int) (ys : Fin B → (Fin n → Bool)) : Prop :=
  let S := phaseSum (forrelationPhase f g)
  let sumD := finSum (fun j : Fin B => ((2 ^ n : Nat) : Int) * robpk_2forrEstimatorInt f g (ys j) - S)
  ((B : Int) * (B : Int)) * (ε_num * ε_num) * ((2 ^ (3 * n) : Nat) : Int) ≤
    (ε_den * ε_den) * (sumD * sumD)

instance {n B : Nat} (f g : (Fin n → Bool) → Bool) (ε_num ε_den : Int)
    (ys : Fin B → (Fin n → Bool)) : Decidable (robpk_2forrBadBatch f g ε_num ε_den ys) :=
  inferInstanceAs (Decidable (_ ≤ _))

/-- Exact `DyadicQ` alignment of `robpk_2forrBadBatch`: clearing `B * ε_den`, `robpk_2forrBadBatch`
    is equivalent to `(ε_num * B)^2 ≤ (ε_den * (∑_j 2^{-n/2} X_int(y_j) - B * Φ(f, g)))^2`. -/
theorem robpk_2forrBadBatch_iff_dyadic {n B : Nat} (f g : (Fin n → Bool) → Bool)
    (ε_num ε_den : Int) (ys : Fin B → (Fin n → Bool)) :
    robpk_2forrBadBatch f g ε_num ε_den ys ↔
      le ((intCast (B : Int) : DyadicQ) * intCast ε_num * ((intCast (B : Int) : DyadicQ) * intCast ε_num))
         ((intCast ε_den : DyadicQ) *
            (finSum (fun j : Fin B => npow invSqrt2Q n * intCast (robpk_2forrEstimatorInt f g (ys j))) -
             intCast (B : Int) * twoForrAmplitude f g) *
          ((intCast ε_den : DyadicQ) *
            (finSum (fun j : Fin B => npow invSqrt2Q n * intCast (robpk_2forrEstimatorInt f g (ys j))) -
             intCast (B : Int) * twoForrAmplitude f g))) := by
  let S := phaseSum (forrelationPhase f g)
  let sumD := finSum (fun j : Fin B => ((2 ^ n : Nat) : Int) * robpk_2forrEstimatorInt f g (ys j) - S)
  have h2pow_half : ∀ r : Nat, (intCast ((2 ^ r : Nat) : Int) : DyadicQ) * npow halfQ r = 1 := by
    intro r; induction r with
    | zero => change (intCast 1 : DyadicQ) * 1 = 1; rw [intCast_one, one_mul]
    | succ k ih =>
        rw [Nat.pow_succ, Int.natCast_mul, intCast_mul]
        have hnp : npow halfQ (k + 1) = npow halfQ k * halfQ := rfl
        have h2h : (intCast ((2 : Nat) : Int) : DyadicQ) * halfQ = 1 := by
          show DyadicQ.mk (Dyadic.ofInt 2) * DyadicQ.mk Dyadic.half = 1
          rw [← DyadicQ.mk_mul, ← DyadicQ.mk_one]; exact Quotient.sound (by decide)
        rw [hnp]
        calc (intCast ((2 ^ k : Nat) : Int) : DyadicQ) * intCast ((2 : Nat) : Int) * (npow halfQ k * halfQ)
            = ((intCast ((2 ^ k : Nat) : Int) : DyadicQ) * npow halfQ k) *
              ((intCast ((2 : Nat) : Int) : DyadicQ) * halfQ) := by poly_ring_r
          _ = 1 := by rw [ih, h2h, one_mul]
  have hhalf_pos : ∀ r : Nat, (0 : DyadicQ) < npow halfQ r := by
    have hp1 : (0 : DyadicQ) < halfQ := by
      have h2h : (intCast ((2 : Nat) : Int) : DyadicQ) * halfQ = 1 := by
        show DyadicQ.mk (Dyadic.ofInt 2) * DyadicQ.mk Dyadic.half = 1
        rw [← DyadicQ.mk_mul, ← DyadicQ.mk_one]; exact Quotient.sound (by decide)
      have h2p : (0 : DyadicQ) < intCast ((2 : Nat) : Int) := natCast_pos (by decide)
      rcases lt_trichotomy (0 : DyadicQ) halfQ with hlt | heq | hgt
      · exact hlt
      · exfalso; rw [← heq, mul_zero] at h2h
        exact ne_of_lt LinearOrderedCommRing.zero_lt_one h2h
      · exfalso
        have hp := mul_pos h2p ((neg_pos_iff halfQ).mpr hgt)
        have hn1 : (intCast ((2 : Nat) : Int) : DyadicQ) * (-halfQ) = -1 := by
          rw [mul_neg, h2h]
        rw [hn1] at hp
        exact lt_irrefl (0 : DyadicQ) (lt_trans LinearOrderedCommRing.zero_lt_one ((neg_pos_iff 1).mp hp))
    intro r; induction r with
    | zero => exact LinearOrderedCommRing.zero_lt_one
    | succ k ih => exact mul_pos ih hp1
  have hdiff :
      finSum (fun j : Fin B => npow invSqrt2Q n * intCast (robpk_2forrEstimatorInt f g (ys j))) -
        intCast (B : Int) * twoForrAmplitude f g =
      npow invSqrt2Q (3 * n) * intCast sumD := by
    have hsumD_cast : (intCast sumD : DyadicQ) =
        finSum (fun j : Fin B =>
          intCast ((2 ^ n : Nat) : Int) * intCast (robpk_2forrEstimatorInt f g (ys j)) - intCast S) := by
      dsimp only [sumD]
      rw [finSum_intCast]
      apply finSum_congr; intro j
      rw [intCast_sub, intCast_mul]
    rw [hsumD_cast, ← finSum_mul_left]
    have hterm : ∀ j : Fin B,
        npow invSqrt2Q (3 * n) *
          (intCast ((2 ^ n : Nat) : Int) * intCast (robpk_2forrEstimatorInt f g (ys j)) - intCast S) =
        npow invSqrt2Q n * intCast (robpk_2forrEstimatorInt f g (ys j)) - twoForrAmplitude f g := by
      intro j
      have hexp : 3 * n = 2 * n + n := by omega
      have hsq2 : npow invSqrt2Q (2 * n) = npow halfQ n := by
        have h2 : 2 * n = n + n := by omega
        rw [h2, npow_add, invSqrt2Q_npow_sq]
      rw [mul_sub, ← twoForrAmplitude]
      congr 1
      rw [hexp, npow_add, hsq2]
      calc npow halfQ n * npow invSqrt2Q n * (intCast ((2 ^ n : Nat) : Int) * intCast (robpk_2forrEstimatorInt f g (ys j)))
          = (intCast ((2 ^ n : Nat) : Int) * npow halfQ n) * (npow invSqrt2Q n * intCast (robpk_2forrEstimatorInt f g (ys j))) := by
              poly_ring_r
        _ = npow invSqrt2Q n * intCast (robpk_2forrEstimatorInt f g (ys j)) := by
              rw [h2pow_half n, one_mul]
    rw [finSum_congr hterm]
    have hsub : ∀ (m : Nat) (u : Fin m → DyadicQ) (c : DyadicQ),
        finSum (fun j => u j - c) = finSum u - intCast (m : Int) * c := by
      intro m u c; induction m with
      | zero =>
          simp only [finSum]
          rw [intCast_ofNat, natCast_zero, zero_mul, sub_zero]
      | succ k ih =>
          simp only [finSum]
          rw [ih (fun j => u j.castSucc)]
          have hk : (intCast ((k + 1 : Nat) : Int) : DyadicQ) = intCast (k : Int) + 1 := by
            show natCast (k + 1) = natCast k + 1; rfl
          rw [hk]; poly_ring_r
    exact (hsub B _ _).symm
  rw [hdiff]
  have hrhs :
      (intCast ε_den : DyadicQ) * (npow invSqrt2Q (3 * n) * intCast sumD) *
        ((intCast ε_den : DyadicQ) * (npow invSqrt2Q (3 * n) * intCast sumD)) =
      npow halfQ (3 * n) * intCast ((ε_den * ε_den) * (sumD * sumD)) := by
    rw [intCast_mul, intCast_mul, intCast_mul]
    calc (intCast ε_den : DyadicQ) * (npow invSqrt2Q (3 * n) * intCast sumD) *
          ((intCast ε_den : DyadicQ) * (npow invSqrt2Q (3 * n) * intCast sumD))
        = (npow invSqrt2Q (3 * n) * npow invSqrt2Q (3 * n)) *
          ((intCast ε_den * intCast ε_den) * (intCast sumD * intCast sumD)) := by poly_ring_r
      _ = npow halfQ (3 * n) * ((intCast ε_den * intCast ε_den) * (intCast sumD * intCast sumD)) := by
            rw [invSqrt2Q_npow_sq]
  have hlhs :
      (intCast (B : Int) : DyadicQ) * intCast ε_num * ((intCast (B : Int) : DyadicQ) * intCast ε_num) =
      npow halfQ (3 * n) * intCast (((B : Int) * (B : Int)) * (ε_num * ε_num) * ((2 ^ (3 * n) : Nat) : Int)) := by
    rw [intCast_mul, intCast_mul, intCast_mul, intCast_mul]
    calc (intCast (B : Int) : DyadicQ) * intCast ε_num * ((intCast (B : Int) : DyadicQ) * intCast ε_num)
        = (intCast ((2 ^ (3 * n) : Nat) : Int) * npow halfQ (3 * n)) *
          ((intCast (B : Int) * intCast (B : Int)) * (intCast ε_num * intCast ε_num)) := by
            rw [h2pow_half (3 * n), one_mul]; poly_ring_r
      _ = npow halfQ (3 * n) *
          ((intCast (B : Int) * intCast (B : Int)) * (intCast ε_num * intCast ε_num) *
            intCast ((2 ^ (3 * n) : Nat) : Int)) := by poly_ring_r
  rw [hlhs, hrhs]
  have hint_le_iff : ∀ a b : Int, a ≤ b ↔ le (intCast a : DyadicQ) (intCast b : DyadicQ) := by
    intro a b
    constructor
    · intro hab
      rw [le_iff_sub_nonneg, ← intCast_sub]
      cases hba : b - a with
      | ofNat m =>
          cases m with
          | zero => exact le_refl 0
          | succ m => exact Or.inl (natCast_pos (Nat.succ_pos m))
      | negSucc m =>
          have hge : 0 ≤ b - a := Int.sub_nonneg.mpr hab
          rw [hba] at hge; cases hge
    · intro hle
      by_cases hab : a ≤ b
      · exact hab
      · exfalso
        have hlt : 0 < a - b := by omega
        have hpos : (0 : DyadicQ) < intCast (a - b) := by
          cases hba : a - b with
          | ofNat m =>
              cases m with
              | zero => rw [hba] at hlt; exact absurd hlt (by decide)
              | succ m => exact natCast_pos (Nat.succ_pos m)
          | negSucc m => rw [hba] at hlt; exact absurd hlt (by omega)
        rw [intCast_sub, sub_pos_iff] at hpos
        exact lt_irrefl (intCast b : DyadicQ) (lt_of_lt_of_le hpos hle)
  have hscale_iff : ∀ x y : DyadicQ,
      le x y ↔ le (npow halfQ (3 * n) * x) (npow halfQ (3 * n) * y) := by
    intro x y
    constructor
    · intro hxy
      exact mul_le_mul_of_nonneg_left_ord (Or.inl (hhalf_pos (3 * n))) hxy
    · intro hxy
      have hm := mul_le_mul_of_nonneg_left_ord
        (Or.inl (natCast_pos (Nat.two_pow_pos (3 * n)))) hxy
      have hc : ∀ z : DyadicQ, (natCast (2 ^ (3 * n)) : DyadicQ) * (npow halfQ (3 * n) * z) = z := by
        intro z
        rw [← intCast_ofNat, ← mul_assoc, h2pow_half (3 * n), one_mul]
      rwa [hc x, hc y] at hm
  exact (hint_le_iff _ _).trans (hscale_iff _ _)

/-- **Exact `B`-Sample i.i.d. Chebyshev Concentration Bound for `2`-Forrelation
    (`robpk_2forr_chebyshev_sample_bound`)**:
    for ANY Boolean functions `f, g : (Fin n → Bool) → Bool`, any `B ≥ 1`, and any integers
    `ε_num, ε_den`, writing `num_bad_batches` for the number of `B`-tuples `(y_1, …, y_B)` whose
    empirical uniform-`y` mean deviates from `Phi(f, g)` by at least `ε_num / ε_den`:
    `B * num_bad_batches * ε_num^2 ≤ 2^(n * B) * ε_den^2`. -/
theorem robpk_2forr_chebyshev_sample_bound {n B : Nat} (hB : 1 ≤ B)
    (f g : (Fin n → Bool) → Bool) (ε_num ε_den : Int) :
    let num_bad_batches :=
      robpk_batchSum (R := Int) (n := n) (B := B)
        (fun ys => if robpk_2forrBadBatch f g ε_num ε_den ys then (1 : Int) else 0)
    (B : Int) * num_bad_batches * (ε_num * ε_num) ≤ ((2 ^ (n * B) : Nat) : Int) * (ε_den * ε_den) := by
  intro num_bad_batches
  let S := phaseSum (forrelationPhase f g)
  let D : (Fin n → Bool) → Int := fun y => ((2 ^ n : Nat) : Int) * robpk_2forrEstimatorInt f g y - S
  let sumD : (Fin B → (Fin n → Bool)) → Int := fun ys => finSum (fun j => D (ys j))
  have hvar := robpk_2forr_estimator_variance_int f g
  have hmean : cubeSum (fun y => (1 : Int) * D y) = 0 := by
    have hrew : (fun y : Fin n → Bool => (1 : Int) * D y) = D := funext fun y => Int.one_mul (D y)
    rw [hrew]; exact hvar.1
  -- Step 1: Pointwise Markov bound over all `2^(n * B)` batches
  let thresh : Int := ((B : Int) * (B : Int)) * (ε_num * ε_num) * ((2 ^ (3 * n) : Nat) : Int)
  have hpt : ∀ ys : Fin B → (Fin n → Bool),
      le (thresh * (if robpk_2forrBadBatch f g ε_num ε_den ys then (1 : Int) else 0))
         ((ε_den * ε_den) * (sumD ys * sumD ys)) := by
    intro ys
    by_cases hbad : robpk_2forrBadBatch f g ε_num ε_den ys
    · simp only [hbad, ↓reduceIte, Int.mul_one]
      have hbad' : thresh ≤ (ε_den * ε_den) * (sumD ys * sumD ys) := hbad
      rcases Int.lt_or_eq_of_le hbad' with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr heq
    · simp only [hbad, ↓reduceIte, Int.mul_zero]
      have hnn : 0 ≤ (ε_den * ε_den) * (sumD ys * sumD ys) :=
        Int.mul_nonneg (robpk_int_mul_self_nonneg _) (robpk_int_mul_self_nonneg _)
      rcases Int.lt_or_eq_of_le hnn with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr heq
  have hmarkov_ord := robpk_batchSum_mono hpt
  rw [robpk_batchSum_mul_left, robpk_batchSum_mul_left] at hmarkov_ord
  have hmarkov : thresh * num_bad_batches ≤ (ε_den * ε_den) * robpk_batchSum (fun ys => sumD ys * sumD ys) := by
    rcases hmarkov_ord with hlt | heq
    · exact Int.le_of_lt hlt
    · exact Int.le_of_eq heq
  -- Step 2: Apply polymorphic i.i.d. variance law with `p ≡ 1`
  have hiid := robpk_iid_centered_batch_sq (R := Int) (fun _ => (1 : Int)) D hmean B
  have hcp : cubeSum (fun _ : Fin n → Bool => (1 : Int)) = ((2 ^ n : Nat) : Int) := by
    have hc := robpk_cubeSum_const (R := Int) n (1 : Int)
    rw [robpk_intCast_int_eq, Int.mul_one] at hc; exact hc
  have hnp_all : ∀ k : Nat, npow (((2 ^ n : Nat) : Int)) k = ((2 ^ (n * k) : Nat) : Int) := by
    intro k; induction k with
    | zero => rw [Nat.mul_zero]; rfl
    | succ k ih =>
        change npow (((2 ^ n : Nat) : Int)) k * ((2 ^ n : Nat) : Int) = _
        rw [ih, Nat.mul_succ, Nat.pow_add, Int.natCast_mul]
  have hlhs_rew : robpk_batchSum (fun ys : Fin B → (Fin n → Bool) =>
        robpk_batchWeight (fun _ => (1 : Int)) ys * (sumD ys * sumD ys)) =
      robpk_batchSum (fun ys => sumD ys * sumD ys) := by
    congr 1; funext ys; rw [robpk_batchWeight_const_one B ys, Int.one_mul]
  have hrhs_rew : cubeSum (fun y => (1 : Int) * (D y * D y)) = cubeSum (fun y => D y * D y) := by
    congr 1; funext y; exact Int.one_mul _
  rw [hlhs_rew, hrhs_rew, hcp, hnp_all B, robpk_intCast_int_eq] at hiid
  -- Step 3: Multiply Markov by `2^n` and cancel `B * 2^(4n) > 0`
  have h2n_pos : (0 : Int) < ((2 ^ n : Nat) : Int) := Int.natCast_pos.mpr (Nat.two_pow_pos n)
  have hmul_markov : ((2 ^ n : Nat) : Int) * (thresh * num_bad_batches) ≤
      ((2 ^ n : Nat) : Int) * ((ε_den * ε_den) * robpk_batchSum (fun ys => sumD ys * sumD ys)) :=
    Int.mul_le_mul_of_nonneg_left hmarkov (Int.le_of_lt h2n_pos)
  have hrhs_eq : ((2 ^ n : Nat) : Int) * ((ε_den * ε_den) * robpk_batchSum (fun ys => sumD ys * sumD ys)) =
      (ε_den * ε_den) * ((B : Int) * ((2 ^ (n * B) : Nat) : Int) * cubeSum (fun y => D y * D y)) := by
    calc ((2 ^ n : Nat) : Int) * ((ε_den * ε_den) * robpk_batchSum (fun ys => sumD ys * sumD ys))
        = (ε_den * ε_den) * (((2 ^ n : Nat) : Int) * robpk_batchSum (fun ys => sumD ys * sumD ys)) := by poly_ring_r
      _ = (ε_den * ε_den) * ((B : Int) * ((2 ^ (n * B) : Nat) : Int) * cubeSum (fun y => D y * D y)) := by rw [hiid]
  have hrhs_le : (ε_den * ε_den) * ((B : Int) * ((2 ^ (n * B) : Nat) : Int) * cubeSum (fun y => D y * D y)) ≤
      (ε_den * ε_den) * ((B : Int) * ((2 ^ (n * B) : Nat) : Int) * ((2 ^ (4 * n) : Nat) : Int)) := by
    apply Int.mul_le_mul_of_nonneg_left _ (robpk_int_mul_self_nonneg _)
    apply Int.mul_le_mul_of_nonneg_left hvar.2.2
    exact Int.mul_nonneg (Int.natCast_nonneg B) (Int.natCast_nonneg _)
  have hpow4 : ((2 ^ n : Nat) : Int) * ((2 ^ (3 * n) : Nat) : Int) = ((2 ^ (4 * n) : Nat) : Int) := by
    rw [← Int.natCast_mul, ← Nat.pow_add]; congr 1; congr 1; omega
  have hlhs_fac : ((2 ^ n : Nat) : Int) * (thresh * num_bad_batches) =
      ((B : Int) * ((2 ^ (4 * n) : Nat) : Int)) * ((B : Int) * num_bad_batches * (ε_num * ε_num)) := by
    dsimp only [thresh]
    calc ((2 ^ n : Nat) : Int) * (((B : Int) * (B : Int)) * (ε_num * ε_num) * ((2 ^ (3 * n) : Nat) : Int) * num_bad_batches)
        = ((B : Int) * (((2 ^ n : Nat) : Int) * ((2 ^ (3 * n) : Nat) : Int))) *
          ((B : Int) * num_bad_batches * (ε_num * ε_num)) := by poly_ring_r
      _ = ((B : Int) * ((2 ^ (4 * n) : Nat) : Int)) * ((B : Int) * num_bad_batches * (ε_num * ε_num)) := by rw [hpow4]
  have hrhs_fac : (ε_den * ε_den) * ((B : Int) * ((2 ^ (n * B) : Nat) : Int) * ((2 ^ (4 * n) : Nat) : Int)) =
      ((B : Int) * ((2 ^ (4 * n) : Nat) : Int)) * (((2 ^ (n * B) : Nat) : Int) * (ε_den * ε_den)) := by
    poly_ring_r
  have hcomb : ((B : Int) * ((2 ^ (4 * n) : Nat) : Int)) * ((B : Int) * num_bad_batches * (ε_num * ε_num)) ≤
      ((B : Int) * ((2 ^ (4 * n) : Nat) : Int)) * (((2 ^ (n * B) : Nat) : Int) * (ε_den * ε_den)) := by
    rw [← hlhs_fac, ← hrhs_fac]
    exact Int.le_trans hmul_markov (by rw [hrhs_eq]; exact hrhs_le)
  have hc_pos : (0 : Int) < (B : Int) * ((2 ^ (4 * n) : Nat) : Int) :=
    Int.mul_pos (by omega) (Int.natCast_pos.mpr (Nat.two_pow_pos (4 * n)))
  by_cases hgoal : (B : Int) * num_bad_batches * (ε_num * ε_num) ≤ ((2 ^ (n * B) : Nat) : Int) * (ε_den * ε_den)
  · exact hgoal
  · exfalso
    have hgt : ((2 ^ (n * B) : Nat) : Int) * (ε_den * ε_den) < (B : Int) * num_bad_batches * (ε_num * ε_num) := by omega
    have hstrict := Int.mul_lt_mul_of_pos_left hgt hc_pos
    omega

-- ============================================================================
-- Section 4: Pillar 3 -- 3-Forrelation Doubled Transfer Sampler & Cancellation
-- ============================================================================

/-- Exact integer `3`-Forrelation phase sum:
    `∑_{x, y, z} (-1)^{f1(x) ⊕ x·y ⊕ f2(y) ⊕ y·z ⊕ f3(z)}`. -/
def robpk_threeForrSum {n : Nat} (f1 f2 f3 : (Fin n → Bool) → Bool) : Int :=
  cubeSum (fun x : Fin n → Bool =>
    cubeSum (fun y : Fin n → Bool =>
      cubeSum (fun z : Fin n → Bool =>
        bsign (xor (xor (xor (xor (f1 x) (bitVecDot x y)) (f2 y)) (bitVecDot y z)) (f3 z)))))

/-- Exact normalized `3`-Forrelation amplitude `Phi_3(f1, f2, f3) = 2^{-2n} * robpk_threeForrSum` in `DyadicQ`. -/
def robpk_threeForrAmplitude {n : Nat} (f1 f2 f3 : (Fin n → Bool) → Bool) : DyadicQ :=
  npow halfQ (2 * n) * intCast (robpk_threeForrSum f1 f2 f3)

/-- Exact normalized `3`-Forrelation amplitude in `robpk_Rat`. -/
def robpk_threeForrRat {n : Nat} (f1 f2 f3 : (Fin n → Bool) → Bool) : robpk_Rat :=
  robpk_ratDiv (robpk_threeForrSum f1 f2 f3) ((2 ^ (2 * n) : Nat) : Int)
    (Int.ne_of_gt (Int.natCast_pos.mpr (Nat.two_pow_pos (2 * n))))

/-- Fourier-domain factorization of `3`-Forrelation:
    `robpk_threeForrSum f1 f2 f3 = ∑_y W(f1, y) * (-1)^{f2(y)} * W(f3, y)`. -/
theorem robpk_threeForrSum_eq_walsh_sum {n : Nat} (f1 f2 f3 : (Fin n → Bool) → Bool) :
    robpk_threeForrSum f1 f2 f3 =
      cubeSum (fun y : Fin n → Bool => boolWalshInt f1 y * bsign (f2 y) * boolWalshInt f3 y) := by
  unfold robpk_threeForrSum
  rw [cubeSum_comm]
  congr 1; funext y
  have hinner : ∀ x : Fin n → Bool,
      cubeSum (fun z : Fin n → Bool =>
        bsign (xor (xor (xor (xor (f1 x) (bitVecDot x y)) (f2 y)) (bitVecDot y z)) (f3 z))) =
      bsign (xor (f1 x) (bitVecDot x y)) * bsign (f2 y) * boolWalshInt f3 y := by
    intro x
    unfold boolWalshInt
    rw [← cubeSum_mul_left]
    congr 1; funext z
    rw [bsign_xor, bsign_xor, bsign_xor, bsign_xor, bsign_xor, bitVecDot_comm y z]
    poly_ring_r
  simp only [hinner]
  rw [cubeSum_mul_right, cubeSum_mul_right]
  rfl

/-- Alignment between `kForrAmplitude [f1, f2, f3]` and `robpk_threeForrAmplitude f1 f2 f3`. -/
theorem robpk_kForrAmplitude_three {n : Nat} (f1 f2 f3 : (Fin n → Bool) → Bool) :
    kForrAmplitude [f1, f2, f3] = robpk_threeForrAmplitude f1 f2 f3 := by
  unfold kForrAmplitude robpk_threeForrAmplitude
  rw [kForrMat_eq_walsh]
  simp only [List.length_cons, List.length_nil, matScale, intCastMat]
  have hpow : npow invSqrt2Q ((1 + 1 + 1 + 1) * n) = npow halfQ (2 * n) := by
    have h4 : (1 + 1 + 1 + 1) * n = 2 * n + 2 * n := by omega
    rw [h4, npow_add, invSqrt2Q_npow_sq]
  rw [hpow]
  congr 2
  have hfin_cube : ∀ (F : (Fin n → Bool) → Int),
      finSum (fun idx : Fin (2 ^ n) => F (basisBits idx)) = cubeSum F := by
    intro F
    rw [cubeSum_eq_finSum (R := Int)]
    let π : Fin (2 ^ n) → Fin (2 ^ n) := fun l => encodeBits (basisBits l)
    let τ : Fin (2 ^ n) → Fin (2 ^ n) := fun k => basisIndex (decodeBits k)
    have hcongr : (fun idx : Fin (2 ^ n) => F (basisBits idx)) =
        (fun idx => F (decodeBits (π idx))) := by
      funext idx; dsimp only [π]; rw [decodeBits_encodeBits]
    rw [hcongr]
    exact finSum_bijection (R := Int) π τ
      (fun l => by dsimp only [π, τ]; rw [decodeBits_encodeBits, basisIndex_basisBits])
      (fun k => by dsimp only [π, τ]; rw [basisBits_basisIndex, encodeBits_decodeBits])
      (fun idx => F (decodeBits idx))
  have hdiag : ∀ (g : (Fin n → Bool) → Bool) (M : Mat (2 ^ n) (2 ^ n) Int) (i j : Fin (2 ^ n)),
      matMul (diagBasisIntMat g) M i j = bsign (g (basisBits i)) * M i j := by
    intro g M i j
    unfold matMul diagBasisIntMat diagSignIntMat
    rw [finSum_eq_single i (fun l hl => by have hne : i ≠ l := Ne.symm hl; simp [hne])]
    simp [bsign]
  have hwalsh_zero_left : ∀ i : Fin (2 ^ n), walshMat n (zeroBasis n) i = (1 : Int) := by
    intro i; rw [walshMat_eq_basisBits, basisBits_zeroBasis]
    have hd : bitVecDot (fun _ : Fin n => false) (basisBits i) = false := by
      rw [bitVecDot_comm]; exact bitVecDot_zero_right (basisBits i)
    rw [hd, phaseR_false]
  have hwalsh_zero_right : ∀ i : Fin (2 ^ n), walshMat n i (zeroBasis n) = (1 : Int) := by
    intro i; rw [walshMat_eq_basisBits, basisBits_zeroBasis]
    have hd : bitVecDot (basisBits i) (fun _ : Fin n => false) = false := bitVecDot_zero_right (basisBits i)
    rw [hd, phaseR_false]
  have hphase_int : ∀ b : Bool, (phaseR b : Int) = bsign b := fun b => by cases b <;> rfl
  show matMul (matMul (matMul (walshMat n) (matMul (diagBasisIntMat f3) (walshMat n)))
                      (matMul (diagBasisIntMat f2) (walshMat n)))
              (matMul (diagBasisIntMat f1) (walshMat n)) (zeroBasis n) (zeroBasis n) = _
  rw [matMul_assoc (matMul (walshMat n) (matMul (diagBasisIntMat f3) (walshMat n))),
      matMul_assoc (diagBasisIntMat f2)]
  change finSum (fun iy : Fin (2 ^ n) =>
    matMul (walshMat n) (matMul (diagBasisIntMat f3) (walshMat n)) (zeroBasis n) iy *
      matMul (diagBasisIntMat f2)
        (matMul (walshMat n) (matMul (diagBasisIntMat f1) (walshMat n))) iy (zeroBasis n)) = _
  have hterm : ∀ iy : Fin (2 ^ n),
      matMul (walshMat n) (matMul (diagBasisIntMat f3) (walshMat n)) (zeroBasis n) iy *
        matMul (diagBasisIntMat f2)
          (matMul (walshMat n) (matMul (diagBasisIntMat f1) (walshMat n))) iy (zeroBasis n) =
      boolWalshInt f1 (basisBits iy) * bsign (f2 (basisBits iy)) * boolWalshInt f3 (basisBits iy) := by
    intro iy
    have hL : matMul (walshMat n) (matMul (diagBasisIntMat f3) (walshMat n)) (zeroBasis n) iy =
        boolWalshInt f3 (basisBits iy) := by
      change finSum (fun iz : Fin (2 ^ n) =>
        walshMat n (zeroBasis n) iz * matMul (diagBasisIntMat f3) (walshMat n) iz iy) = _
      have hr : (fun iz : Fin (2 ^ n) =>
          walshMat n (zeroBasis n) iz * matMul (diagBasisIntMat f3) (walshMat n) iz iy) =
          (fun iz => bsign (xor (f3 (basisBits iz)) (bitVecDot (basisBits iz) (basisBits iy)))) := by
        funext iz
        rw [hwalsh_zero_left, Int.one_mul, hdiag, walshMat_eq_basisBits, hphase_int, bsign_xor]
      rw [hr, hfin_cube (fun z => bsign (xor (f3 z) (bitVecDot z (basisBits iy))))]
      rfl
    have hR : matMul (diagBasisIntMat f2)
        (matMul (walshMat n) (matMul (diagBasisIntMat f1) (walshMat n))) iy (zeroBasis n) =
        bsign (f2 (basisBits iy)) * boolWalshInt f1 (basisBits iy) := by
      rw [hdiag]; congr 1
      change finSum (fun ix : Fin (2 ^ n) =>
        walshMat n iy ix * matMul (diagBasisIntMat f1) (walshMat n) ix (zeroBasis n)) = _
      have hr : (fun ix : Fin (2 ^ n) =>
          walshMat n iy ix * matMul (diagBasisIntMat f1) (walshMat n) ix (zeroBasis n)) =
          (fun ix => bsign (xor (f1 (basisBits ix)) (bitVecDot (basisBits ix) (basisBits iy)))) := by
        funext ix
        rw [hdiag, hwalsh_zero_right, Int.mul_one, walshMat_eq_basisBits, hphase_int,
            bitVecDot_comm (basisBits iy) (basisBits ix), bsign_xor]
        poly_ring_r
      rw [hr, hfin_cube (fun x => bsign (xor (f1 x) (bitVecDot x (basisBits iy))))]
      rfl
    rw [hL, hR]; poly_ring_r
  rw [finSum_congr hterm, hfin_cube (fun y => boolWalshInt f1 y * bsign (f2 y) * boolWalshInt f3 y),
      ← robpk_threeForrSum_eq_walsh_sum]

-- Kronecker mixed-product law and Walsh transfer-matrix prefix/suffix split

/-- Kronecker mixed-product identity `(A ⊗ C) * (B ⊗ D) = (A * B) ⊗ (C * D)`. -/
theorem robpk_kron_matMul {a b c d e f : Nat} {R : Type} [CommRingOps R]
    (A : Mat a b R) (B : Mat b c R) (C : Mat d e R) (D : Mat e f R) :
    matMul (robpMatKron A C) (robpMatKron B D) = robpMatKron (matMul A B) (matMul C D) := by
  funext r col
  unfold matMul robpMatKron
  rw [robpFinSum_prod]
  have h1 : (fun m1 : Fin b => finSum (fun m2 : Fin e =>
      (A (fstFin r) (fstFin (pairFin m1 m2)) * C (sndFin r) (sndFin (pairFin m1 m2))) *
      (B (fstFin (pairFin m1 m2)) (fstFin col) * D (sndFin (pairFin m1 m2)) (sndFin col)))) =
      (fun m1 : Fin b =>
        (A (fstFin r) m1 * B m1 (fstFin col)) *
        finSum (fun m2 : Fin e => C (sndFin r) m2 * D m2 (sndFin col))) := by
    funext m1
    rw [← finSum_mul_left]
    apply finSum_congr; intro m2
    rw [fstFin_pairFin, sndFin_pairFin]
    poly_ring_r
  rw [h1, finSum_mul_right]

theorem robpk_kron_id {w1 w2 : Nat} {R : Type} [CommRingOps R] :
    robpMatKron (matId w1 : Mat w1 w1 R) (matId w2 : Mat w2 w2 R) = matId (w1 * w2) := by
  funext r c
  unfold robpMatKron matId
  by_cases hrc : r = c
  · subst hrc; simp [mul_one]
  · have hne : fstFin r ≠ fstFin c ∨ sndFin r ≠ sndFin c := by
      by_cases h1 : fstFin r = fstFin c
      · right; intro h2; apply hrc
        rw [← pairFin_fstFin_sndFin r, ← pairFin_fstFin_sndFin c, h1, h2]
      · left; exact h1
    rcases hne with h1 | h2
    · simp [hrc, h1, zero_mul]
    · simp [hrc, h2, mul_zero]

/-- Prefix-suffix factorization of `robpk_walshTransferProd` on `appendVec y_pref y_suff`. -/
theorem robpk_walshTransferProd_appendVec {k w : Nat} :
    {m : Nat} → (P : ROBP (k + m) w) → (y_pref : Fin k → Bool) → (y_suff : Fin m → Bool) →
    robpk_walshTransferProd P (appendVec y_pref y_suff) =
      matMul (robpk_walshTransferProd P.takePrefix y_pref)
             (robpk_walshTransferProd P.dropPrefix y_suff)
  | 0, P, y_pref, y_suff => by
      have hcast : ∀ (n1 n2 : Nat) (h : n1 = n2) (Q : ROBP n1 w) (α : Fin n1 → Bool),
          robpk_walshTransferProd Q α =
            robpk_walshTransferProd
              ({ start := Q.start
                 step := fun i => Q.step (Fin.cast h.symm i)
                 accept := Q.accept } : ROBP n2 w)
              (fun i => α (Fin.cast h.symm i)) := by
        intro n1 n2 h Q α; subst h; rfl
      have hdrop : robpk_walshTransferProd P.dropPrefix y_suff = matId w := rfl
      rw [hdrop, matMul_id_right]
      have heq : k + 0 = k := Nat.add_zero k
      rw [hcast (k + 0) k heq P (appendVec y_pref y_suff)]
      have hα : (fun i : Fin k => appendVec y_pref y_suff (Fin.cast heq.symm i)) = y_pref := by
        funext i; unfold appendVec; simp [Fin.cast]
      rw [hα]; rfl
  | m + 1, P, y_pref, y_suff => by
      have hpref_vec : (fun j : Fin (k + m) => appendVec y_pref y_suff j.castSucc) =
          appendVec y_pref (fun j : Fin m => y_suff j.castSucc) := by
        funext j; unfold appendVec
        by_cases hj : j.val < k
        · simp [hj]
        · simp only [Fin.val_castSucc, hj, ↓reduceDIte]; rfl
      have hlast_bit : appendVec y_pref y_suff (Fin.last (k + m)) = y_suff (Fin.last m) := by
        unfold appendVec
        have hnk : ¬ ((Fin.last (k + m)).val < k) := by simp [Fin.val_last]
        simp only [hnk, ↓reduceDIte]
        congr 1; ext; simp [Fin.val_last]
      have hlayer : robpk_walshLayerMat P (appendVec y_pref y_suff) (Fin.last (k + m)) =
          robpk_walshLayerMat P.dropPrefix y_suff (Fin.last m) := by
        funext s t
        unfold robpk_walshLayerMat robpk_walshLayerMatBit matAdd matScale ROBP.transMat
        rw [hlast_bit]
        have hidx : Fin.natAdd k (Fin.last m) = Fin.last (k + m) := by ext; simp [Fin.val_last]
        have hstep : ∀ b : Bool, P.dropPrefix.step (Fin.last m) b s = P.step (Fin.last (k + m)) b s := by
          intro b; unfold ROBP.dropPrefix; dsimp only; rw [hidx]
        rw [hstep false, hstep true]
      have hdrop_take : P.dropLast.takePrefix = P.takePrefix := rfl
      have hdrop_drop : P.dropLast.dropPrefix = P.dropPrefix.dropLast := by
        unfold ROBP.dropLast ROBP.dropPrefix; congr 1
      change matMul (robpk_walshTransferProd P.dropLast (fun j : Fin (k + m) => appendVec y_pref y_suff j.castSucc))
                    (robpk_walshLayerMat P (appendVec y_pref y_suff) (Fin.last (k + m))) = _
      rw [hpref_vec, robpk_walshTransferProd_appendVec P.dropLast y_pref (fun j => y_suff j.castSucc),
          hdrop_take, hdrop_drop, hlayer, matMul_assoc]
      rfl

-- Doubled w^2 x w^2 Kronecker transfer matrices

/-- Doubled fixed-bit layer transfer matrix `M_i(b) ⊗ M_i(b) ∈ Mat (w * w) (w * w) Int`. -/
def robpk_doubledFixedLayerMat {n w : Nat} (P : ROBP n w) (i : Fin n) (b : Bool) :
    Mat (w * w) (w * w) Int :=
  robpMatKron (robpk_walshLayerMatBit P i b) (robpk_walshLayerMatBit P i b)

/-- Doubled marginalized layer transfer matrix `2 • (A^{(i)}_0 ⊗ A^{(i)}_0 + A^{(i)}_1 ⊗ A^{(i)}_1)`. -/
def robpk_doubledMargLayerMat {n w : Nat} (P : ROBP n w) (i : Fin n) :
    Mat (w * w) (w * w) Int :=
  matScale (2 : Int)
    (matAdd (robpMatKron (P.transMat i false) (P.transMat i false))
            (robpMatKron (P.transMat i true) (P.transMat i true)))

/-- Exact cross-term cancellation at a marginalized layer:
    `M_i(false) ⊗ M_i(false) + M_i(true) ⊗ M_i(true) = 2 • (A_0 ⊗ A_0 + A_1 ⊗ A_1)`. -/
theorem robpk_doubled_layer_sum_eq_marg {n w : Nat} (P : ROBP n w) (i : Fin n) :
    matAdd (robpk_doubledFixedLayerMat P i false) (robpk_doubledFixedLayerMat P i true) =
      robpk_doubledMargLayerMat P i := by
  funext r c
  unfold robpk_doubledFixedLayerMat robpk_doubledMargLayerMat
  unfold robpk_walshLayerMatBit robpMatKron matAdd matScale
  have hf : bsign false = (1 : Int) := rfl
  have ht : bsign true = (-1 : Int) := rfl
  rw [hf, ht]; poly_ring_r

/-- Prefix doubled transfer-matrix product `∏_{i=0}^{k-1} (M_i(y_i) ⊗ M_i(y_i))`. -/
def robpk_doubledFixedProd :
    {k w : Nat} → ROBP k w → (Fin k → Bool) → Mat (w * w) (w * w) Int
  | 0, w, _, _ => matId (w * w)
  | _ + 1, _, P, y_pref =>
      matMul (robpk_doubledFixedProd P.dropLast (fun j => y_pref j.castSucc))
             (robpk_doubledFixedLayerMat P (Fin.last _) (y_pref (Fin.last _)))

/-- Suffix marginalized doubled transfer-matrix product `∏_{j=0}^{m-1} 2 • (A_0 ⊗ A_0 + A_1 ⊗ A_1)`. -/
def robpk_doubledMargProd :
    {m w : Nat} → ROBP m w → Mat (w * w) (w * w) Int
  | 0, w, _ => matId (w * w)
  | _ + 1, _, P =>
      matMul (robpk_doubledMargProd P.dropLast) (robpk_doubledMargLayerMat P (Fin.last _))

theorem robpk_doubledFixedProd_eq_kron :
    {k w : Nat} → (P : ROBP k w) → (y_pref : Fin k → Bool) →
    robpk_doubledFixedProd P y_pref =
      robpMatKron (robpk_walshTransferProd P y_pref) (robpk_walshTransferProd P y_pref)
  | 0, _, _, _ => robpk_kron_id.symm
  | k + 1, _, P, y_pref => by
      simp only [robpk_doubledFixedProd, robpk_walshTransferProd]
      rw [robpk_doubledFixedProd_eq_kron P.dropLast (fun j => y_pref j.castSucc)]
      unfold robpk_doubledFixedLayerMat
      rw [robpk_kron_matMul]
      rfl

theorem robpk_doubledMargProd_entry :
    {m w : Nat} → (P : ROBP m w) → (r c : Fin (w * w)) →
    robpk_doubledMargProd P r c =
      cubeSum (fun y_suff : Fin m → Bool =>
        robpMatKron (robpk_walshTransferProd P y_suff) (robpk_walshTransferProd P y_suff) r c)
  | 0, _, _, r, c => by
      simp only [robpk_doubledMargProd, cubeSum, robpk_walshTransferProd, robpk_kron_id]
  | m + 1, w, P, r, c => by
      simp only [robpk_doubledMargProd, matMul]
      have hih : ∀ mid : Fin (w * w),
          robpk_doubledMargProd P.dropLast r mid * robpk_doubledMargLayerMat P (Fin.last m) mid c =
            cubeSum (fun y : Fin m → Bool =>
              robpMatKron (robpk_walshTransferProd P.dropLast y)
                          (robpk_walshTransferProd P.dropLast y) r mid *
                robpk_doubledMargLayerMat P (Fin.last m) mid c) := by
        intro mid
        rw [robpk_doubledMargProd_entry P.dropLast r mid, ← cubeSum_mul_right]
      simp only [hih]
      rw [← robpk_cubeSum_finSum_comm]
      have hsplit : ∀ y : Fin m → Bool,
          finSum (fun mid : Fin (w * w) =>
            robpMatKron (robpk_walshTransferProd P.dropLast y)
                        (robpk_walshTransferProd P.dropLast y) r mid *
              robpk_doubledMargLayerMat P (Fin.last m) mid c) =
          robpMatKron (robpk_walshTransferProd P (bsnoc y false))
                      (robpk_walshTransferProd P (bsnoc y false)) r c +
          robpMatKron (robpk_walshTransferProd P (bsnoc y true))
                      (robpk_walshTransferProd P (bsnoc y true)) r c := by
        intro y
        rw [← robpk_doubled_layer_sum_eq_marg P (Fin.last m)]
        have hdist : ∀ mid : Fin (w * w),
            robpMatKron (robpk_walshTransferProd P.dropLast y)
                        (robpk_walshTransferProd P.dropLast y) r mid *
              matAdd (robpk_doubledFixedLayerMat P (Fin.last m) false)
                     (robpk_doubledFixedLayerMat P (Fin.last m) true) mid c =
            robpMatKron (robpk_walshTransferProd P.dropLast y)
                        (robpk_walshTransferProd P.dropLast y) r mid *
              robpk_doubledFixedLayerMat P (Fin.last m) false mid c +
            robpMatKron (robpk_walshTransferProd P.dropLast y)
                        (robpk_walshTransferProd P.dropLast y) r mid *
              robpk_doubledFixedLayerMat P (Fin.last m) true mid c := by
          intro mid; unfold matAdd; poly_ring_r
        rw [finSum_congr hdist, finSum_add]
        have hbit : ∀ b : Bool,
            finSum (fun mid : Fin (w * w) =>
              robpMatKron (robpk_walshTransferProd P.dropLast y)
                          (robpk_walshTransferProd P.dropLast y) r mid *
                robpk_doubledFixedLayerMat P (Fin.last m) b mid c) =
            robpMatKron (robpk_walshTransferProd P (bsnoc y b))
                        (robpk_walshTransferProd P (bsnoc y b)) r c := by
          intro b
          change matMul (robpMatKron (robpk_walshTransferProd P.dropLast y)
                                     (robpk_walshTransferProd P.dropLast y))
                        (robpk_doubledFixedLayerMat P (Fin.last m) b) r c = _
          unfold robpk_doubledFixedLayerMat
          rw [robpk_kron_matMul]
          have hprod : matMul (robpk_walshTransferProd P.dropLast y)
              (robpk_walshLayerMatBit P (Fin.last m) b) =
              robpk_walshTransferProd P (bsnoc y b) := by
            simp only [robpk_walshTransferProd, robpk_walshLayerMat, bsnoc_last]
            have hpre : (fun j : Fin m => bsnoc y b j.castSucc) = y :=
              funext fun j => bsnoc_castSucc y b j
            rw [hpre]
          rw [hprod]
        rw [hbit false, hbit true]
      simp only [hsplit, cubeSum_add]
      rfl

/-- **Exact Van den Nest Doubled-Transfer Marginal Theorem (`robpk_doubled_transfer_marginal_exact`)**:
    for any `P : ROBP (k + m) w` and any prefix `y_pref : Fin k → Bool`, summing
    `boolWalshInt P.eval (appendVec y_pref y_suff)^2` over all suffixes `y_suff : Fin m → Bool`
    equals the `(pairFin P.start P.start)` bilinear contraction of the `w^2 × w^2` Kronecker
    transfer-matrix product `robpk_doubledFixedProd P.takePrefix y_pref * robpk_doubledMargProd P.dropPrefix`. -/
theorem robpk_doubled_transfer_marginal_exact {k m w : Nat}
    (P : ROBP (k + m) w) (y_pref : Fin k → Bool) :
    cubeSum (fun y_suff : Fin m → Bool =>
      boolWalshInt P.eval (appendVec y_pref y_suff) *
        boolWalshInt P.eval (appendVec y_pref y_suff)) =
      finSum (fun t : Fin (w * w) =>
        matMul (robpk_doubledFixedProd P.takePrefix y_pref)
               (robpk_doubledMargProd P.dropPrefix)
               (pairFin P.start P.start) t *
          bsign (xor (P.accept (fstFin t)) (P.accept (sndFin t)))) := by
  have hsq : ∀ y_suff : Fin m → Bool,
      boolWalshInt P.eval (appendVec y_pref y_suff) *
        boolWalshInt P.eval (appendVec y_pref y_suff) =
      finSum (fun t : Fin (w * w) =>
        matMul (robpk_doubledFixedProd P.takePrefix y_pref)
               (robpMatKron (robpk_walshTransferProd P.dropPrefix y_suff)
                            (robpk_walshTransferProd P.dropPrefix y_suff))
               (pairFin P.start P.start) t *
          bsign (xor (P.accept (fstFin t)) (P.accept (sndFin t)))) := by
    intro y_suff
    rw [robpk_walsh_eq_transfer_prod P (appendVec y_pref y_suff),
        robpk_walshTransferProd_appendVec P y_pref y_suff,
        robpk_doubledFixedProd_eq_kron P.takePrefix y_pref,
        robpk_kron_matMul]
    let M := matMul (robpk_walshTransferProd P.takePrefix y_pref)
                    (robpk_walshTransferProd P.dropPrefix y_suff)
    change finSum (fun t1 : Fin w => M P.start t1 * bsign (P.accept t1)) *
           finSum (fun t2 : Fin w => M P.start t2 * bsign (P.accept t2)) =
           finSum (fun t : Fin (w * w) =>
             robpMatKron M M (pairFin P.start P.start) t *
               bsign (xor (P.accept (fstFin t)) (P.accept (sndFin t))))
    rw [robpFinSum_prod, ← finSum_mul_right]
    apply finSum_congr; intro t1
    rw [← finSum_mul_left]
    apply finSum_congr; intro t2
    rw [robpMatKron_pairFin, fstFin_pairFin, sndFin_pairFin, bsign_xor]
    poly_ring_r
  simp only [hsq]
  rw [robpk_cubeSum_finSum_comm]
  apply finSum_congr; intro t
  rw [cubeSum_mul_right]
  congr 1
  unfold matMul
  have hcomm2 : finSum (fun mid : Fin (w * w) =>
      robpk_doubledFixedProd P.takePrefix y_pref (pairFin P.start P.start) mid *
        robpk_doubledMargProd P.dropPrefix mid t) =
      cubeSum (fun y_suff : Fin m → Bool =>
        finSum (fun mid : Fin (w * w) =>
          robpk_doubledFixedProd P.takePrefix y_pref (pairFin P.start P.start) mid *
            robpMatKron (robpk_walshTransferProd P.dropPrefix y_suff)
                        (robpk_walshTransferProd P.dropPrefix y_suff) mid t)) := by
    rw [robpk_cubeSum_finSum_comm]
    apply finSum_congr; intro mid
    rw [robpk_doubledMargProd_entry, cubeSum_mul_left]
  exact hcomm2.symm

-- O(n w^2) rank-1 quadratic-form backward recurrence for suffix marginals

/-- Restrict an `(m + 1)`-layer ROBP to its trailing `m` layers `1, …, m`. -/
def robpk_dropFirst {m w : Nat} (P : ROBP (m + 1) w) : ROBP m w where
  start := P.start
  step := fun j => P.step j.succ
  accept := P.accept

private theorem robpk_walshTransferProd_head_split :
    {k w : Nat} → (Q : ROBP (k + 1) w) → (α : Fin (k + 1) → Bool) → (s t : Fin w) →
    robpk_walshTransferProd Q α s t =
      robpk_walshTransferProd (robpk_dropFirst Q) (fun j => α j.succ) (Q.step ⟨0, Nat.succ_pos k⟩ false s) t +
      bsign (α ⟨0, Nat.succ_pos k⟩) *
        robpk_walshTransferProd (robpk_dropFirst Q) (fun j => α j.succ) (Q.step ⟨0, Nat.succ_pos k⟩ true s) t
  | 0, w, Q, α, s, t => by
      simp only [robpk_walshTransferProd, matMul, matId]
      rw [finSum_eq_single s (fun mid hmid => by
        have hne : s ≠ mid := fun h => hmid h.symm
        simp [hne])]
      simp only [↓reduceIte, Int.one_mul, robpk_walshLayerMat, robpk_walshLayerMatBit,
        matAdd, matScale, ROBP.transMat]
      have h0 : Fin.last 0 = ⟨0, Nat.succ_pos 0⟩ := rfl
      rw [h0]
  | k + 1, w, Q, α, s, t => by
      change finSum (fun mid : Fin w =>
        robpk_walshTransferProd Q.dropLast (fun j => α j.castSucc) s mid *
          robpk_walshLayerMat Q α (Fin.last (k + 1)) mid t) = _
      have hrew : ∀ mid : Fin w,
          robpk_walshTransferProd Q.dropLast (fun j => α j.castSucc) s mid *
            robpk_walshLayerMat Q α (Fin.last (k + 1)) mid t =
          robpk_walshTransferProd (robpk_dropFirst Q).dropLast
            (fun j => α j.castSucc.succ) (Q.step ⟨0, Nat.succ_pos (k + 1)⟩ false s) mid *
            robpk_walshLayerMat (robpk_dropFirst Q) (fun j => α j.succ) (Fin.last k) mid t +
          bsign (α ⟨0, Nat.succ_pos (k + 1)⟩) *
            (robpk_walshTransferProd (robpk_dropFirst Q).dropLast
              (fun j => α j.castSucc.succ) (Q.step ⟨0, Nat.succ_pos (k + 1)⟩ true s) mid *
              robpk_walshLayerMat (robpk_dropFirst Q) (fun j => α j.succ) (Fin.last k) mid t) := by
        intro mid
        rw [robpk_walshTransferProd_head_split Q.dropLast (fun j => α j.castSucc) s mid]
        have hstep0 : ∀ bit : Bool,
            Q.dropLast.step ⟨0, Nat.succ_pos k⟩ bit s = Q.step ⟨0, Nat.succ_pos (k + 1)⟩ bit s :=
          fun _ => rfl
        have hα0 : α (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)).castSucc = α ⟨0, Nat.succ_pos (k + 1)⟩ := rfl
        have htail : robpk_dropFirst Q.dropLast = (robpk_dropFirst Q).dropLast := rfl
        have hαt : (fun j : Fin k => α j.succ.castSucc) = (fun j : Fin k => α j.castSucc.succ) := rfl
        have hlayer : robpk_walshLayerMat Q α (Fin.last (k + 1)) mid t =
            robpk_walshLayerMat (robpk_dropFirst Q) (fun j => α j.succ) (Fin.last k) mid t := rfl
        rw [hstep0 false, hstep0 true, hα0, htail, hαt, hlayer]
        poly_ring_r
      rw [finSum_congr hrew, finSum_add, finSum_mul_left]
      rfl

/-- `O(m w^2)` backward recurrence computing the symmetric suffix Gram matrix `V ∈ Mat w w Int`:
    `V_0[a, b] = (-1)^{accept(a) ⊕ accept(b)}`, and prepending layer `0` applies
    `V_{prev}[a, b] = 2 * (V[step 0 a, step 0 b] + V[step 1 a, step 1 b])`. -/
def robpk_suffixQuadMat : {m w : Nat} → ROBP m w → Mat w w Int
  | 0, _, P => fun a b => bsign (xor (P.accept a) (P.accept b))
  | m + 1, _, P =>
      let V := robpk_suffixQuadMat (robpk_dropFirst P)
      fun a b => 2 * (V (P.step ⟨0, Nat.succ_pos m⟩ false a) (P.step ⟨0, Nat.succ_pos m⟩ false b) +
                      V (P.step ⟨0, Nat.succ_pos m⟩ true a) (P.step ⟨0, Nat.succ_pos m⟩ true b))

private theorem robpk_suffixQuadMat_spec :
    {m w : Nat} → (P : ROBP m w) → (a b : Fin w) →
    robpk_suffixQuadMat P a b =
      finSum (fun t : Fin (w * w) =>
        robpk_doubledMargProd P (pairFin a b) t *
          bsign (xor (P.accept (fstFin t)) (P.accept (sndFin t))))
  | 0, w, P, a, b => by
      simp only [robpk_suffixQuadMat, robpk_doubledMargProd, matId]
      rw [finSum_eq_single (pairFin a b) (fun t ht => by
        have hne : pairFin a b ≠ t := fun h => ht h.symm
        simp [hne])]
      simp [fstFin_pairFin, sndFin_pairFin]
  | m + 1, w, P, a, b => by
      let packHead : (Fin (1 + m) → Bool) → (Fin (m + 1) → Bool) :=
        fun z i => z ⟨i.val, by omega⟩
      let unpackHead : (Fin (m + 1) → Bool) → (Fin (1 + m) → Bool) :=
        fun z i => z ⟨i.val, by omega⟩
      have hrhs_cube :
          finSum (fun t : Fin (w * w) =>
            robpk_doubledMargProd P (pairFin a b) t *
              bsign (xor (P.accept (fstFin t)) (P.accept (sndFin t)))) =
          cubeSum (fun y : Fin (m + 1) → Bool =>
            finSum (fun t : Fin (w * w) =>
              robpMatKron (robpk_walshTransferProd P y) (robpk_walshTransferProd P y) (pairFin a b) t *
                bsign (xor (P.accept (fstFin t)) (P.accept (sndFin t))))) := by
        have h1 : ∀ t : Fin (w * w),
            robpk_doubledMargProd P (pairFin a b) t *
              bsign (xor (P.accept (fstFin t)) (P.accept (sndFin t))) =
            cubeSum (fun y : Fin (m + 1) → Bool =>
              robpMatKron (robpk_walshTransferProd P y) (robpk_walshTransferProd P y) (pairFin a b) t *
                bsign (xor (P.accept (fstFin t)) (P.accept (sndFin t)))) := by
          intro t; rw [robpk_doubledMargProd_entry, cubeSum_mul_right]
        rw [finSum_congr h1, ← robpk_cubeSum_finSum_comm]
      rw [hrhs_cube]
      have hcast_cube : ∀ (n1 n2 : Nat) (h : n1 = n2) (F : (Fin n1 → Bool) → Int),
          cubeSum F = cubeSum (fun z : Fin n2 → Bool => F (fun i => z (Fin.cast h i))) := by
        intro n1 n2 h F; subst h; rfl
      have hcomm_eq : m + 1 = 1 + m := Nat.add_comm m 1
      rw [hcast_cube (m + 1) (1 + m) hcomm_eq]
      have hpack_eq : (fun z : Fin (1 + m) → Bool =>
            finSum (fun t : Fin (w * w) =>
              robpMatKron (robpk_walshTransferProd P (fun i => z (Fin.cast hcomm_eq i)))
                          (robpk_walshTransferProd P (fun i => z (Fin.cast hcomm_eq i))) (pairFin a b) t *
                bsign (xor (P.accept (fstFin t)) (P.accept (sndFin t))))) =
          (fun z : Fin (1 + m) → Bool =>
            finSum (fun t : Fin (w * w) =>
              robpMatKron (robpk_walshTransferProd P (packHead z))
                          (robpk_walshTransferProd P (packHead z)) (pairFin a b) t *
                bsign (xor (P.accept (fstFin t)) (P.accept (sndFin t))))) := rfl
      have happ_eta : ∀ z : Fin (1 + m) → Bool,
          appendVec (splitLeft (m := 1) (n := m) z) (splitRight (m := 1) (n := m) z) = z := by
        intro z; funext i; unfold appendVec splitLeft splitRight Fin.castAdd Fin.natAdd
        by_cases hi : i.val < 1
        · simp only [hi, ↓reduceDIte]; congr 1
        · simp only [hi, ↓reduceDIte]; congr 1; ext; dsimp; omega
      have hrew_app : (fun z : Fin (1 + m) → Bool =>
            finSum (fun t : Fin (w * w) =>
              robpMatKron (robpk_walshTransferProd P (packHead z))
                          (robpk_walshTransferProd P (packHead z)) (pairFin a b) t *
                bsign (xor (P.accept (fstFin t)) (P.accept (sndFin t))))) =
          (fun z : Fin (1 + m) → Bool =>
            finSum (fun t : Fin (w * w) =>
              robpMatKron (robpk_walshTransferProd P (packHead (appendVec (splitLeft (m := 1) (n := m) z) (splitRight (m := 1) (n := m) z))))
                          (robpk_walshTransferProd P (packHead (appendVec (splitLeft (m := 1) (n := m) z) (splitRight (m := 1) (n := m) z)))) (pairFin a b) t *
                bsign (xor (P.accept (fstFin t)) (P.accept (sndFin t))))) :=
        funext fun z => by rw [happ_eta z]
      rw [hpack_eq, hrew_app]
      rw [cubeSum_appendVec (m := 1) (n := m) (fun u yt =>
        finSum (fun t : Fin (w * w) =>
          robpMatKron (robpk_walshTransferProd P (packHead (appendVec u yt)))
                      (robpk_walshTransferProd P (packHead (appendVec u yt))) (pairFin a b) t *
            bsign (xor (P.accept (fstFin t)) (P.accept (sndFin t)))))]
      have hhead_sum : ∀ (G : (Fin 1 → Bool) → Int),
          cubeSum G = G (fun _ => false) + G (fun _ => true) := by
        intro G
        simp only [cubeSum]
        have hf : bsnoc (fun k : Fin 0 => k.elim0) false = fun _ : Fin 1 => false := by
          funext i; unfold bsnoc; simp
        have ht : bsnoc (fun k : Fin 0 => k.elim0) true = fun _ : Fin 1 => true := by
          funext i; unfold bsnoc; simp
        rw [hf, ht]
      rw [hhead_sum, ← cubeSum_add]
      have hstep_pt : ∀ yt : Fin m → Bool,
          finSum (fun t : Fin (w * w) =>
            robpMatKron (robpk_walshTransferProd P (packHead (appendVec (fun _ => false) yt)))
                        (robpk_walshTransferProd P (packHead (appendVec (fun _ => false) yt)))
                        (pairFin a b) t *
              bsign (xor (P.accept (fstFin t)) (P.accept (sndFin t)))) +
          finSum (fun t : Fin (w * w) =>
            robpMatKron (robpk_walshTransferProd P (packHead (appendVec (fun _ => true) yt)))
                        (robpk_walshTransferProd P (packHead (appendVec (fun _ => true) yt)))
                        (pairFin a b) t *
              bsign (xor (P.accept (fstFin t)) (P.accept (sndFin t)))) =
          2 * (finSum (fun t : Fin (w * w) =>
                robpMatKron (robpk_walshTransferProd (robpk_dropFirst P) yt)
                            (robpk_walshTransferProd (robpk_dropFirst P) yt)
                  (pairFin (P.step ⟨0, Nat.succ_pos m⟩ false a) (P.step ⟨0, Nat.succ_pos m⟩ false b)) t *
                  bsign (xor (P.accept (fstFin t)) (P.accept (sndFin t)))) +
               finSum (fun t : Fin (w * w) =>
                robpMatKron (robpk_walshTransferProd (robpk_dropFirst P) yt)
                            (robpk_walshTransferProd (robpk_dropFirst P) yt)
                  (pairFin (P.step ⟨0, Nat.succ_pos m⟩ true a) (P.step ⟨0, Nat.succ_pos m⟩ true b)) t *
                  bsign (xor (P.accept (fstFin t)) (P.accept (sndFin t))))) := by
        intro yt
        rw [← finSum_add, ← finSum_add, ← finSum_mul_left]
        apply finSum_congr; intro t
        have htail_eq : ∀ bit : Bool,
            (fun j : Fin m => packHead (appendVec (fun _ : Fin 1 => bit) yt) j.succ) = yt := by
          intro bit; funext j; unfold packHead appendVec
          have h1 : ¬ (j.succ.val < 1) := by simp
          simp only [h1, ↓reduceDIte]; congr 1
        have h0_eq : ∀ bit : Bool,
            packHead (appendVec (fun _ : Fin 1 => bit) yt) ⟨0, Nat.succ_pos m⟩ = bit := by
          intro bit; unfold packHead appendVec; simp
        unfold robpMatKron
        simp only [fstFin_pairFin, sndFin_pairFin]
        rw [robpk_walshTransferProd_head_split P _ a (fstFin t),
            robpk_walshTransferProd_head_split P _ b (sndFin t),
            robpk_walshTransferProd_head_split P _ a (fstFin t),
            robpk_walshTransferProd_head_split P _ b (sndFin t),
            htail_eq false, htail_eq true, h0_eq false, h0_eq true]
        have hbf : bsign false = (1 : Int) := rfl
        have hbt : bsign true = (-1 : Int) := rfl
        rw [hbf, hbt]; poly_ring_r
      simp only [hstep_pt, cubeSum_mul_left, cubeSum_add]
      have hmatch : ∀ a' b' : Fin w,
          cubeSum (fun yt : Fin m → Bool =>
            finSum (fun t : Fin (w * w) =>
              robpMatKron (robpk_walshTransferProd (robpk_dropFirst P) yt)
                          (robpk_walshTransferProd (robpk_dropFirst P) yt)
                (pairFin a' b') t *
                bsign (xor (P.accept (fstFin t)) (P.accept (sndFin t))))) =
          robpk_suffixQuadMat (robpk_dropFirst P) a' b' := by
        intro a' b'
        rw [robpk_suffixQuadMat_spec (robpk_dropFirst P) a' b']
        have h1 : ∀ t : Fin (w * w),
            robpk_doubledMargProd (robpk_dropFirst P) (pairFin a' b') t *
              bsign (xor ((robpk_dropFirst P).accept (fstFin t)) ((robpk_dropFirst P).accept (sndFin t))) =
            cubeSum (fun yt : Fin m → Bool =>
              robpMatKron (robpk_walshTransferProd (robpk_dropFirst P) yt)
                          (robpk_walshTransferProd (robpk_dropFirst P) yt)
                (pairFin a' b') t *
                bsign (xor (P.accept (fstFin t)) (P.accept (sndFin t)))) := by
          intro t; rw [robpk_doubledMargProd_entry, cubeSum_mul_right]; rfl
        rw [finSum_congr h1, ← robpk_cubeSum_finSum_comm]
      rw [hmatch, hmatch]
      rfl

/-- **`O(n w^2)` Rank-1 Quadratic-Form Marginalization Theorem (`robpk_doubled_marginal_eq_quad_form`)**:
    writing `u_a = (robpk_walshTransferProd P.takePrefix y_pref)_{start, a}` for the `w`-entry
    prefix Walsh state vector and `V = robpk_suffixQuadMat P.dropPrefix` for the `O(m w^2)`
    backward-computed suffix Gram matrix,
    `∑_{y_suff} W(P, y_pref ++ y_suff)^2 = ∑_{a, b} u_a * u_b * V[a, b]`. -/
theorem robpk_doubled_marginal_eq_quad_form {k m w : Nat}
    (P : ROBP (k + m) w) (y_pref : Fin k → Bool) :
    cubeSum (fun y_suff : Fin m → Bool =>
      boolWalshInt P.eval (appendVec y_pref y_suff) *
        boolWalshInt P.eval (appendVec y_pref y_suff)) =
      finSum (fun a : Fin w => finSum (fun b : Fin w =>
        robpk_walshTransferProd P.takePrefix y_pref P.start a *
          robpk_walshTransferProd P.takePrefix y_pref P.start b *
          robpk_suffixQuadMat P.dropPrefix a b)) := by
  rw [robpk_doubled_transfer_marginal_exact P y_pref]
  have h1 : finSum (fun t : Fin (w * w) =>
      matMul (robpk_doubledFixedProd P.takePrefix y_pref)
             (robpk_doubledMargProd P.dropPrefix) (pairFin P.start P.start) t *
        bsign (xor (P.accept (fstFin t)) (P.accept (sndFin t)))) =
      finSum (fun mid : Fin (w * w) =>
        robpk_doubledFixedProd P.takePrefix y_pref (pairFin P.start P.start) mid *
          finSum (fun t : Fin (w * w) =>
            robpk_doubledMargProd P.dropPrefix mid t *
              bsign (xor (P.accept (fstFin t)) (P.accept (sndFin t))))) := by
    unfold matMul
    have hexp : ∀ t : Fin (w * w),
        finSum (fun mid : Fin (w * w) =>
          robpk_doubledFixedProd P.takePrefix y_pref (pairFin P.start P.start) mid *
            robpk_doubledMargProd P.dropPrefix mid t) *
          bsign (xor (P.accept (fstFin t)) (P.accept (sndFin t))) =
        finSum (fun mid : Fin (w * w) =>
          robpk_doubledFixedProd P.takePrefix y_pref (pairFin P.start P.start) mid *
            (robpk_doubledMargProd P.dropPrefix mid t *
              bsign (xor (P.accept (fstFin t)) (P.accept (sndFin t))))) := by
      intro t; rw [← finSum_mul_right]; apply finSum_congr; intro mid; poly_ring_r
    rw [finSum_congr hexp, finSum_comm]
    apply finSum_congr; intro mid; rw [finSum_mul_left]
  rw [h1, robpFinSum_prod]
  apply finSum_congr; intro a
  apply finSum_congr; intro b
  rw [robpk_doubledFixedProd_eq_kron, robpMatKron_pairFin, robpk_suffixQuadMat_spec P.dropPrefix a b]
  rfl

/-- Permuted-order corollary of `robpk_doubled_transfer_marginal_exact`: summing squared Walsh
    coefficients of `robpk_permEval P σ` over suffixes in `P`'s native wire order equals the
    same doubled transfer-matrix contraction. -/
theorem robpk_permuted_doubled_marginal_exact {k m w : Nat}
    (P : ROBP (k + m) w) (σ σ_inv : Fin (k + m) → Fin (k + m))
    (hL : ∀ i, σ_inv (σ i) = i) (hR : ∀ i, σ (σ_inv i) = i)
    (y_pref : Fin k → Bool) :
    cubeSum (fun y_suff : Fin m → Bool =>
      let y : Fin (k + m) → Bool := fun i => appendVec y_pref y_suff (σ_inv i)
      boolWalshInt (robpk_permEval P σ) y * boolWalshInt (robpk_permEval P σ) y) =
      finSum (fun t : Fin (w * w) =>
        matMul (robpk_doubledFixedProd P.takePrefix y_pref)
               (robpk_doubledMargProd P.dropPrefix)
               (pairFin P.start P.start) t *
          bsign (xor (P.accept (fstFin t)) (P.accept (sndFin t)))) := by
  have hcongr : ∀ y_suff : Fin m → Bool,
      boolWalshInt (robpk_permEval P σ) (fun i => appendVec y_pref y_suff (σ_inv i)) =
        boolWalshInt P.eval (appendVec y_pref y_suff) := by
    intro y_suff
    rw [robpk_permuted_walsh_eq_transfer_prod P σ σ_inv hL hR,
        robpk_walsh_eq_transfer_prod]
    have hcomp : (fun i : Fin (k + m) => appendVec y_pref y_suff (σ_inv (σ i))) =
        appendVec y_pref y_suff := funext fun i => by rw [hL i]
    rw [hcomp]
  simp only [hcongr]
  exact robpk_doubled_transfer_marginal_exact P y_pref

/-- Non-negativity of every prefix Walsh marginal. -/
theorem robpk_doubled_marginal_nonneg {k m w : Nat}
    (P : ROBP (k + m) w) (y_pref : Fin k → Bool) :
    0 ≤ finSum (fun t : Fin (w * w) =>
          matMul (robpk_doubledFixedProd P.takePrefix y_pref)
                 (robpk_doubledMargProd P.dropPrefix)
                 (pairFin P.start P.start) t *
            bsign (xor (P.accept (fstFin t)) (P.accept (sndFin t)))) := by
  rw [← robpk_doubled_transfer_marginal_exact P y_pref]
  have hnn : le (0 : Int) (cubeSum (fun y_suff : Fin m → Bool =>
      boolWalshInt P.eval (appendVec y_pref y_suff) *
        boolWalshInt P.eval (appendVec y_pref y_suff))) :=
    robpk_cubeSum_nonneg (fun y_suff => mul_self_nonneg _)
  rcases hnn with hlt | heq
  · exact Int.le_of_lt hlt
  · exact Int.le_of_eq heq

-- 3-Forrelation exact rational importance sampling and denominator cancellation

/-- Exact Fourier sampling probability `P_1(y) = W(f_1, y)^2 / 2^{2n}` in `robpk_Rat`. -/
def robpk_3forrProb {n : Nat} (f1 : (Fin n → Bool) → Bool) (y : Fin n → Bool) : robpk_Rat :=
  robpk_ratDiv (boolWalshInt f1 y * boolWalshInt f1 y) ((2 ^ (2 * n) : Nat) : Int)
    (Int.ne_of_gt (Int.natCast_pos.mpr (Nat.two_pow_pos (2 * n))))

/-- Exact importance estimator `Z(y) = (-1)^{f_2(y)} * W(f_3, y) / W(f_1, y)` on the support
    `W(f_1, y) ≠ 0`, and `0` outside the support (zero division by zero). -/
def robpk_3forrImportanceEst {n : Nat} (f1 f2 f3 : (Fin n → Bool) → Bool)
    (y : Fin n → Bool) : robpk_Rat :=
  if h : boolWalshInt f1 y = 0 then 0
  else robpk_ratDiv (bsign (f2 y) * boolWalshInt f3 y) (boolWalshInt f1 y) h

theorem robpk_3forrProb_nonneg {n : Nat} (f1 : (Fin n → Bool) → Bool) (y : Fin n → Bool) :
    le (0 : robpk_Rat) (robpk_3forrProb f1 y) :=
  robpk_ratDiv_nonneg (robpk_int_mul_self_nonneg _) (Int.natCast_pos.mpr (Nat.two_pow_pos (2 * n)))

-- Sequential bit-by-bit conditional marginals and the exact telescoping chain rule

/-- Prefix-suffix join `y_pref ++ y_suff : Fin n → Bool` for `k ≤ n`. -/
def robpk_joinPrefix {n k : Nat} (hk : k ≤ n) (y_pref : Fin k → Bool)
    (y_suff : Fin (n - k) → Bool) : Fin n → Bool :=
  fun i => appendVec y_pref y_suff ⟨i.val, by omega⟩

/-- Length-`k` prefix of `y : Fin n → Bool`. -/
def robpk_prefixOf {n : Nat} (y : Fin n → Bool) (k : Nat) (hk : k ≤ n) : Fin k → Bool :=
  fun i => y ⟨i.val, by omega⟩

/-- `O(n w^2)` quadratic-form prefix marginal `M_k(y_pref) = ∑_{a, b} u_a u_b V[a, b]` of
    `P : ROBP n w` at prefix length `k ≤ n`, with `u` the prefix Walsh transfer row and `V` the
    backward-computed suffix Gram matrix of `P` viewed as an ROBP on `k + (n - k)` bits. -/
def robpk_quadPrefixMarginal {n w : Nat} (P : ROBP n w) (k : Nat) (hk : k ≤ n)
    (y_pref : Fin k → Bool) : Int :=
  let Q : ROBP (k + (n - k)) w := P.castLen (by omega)
  finSum (fun a : Fin w => finSum (fun b : Fin w =>
    robpk_walshTransferProd Q.takePrefix y_pref Q.start a *
      robpk_walshTransferProd Q.takePrefix y_pref Q.start b *
      robpk_suffixQuadMat Q.dropPrefix a b))

theorem robpk_boolWalshInt_castLen {n1 n2 w : Nat} (h : n1 = n2) (P : ROBP n1 w)
    (α : Fin n2 → Bool) :
    boolWalshInt (P.castLen h).eval α = boolWalshInt P.eval (fun i => α ⟨i.val, h ▸ i.isLt⟩) := by
  subst h; rfl

/-- The quadratic-form prefix marginal is the suffix sum of squared Walsh coefficients. -/
theorem robpk_quadPrefixMarginal_eq_cubeSum {n w : Nat} (P : ROBP n w) (k : Nat) (hk : k ≤ n)
    (y_pref : Fin k → Bool) :
    robpk_quadPrefixMarginal P k hk y_pref =
      cubeSum (fun y_suff : Fin (n - k) → Bool =>
        boolWalshInt P.eval (robpk_joinPrefix hk y_pref y_suff) *
          boolWalshInt P.eval (robpk_joinPrefix hk y_pref y_suff)) := by
  unfold robpk_quadPrefixMarginal
  rw [← robpk_doubled_marginal_eq_quad_form (P.castLen (by omega : n = k + (n - k))) y_pref]
  simp only [robpk_boolWalshInt_castLen]
  rfl

theorem robpk_cubeSum_castLen {R : Type} [CommRingOps R] {N n : Nat} (h : N = n)
    (G : (Fin n → Bool) → R) :
    cubeSum (fun s : Fin N → Bool => G (fun i => s ⟨i.val, h ▸ i.isLt⟩)) = cubeSum G := by
  subst h; rfl

theorem robpk_cubeSum_of_eq_zero {R : Type} [CommRingOps R] {N : Nat} (h : N = 0)
    (G : (Fin N → Bool) → R) (s0 : Fin N → Bool) : cubeSum G = G s0 := by
  subst h
  show G (fun k => k.elim0) = G s0
  congr 1; funext i; exact i.elim0

/-- Prepend a first bit `b` to `s : Fin N → Bool`. -/
def robpk_bcons {N : Nat} (b : Bool) (s : Fin N → Bool) : Fin (N + 1) → Bool :=
  fun i => if h : i.val = 0 then b else s ⟨i.val - 1, by omega⟩

private theorem robpk_bcons_bsnoc {N : Nat} (b c : Bool) (s : Fin N → Bool) :
    robpk_bcons b (bsnoc s c) = bsnoc (robpk_bcons b s) c := by
  funext i
  unfold robpk_bcons bsnoc
  by_cases h0 : i.val = 0
  · simp [h0]
  · by_cases h1 : i.val < N + 1
    · have h2 : i.val - 1 < N := by omega
      simp only [h0, h1, h2, ↓reduceDIte]
    · have h2 : ¬ i.val - 1 < N := by omega
      simp only [h0, h1, h2, ↓reduceDIte]

/-- First-bit splitting of `cubeSum` (the definition splits on the last bit). -/
theorem robpk_cubeSum_bcons {R : Type} [CommRingOps R] :
    {N : Nat} → (G : (Fin (N + 1) → Bool) → R) →
    cubeSum G = cubeSum (fun s => G (robpk_bcons false s)) + cubeSum (fun s => G (robpk_bcons true s))
  | 0, G => by
      have hb : ∀ b : Bool, bsnoc (fun k : Fin 0 => k.elim0) b = robpk_bcons b (fun k => k.elim0) := by
        intro b; funext i
        simp [bsnoc, robpk_bcons]
      show G (bsnoc _ false) + G (bsnoc _ true) = G (robpk_bcons false _) + G (robpk_bcons true _)
      rw [hb, hb]
  | N + 1, G => by
      show cubeSum (fun x => G (bsnoc x false)) + cubeSum (fun x => G (bsnoc x true)) =
        (cubeSum (fun s => G (robpk_bcons false (bsnoc s false))) +
          cubeSum (fun s => G (robpk_bcons false (bsnoc s true)))) +
        (cubeSum (fun s => G (robpk_bcons true (bsnoc s false))) +
          cubeSum (fun s => G (robpk_bcons true (bsnoc s true))))
      rw [robpk_cubeSum_bcons (fun x => G (bsnoc x false)),
        robpk_cubeSum_bcons (fun x => G (bsnoc x true))]
      simp only [robpk_bcons_bsnoc]
      poly_ring_r

theorem robpk_cubeSum_bcons_cast {R : Type} [CommRingOps R] {N N' : Nat} (h : N = N' + 1)
    (G : (Fin N → Bool) → R) :
    cubeSum G =
      cubeSum (fun s : Fin N' → Bool =>
        G (fun i => robpk_bcons false s ⟨i.val, by rw [← h]; exact i.isLt⟩)) +
      cubeSum (fun s : Fin N' → Bool =>
        G (fun i => robpk_bcons true s ⟨i.val, by rw [← h]; exact i.isLt⟩)) := by
  subst h; exact robpk_cubeSum_bcons G

private theorem robpk_joinPrefix_bcons {n k : Nat} (hk : k + 1 ≤ n) (y_pref : Fin k → Bool)
    (b : Bool) (s : Fin (n - (k + 1)) → Bool) (h : n - k = n - (k + 1) + 1) :
    robpk_joinPrefix (Nat.le_of_succ_le hk) y_pref
        (fun i => robpk_bcons b s ⟨i.val, by rw [← h]; exact i.isLt⟩) =
      robpk_joinPrefix hk (bsnoc y_pref b) s := by
  funext i
  unfold robpk_joinPrefix appendVec robpk_bcons bsnoc
  by_cases h1 : i.val < k
  · have h2 : i.val < k + 1 := by omega
    simp only [h1, h2, ↓reduceDIte]
  · by_cases h2 : i.val < k + 1
    · have h3 : i.val - k = 0 := by omega
      simp only [h1, h2, h3, ↓reduceDIte]
    · have h3 : ¬ i.val - k = 0 := by omega
      simp only [h1, h2, h3, ↓reduceDIte]
      congr 1

/-- Root normalization `M_0 = 2^{2n}` (Parseval). -/
theorem robpk_quadPrefixMarginal_zero {n w : Nat} (P : ROBP n w) (y0 : Fin 0 → Bool) :
    robpk_quadPrefixMarginal P 0 (Nat.zero_le n) y0 = (2 ^ (2 * n) : Int) := by
  rw [robpk_quadPrefixMarginal_eq_cubeSum, ← walsh_parseval_int P.eval,
    ← robpk_cubeSum_castLen (Nat.sub_zero n)]
  congr 1

/-- Leaf exactness `M_n(y) = W(P, y)^2`. -/
theorem robpk_quadPrefixMarginal_full {n w : Nat} (P : ROBP n w) (y : Fin n → Bool) :
    robpk_quadPrefixMarginal P n (Nat.le_refl n) y = boolWalshInt P.eval y * boolWalshInt P.eval y := by
  rw [robpk_quadPrefixMarginal_eq_cubeSum,
    robpk_cubeSum_of_eq_zero (Nat.sub_self n) _ (fun i => absurd i.isLt (by omega))]
  have hj : robpk_joinPrefix (Nat.le_refl n) y (fun i => absurd i.isLt (by omega)) = y := by
    funext i
    unfold robpk_joinPrefix appendVec
    simp only [i.isLt, ↓reduceDIte]
  rw [hj]

/-- Exact binary splitting (law of total marginal) `M_k(y) = M_{k+1}(y 0) + M_{k+1}(y 1)`. -/
theorem robpk_quadPrefixMarginal_split {n w : Nat} (P : ROBP n w) (k : Nat) (hk : k + 1 ≤ n)
    (y_pref : Fin k → Bool) :
    robpk_quadPrefixMarginal P k (Nat.le_of_succ_le hk) y_pref =
      robpk_quadPrefixMarginal P (k + 1) hk (bsnoc y_pref false) +
        robpk_quadPrefixMarginal P (k + 1) hk (bsnoc y_pref true) := by
  have h : n - k = n - (k + 1) + 1 := by omega
  rw [robpk_quadPrefixMarginal_eq_cubeSum, robpk_quadPrefixMarginal_eq_cubeSum,
    robpk_quadPrefixMarginal_eq_cubeSum, robpk_cubeSum_bcons_cast h]
  simp only [robpk_joinPrefix_bcons hk y_pref _ _ h]

/-- Every prefix marginal is non-negative. -/
theorem robpk_quadPrefixMarginal_nonneg {n w : Nat} (P : ROBP n w) (k : Nat) (hk : k ≤ n)
    (y_pref : Fin k → Bool) : 0 ≤ robpk_quadPrefixMarginal P k hk y_pref := by
  rw [robpk_quadPrefixMarginal_eq_cubeSum]
  have hnn := robpk_cubeSum_nonneg (R := Int) (fun y_suff : Fin (n - k) → Bool =>
    mul_self_nonneg (boolWalshInt P.eval (robpk_joinPrefix hk y_pref y_suff)))
  rcases hnn with hlt | heq
  · exact Int.le_of_lt hlt
  · exact Int.le_of_eq heq

/-- Conditional bit probability `Pr[y_k = b | y_{<k} = y_pref] = M_{k+1}(y_pref b) / M_k(y_pref)`,
    set to `0` off the support `M_k(y_pref) = 0`. -/
def robpk_condBitProb {n w : Nat} (P : ROBP n w) (k : Nat) (hk : k + 1 ≤ n)
    (y_pref : Fin k → Bool) (b : Bool) : robpk_Rat :=
  if h : robpk_quadPrefixMarginal P k (Nat.le_of_succ_le hk) y_pref = 0 then 0
  else robpk_ratDiv (robpk_quadPrefixMarginal P (k + 1) hk (bsnoc y_pref b))
    (robpk_quadPrefixMarginal P k (Nat.le_of_succ_le hk) y_pref) h

/-- Sequential sampler's `k`-th factor along `y`: `Pr[y_k | y_{<k}]`. -/
def robpk_seqCondBitProb {n w : Nat} (P : ROBP n w) (k : Nat) (hk : k + 1 ≤ n)
    (y : Fin n → Bool) : robpk_Rat :=
  robpk_condBitProb P k hk (robpk_prefixOf y k (Nat.le_of_succ_le hk)) (y ⟨k, hk⟩)

private theorem robpk_ratOfInt_ne_zero {a : Int} (ha : a ≠ 0) : robpk_ratOfInt a ≠ 0 := by
  intro h0; have heq := Quotient.exact h0
  change a * 1 = 0 * 1 at heq; omega

private theorem robpk_ratDiv_zero_left (b : Int) (hb : b ≠ 0) : robpk_ratDiv 0 b hb = 0 := by
  rw [robpk_ratDiv_eq_mul_inv]
  show (0 : robpk_Rat) * _ = 0
  exact zero_mul _

private theorem robpk_ratDiv_self (b : Int) (hb : b ≠ 0) : robpk_ratDiv b b hb = 1 := by
  rw [robpk_ratDiv_eq_mul_inv]
  exact robpk_rat_mul_inv_cancel (robpk_ratOfInt_ne_zero hb)

/-- Each conditional bit distribution is non-negative and, on the support `M_k(y_pref) > 0`,
    sums to `1` over `b ∈ {false, true}`. -/
theorem robpk_seqCondBitProb_sum_one {n w : Nat} (P : ROBP n w) (k : Nat) (hk : k + 1 ≤ n)
    (y_pref : Fin k → Bool) :
    le 0 (robpk_condBitProb P k hk y_pref false) ∧
    le 0 (robpk_condBitProb P k hk y_pref true) ∧
    (0 < robpk_quadPrefixMarginal P k (Nat.le_of_succ_le hk) y_pref →
      robpk_condBitProb P k hk y_pref false + robpk_condBitProb P k hk y_pref true = 1) := by
  have hnn : ∀ b, le 0 (robpk_condBitProb P k hk y_pref b) := by
    intro b
    unfold robpk_condBitProb
    by_cases h : robpk_quadPrefixMarginal P k (Nat.le_of_succ_le hk) y_pref = 0
    · simp only [h, ↓reduceDIte]; exact Or.inr rfl
    · simp only [h, ↓reduceDIte]
      have hpos : 0 < robpk_quadPrefixMarginal P k (Nat.le_of_succ_le hk) y_pref := by
        have := robpk_quadPrefixMarginal_nonneg P k (Nat.le_of_succ_le hk) y_pref; omega
      exact robpk_ratDiv_nonneg (robpk_quadPrefixMarginal_nonneg P (k + 1) hk _) hpos
  refine ⟨hnn false, hnn true, fun hpos => ?_⟩
  have h : robpk_quadPrefixMarginal P k (Nat.le_of_succ_le hk) y_pref ≠ 0 := by omega
  unfold robpk_condBitProb
  simp only [h, ↓reduceDIte]
  rw [robpk_ratDiv_eq_mul_inv, robpk_ratDiv_eq_mul_inv]
  have hc := robpk_rat_mul_inv_cancel (robpk_ratOfInt_ne_zero h)
  generalize robpk_ratInv (robpk_ratOfInt (robpk_quadPrefixMarginal P k (Nat.le_of_succ_le hk) y_pref)) = X at hc ⊢
  rw [show ∀ A B : Int, robpk_ratOfInt A * X + robpk_ratOfInt B * X = robpk_ratOfInt (A + B) * X from
    fun A B => by rw [robpk_ratOfInt_add]; poly_ring_r,
    ← robpk_quadPrefixMarginal_split P k hk y_pref]
  exact hc

/-- Ordered product `∏_{k < n} f(k)` in `robpk_Rat`. -/
def robpk_ratFinProd : {n : Nat} → (Fin n → robpk_Rat) → robpk_Rat
  | 0, _ => 1
  | n + 1, f => robpk_ratFinProd (fun i : Fin n => f i.castSucc) * f (Fin.last n)

private theorem robpk_prefixOf_succ {n : Nat} (y : Fin n → Bool) (k : Nat) (hk : k + 1 ≤ n) :
    robpk_prefixOf y (k + 1) hk = bsnoc (robpk_prefixOf y k (Nat.le_of_succ_le hk)) (y ⟨k, hk⟩) := by
  funext i
  unfold robpk_prefixOf bsnoc
  by_cases h : i.val < k
  · simp only [h, ↓reduceDIte]
  · have hi : i.val = k := by omega
    simp only [h, ↓reduceDIte]
    congr 1; exact Fin.ext hi

private theorem robpk_two_pow_ne_zero (n : Nat) : ((2 ^ (2 * n) : Nat) : Int) ≠ 0 :=
  Int.ne_of_gt (Int.natCast_pos.mpr (Nat.two_pow_pos (2 * n)))

/-- Telescoping of the first `K` sequential factors: `∏_{k < K} Pr[y_k | y_{<k}] = M_K(y_{<K}) / 2^{2n}`. -/
theorem robpk_sequential_prefix_chain {n w : Nat} (P : ROBP n w) (y : Fin n → Bool) :
    ∀ (K : Nat) (hK : K ≤ n),
      robpk_ratFinProd (fun k : Fin K =>
          robpk_seqCondBitProb P k.val (Nat.lt_of_lt_of_le k.isLt hK) y) =
        robpk_ratDiv (robpk_quadPrefixMarginal P K hK (robpk_prefixOf y K hK))
          ((2 ^ (2 * n) : Nat) : Int) (robpk_two_pow_ne_zero n)
  | 0, _ => by
      rw [robpk_quadPrefixMarginal_zero]
      have hpow : (2 ^ (2 * n) : Int) = ((2 ^ (2 * n) : Nat) : Int) := by norm_cast
      rw [hpow, robpk_ratDiv_self]
      rfl
  | K + 1, hK => by
      have ih := robpk_sequential_prefix_chain P y K (Nat.le_of_succ_le hK)
      simp only [robpk_ratFinProd, Fin.val_castSucc, Fin.val_last]
      rw [ih]
      unfold robpk_seqCondBitProb robpk_condBitProb
      rw [robpk_prefixOf_succ y K hK]
      have hsplit := robpk_quadPrefixMarginal_split P K hK (robpk_prefixOf y K (Nat.le_of_succ_le hK))
      have hnn0 := robpk_quadPrefixMarginal_nonneg P (K + 1) hK
        (bsnoc (robpk_prefixOf y K (Nat.le_of_succ_le hK)) false)
      have hnn1 := robpk_quadPrefixMarginal_nonneg P (K + 1) hK
        (bsnoc (robpk_prefixOf y K (Nat.le_of_succ_le hK)) true)
      by_cases h : robpk_quadPrefixMarginal P K (Nat.le_of_succ_le hK)
          (robpk_prefixOf y K (Nat.le_of_succ_le hK)) = 0
      · simp only [h, ↓reduceDIte, mul_zero]
        have hz : robpk_quadPrefixMarginal P (K + 1) hK
            (bsnoc (robpk_prefixOf y K (Nat.le_of_succ_le hK)) (y ⟨K, hK⟩)) = 0 := by
          cases y ⟨K, hK⟩ <;> omega
        rw [hz, robpk_ratDiv_zero_left]
      · simp only [h, ↓reduceDIte]
        rw [robpk_ratDiv_eq_mul_inv, robpk_ratDiv_eq_mul_inv, robpk_ratDiv_eq_mul_inv]
        have hc := robpk_rat_mul_inv_cancel (robpk_ratOfInt_ne_zero h)
        generalize robpk_ratOfInt (robpk_quadPrefixMarginal P K (Nat.le_of_succ_le hK)
          (robpk_prefixOf y K (Nat.le_of_succ_le hK))) = a at hc ⊢
        calc a * robpk_ratInv (robpk_ratOfInt ((2 ^ (2 * n) : Nat) : Int)) *
              (robpk_ratOfInt (robpk_quadPrefixMarginal P (K + 1) hK
                (bsnoc (robpk_prefixOf y K (Nat.le_of_succ_le hK)) (y ⟨K, hK⟩))) *
                robpk_ratInv a)
            = robpk_ratOfInt (robpk_quadPrefixMarginal P (K + 1) hK
                (bsnoc (robpk_prefixOf y K (Nat.le_of_succ_le hK)) (y ⟨K, hK⟩))) *
                robpk_ratInv (robpk_ratOfInt ((2 ^ (2 * n) : Nat) : Int)) *
                (a * robpk_ratInv a) := by poly_ring_r
          _ = _ := by rw [hc, mul_one]

/-- **Exact `n`-Step Telescoping Chain-Rule Theorem (`robpk_sequential_sampler_chain_rule`)**:
    for every `P : ROBP n w` and every `y : Fin n → Bool`, the product over `k < n` of the
    sequential conditional bit probabilities `Pr[y_k | y_{<k}] = M_{k+1} / M_k` (each computed
    from `O(w^2)` quadratic-form prefix marginals) equals `P_1(y) = W(P, y)^2 / 2^{2n}` exactly in
    `robpk_Rat`. Off the support no division by zero occurs: if some `M_k(y_{<k}) = 0` then
    `M_n(y) = W(P, y)^2 = 0` by monotonicity, and both sides vanish. -/
theorem robpk_sequential_sampler_chain_rule {n w : Nat} (P : ROBP n w) (y : Fin n → Bool) :
    robpk_ratFinProd (fun k : Fin n => robpk_seqCondBitProb P k.val k.isLt y) =
      robpk_3forrProb P.eval y := by
  rw [robpk_sequential_prefix_chain P y n (Nat.le_refl n)]
  have hy : robpk_prefixOf y n (Nat.le_refl n) = y := rfl
  rw [hy, robpk_quadPrefixMarginal_full]
  rfl

/-- Permuted-ROBP corollary: for the permuted program `robpk_permEval P σ`, sampling `y` in
    `P`'s native wire order (`y ∘ σ`) bit by bit reproduces `P_1(y) = W(robpk_permEval P σ, y)^2 / 2^{2n}`. -/
theorem robpk_permuted_sequential_sampler_chain_rule {n w : Nat}
    (P : ROBP n w) (σ σ_inv : Fin n → Fin n)
    (hL : ∀ i, σ_inv (σ i) = i) (hR : ∀ i, σ (σ_inv i) = i)
    (y : Fin n → Bool) :
    robpk_ratFinProd (fun k : Fin n => robpk_seqCondBitProb P k.val k.isLt (fun i => y (σ i))) =
      robpk_3forrProb (robpk_permEval P σ) y := by
  rw [robpk_sequential_sampler_chain_rule]
  have hW : boolWalshInt (robpk_permEval P σ) y = boolWalshInt P.eval (fun i => y (σ i)) := by
    rw [robpk_permuted_walsh_eq_transfer_prod P σ σ_inv hL hR, robpk_walsh_eq_transfer_prod]
  unfold robpk_3forrProb
  simp only [hW]

/-- Exact normalization `∑_y P_1(y) = 1` in `robpk_Rat`. -/
theorem robpk_3forr_importance_prob_sum_eq_one {n : Nat} (f1 : (Fin n → Bool) → Bool) :
    cubeSum (robpk_3forrProb f1) = (1 : robpk_Rat) := by
  have h2pos : (0 : Int) < ((2 ^ (2 * n) : Nat) : Int) := Int.natCast_pos.mpr (Nat.two_pow_pos (2 * n))
  have h2ne : ((2 ^ (2 * n) : Nat) : Int) ≠ 0 := Int.ne_of_gt h2pos
  have hrew : ∀ y : Fin n → Bool,
      robpk_3forrProb f1 y =
        robpk_ratInv (robpk_ratOfInt ((2 ^ (2 * n) : Nat) : Int)) *
          robpk_ratOfInt (boolWalshInt f1 y * boolWalshInt f1 y) := by
    intro y; unfold robpk_3forrProb
    rw [robpk_ratDiv_eq_mul_inv _ _ h2ne, mul_comm]
  have hsum : cubeSum (robpk_3forrProb f1) =
      robpk_ratInv (robpk_ratOfInt ((2 ^ (2 * n) : Nat) : Int)) *
        robpk_ratOfInt (cubeSum (fun y => boolWalshInt f1 y * boolWalshInt f1 y)) := by
    have hfun : robpk_3forrProb f1 = fun y =>
        robpk_ratInv (robpk_ratOfInt ((2 ^ (2 * n) : Nat) : Int)) *
          robpk_ratOfInt (boolWalshInt f1 y * boolWalshInt f1 y) := funext hrew
    rw [hfun, cubeSum_mul_left]
    congr 1
    have hcast : ∀ (v : Nat) (F : (Fin v → Bool) → Int),
        cubeSum (fun y => robpk_ratOfInt (F y)) = robpk_ratOfInt (cubeSum F) := by
      intro v F; induction v with
      | zero => rfl
      | succ v' ih' =>
          simp only [cubeSum]
          rw [ih' (fun y => F (bsnoc y false)), ih' (fun y => F (bsnoc y true)), robpk_ratOfInt_add]
    exact hcast n (fun y => boolWalshInt f1 y * boolWalshInt f1 y)
  rw [hsum, walsh_parseval_int f1]
  have hpow : (2 ^ (2 * n) : Int) = ((2 ^ (2 * n) : Nat) : Int) := by norm_cast
  rw [hpow, mul_comm]
  have hneQ : robpk_ratOfInt ((2 ^ (2 * n) : Nat) : Int) ≠ 0 := by
    intro h0; have heq := Quotient.exact h0; change ((2 ^ (2 * n) : Nat) : Int) * 1 = 0 * 1 at heq; omega
  exact robpk_rat_mul_inv_cancel hneQ

/-- **Exact `3`-Forrelation Importance-Sampling Expectation Theorem (`robpk_3forr_importance_expectation`)**:
    for ANY Boolean functions `f1, f2, f3 : (Fin n → Bool) → Bool`:
    1. In `robpk_Rat`, `∑_{y} P_1(y) * Z(y) = Phi_3(f1, f2, f3)` (with zero division by zero);
    2. In cleared integer form, restricting the Walsh sum to the support `boolWalshInt f1 y ≠ 0`
       equals `robpk_threeForrSum f1 f2 f3`. -/
theorem robpk_3forr_importance_expectation {n : Nat} (f1 f2 f3 : (Fin n → Bool) → Bool) :
    cubeSum (fun y => robpk_3forrProb f1 y * robpk_3forrImportanceEst f1 f2 f3 y) =
      robpk_threeForrRat f1 f2 f3 ∧
    cubeSum (fun y => if boolWalshInt f1 y = 0 then (0 : Int)
                      else boolWalshInt f1 y * bsign (f2 y) * boolWalshInt f3 y) =
      robpk_threeForrSum f1 f2 f3 := by
  have h2ne : ((2 ^ (2 * n) : Nat) : Int) ≠ 0 :=
    Int.ne_of_gt (Int.natCast_pos.mpr (Nat.two_pow_pos (2 * n)))
  have hsupp_int : cubeSum (fun y => if boolWalshInt f1 y = 0 then (0 : Int)
                      else boolWalshInt f1 y * bsign (f2 y) * boolWalshInt f3 y) =
      robpk_threeForrSum f1 f2 f3 := by
    rw [robpk_threeForrSum_eq_walsh_sum]
    congr 1; funext y
    by_cases h0 : boolWalshInt f1 y = 0
    · simp [h0]
    · simp [h0]
  refine ⟨?_, hsupp_int⟩
  have hpt : ∀ y : Fin n → Bool,
      robpk_3forrProb f1 y * robpk_3forrImportanceEst f1 f2 f3 y =
        robpk_ratInv (robpk_ratOfInt ((2 ^ (2 * n) : Nat) : Int)) *
          robpk_ratOfInt (boolWalshInt f1 y * bsign (f2 y) * boolWalshInt f3 y) := by
    intro y
    unfold robpk_3forrProb robpk_3forrImportanceEst
    by_cases h0 : boolWalshInt f1 y = 0
    · simp only [h0, ↓reduceDIte, mul_zero, Int.zero_mul]
      change (0 : robpk_Rat) = robpk_ratInv _ * 0
      rw [mul_zero]
    · simp only [h0, ↓reduceDIte]
      rw [robpk_ratDiv_eq_mul_inv _ _ h2ne, robpk_ratOfInt_mul]
      calc robpk_ratOfInt (boolWalshInt f1 y) * robpk_ratOfInt (boolWalshInt f1 y) *
             robpk_ratInv (robpk_ratOfInt ((2 ^ (2 * n) : Nat) : Int)) *
             robpk_ratDiv (bsign (f2 y) * boolWalshInt f3 y) (boolWalshInt f1 y) h0
          = robpk_ratInv (robpk_ratOfInt ((2 ^ (2 * n) : Nat) : Int)) *
              (robpk_ratOfInt (boolWalshInt f1 y) *
                (robpk_ratOfInt (boolWalshInt f1 y) *
                  robpk_ratDiv (bsign (f2 y) * boolWalshInt f3 y) (boolWalshInt f1 y) h0)) := by poly_ring_r
        _ = robpk_ratInv (robpk_ratOfInt ((2 ^ (2 * n) : Nat) : Int)) *
              (robpk_ratOfInt (boolWalshInt f1 y) *
                robpk_ratOfInt (bsign (f2 y) * boolWalshInt f3 y)) := by
              rw [robpk_ratDiv_mul_cancel _ _ h0]
        _ = robpk_ratInv (robpk_ratOfInt ((2 ^ (2 * n) : Nat) : Int)) *
              robpk_ratOfInt (boolWalshInt f1 y * bsign (f2 y) * boolWalshInt f3 y) := by
              rw [← robpk_ratOfInt_mul]; congr 2; poly_ring_r
  have hfun : (fun y => robpk_3forrProb f1 y * robpk_3forrImportanceEst f1 f2 f3 y) =
      (fun y => robpk_ratInv (robpk_ratOfInt ((2 ^ (2 * n) : Nat) : Int)) *
        robpk_ratOfInt (boolWalshInt f1 y * bsign (f2 y) * boolWalshInt f3 y)) := funext hpt
  rw [hfun, cubeSum_mul_left]
  have hcast : ∀ (v : Nat) (F : (Fin v → Bool) → Int),
      cubeSum (fun y => robpk_ratOfInt (F y)) = robpk_ratOfInt (cubeSum F) := by
    intro v F; induction v with
    | zero => rfl
    | succ v' ih' =>
        simp only [cubeSum]
        rw [ih' (fun y => F (bsnoc y false)), ih' (fun y => F (bsnoc y true)), robpk_ratOfInt_add]
  rw [hcast, ← robpk_threeForrSum_eq_walsh_sum]
  unfold robpk_threeForrRat
  rw [robpk_ratDiv_eq_mul_inv _ _ h2ne, mul_comm]

/-- **Exact `3`-Forrelation Second-Moment Cancellation Theorem (`robpk_3forr_importance_second_moment_le_one`)**:
    for ANY Boolean functions `f1, f2, f3 : (Fin n → Bool) → Bool`:
    1. Exact denominator cancellation:
       `∑_y P_1(y) * Z(y)^2 = 2^{-2n} * ∑_{y : W(f1, y) ≠ 0} W(f3, y)^2`;
    2. Exact unit upper bound:
       `le (cubeSum (fun y => P_1(y) * (Z(y) * Z(y)))) 1`;
    3. Exact cleared-integer form:
       `∑_{y : W(f1, y) ≠ 0} W(f3, y)^2 ≤ 2^{2n}`. -/
theorem robpk_3forr_importance_second_moment_le_one {n : Nat} (f1 f2 f3 : (Fin n → Bool) → Bool) :
    cubeSum (fun y => robpk_3forrProb f1 y * (robpk_3forrImportanceEst f1 f2 f3 y * robpk_3forrImportanceEst f1 f2 f3 y)) =
      robpk_ratDiv
        (cubeSum (fun y => if boolWalshInt f1 y = 0 then (0 : Int) else boolWalshInt f3 y * boolWalshInt f3 y))
        ((2 ^ (2 * n) : Nat) : Int)
        (Int.ne_of_gt (Int.natCast_pos.mpr (Nat.two_pow_pos (2 * n)))) ∧
    le (cubeSum (fun y => robpk_3forrProb f1 y * (robpk_3forrImportanceEst f1 f2 f3 y * robpk_3forrImportanceEst f1 f2 f3 y)))
       (1 : robpk_Rat) ∧
    cubeSum (fun y => if boolWalshInt f1 y = 0 then (0 : Int) else boolWalshInt f3 y * boolWalshInt f3 y) ≤
      (2 ^ (2 * n) : Int) := by
  have h2pos : (0 : Int) < ((2 ^ (2 * n) : Nat) : Int) := Int.natCast_pos.mpr (Nat.two_pow_pos (2 * n))
  have h2ne : ((2 ^ (2 * n) : Nat) : Int) ≠ 0 := Int.ne_of_gt h2pos
  have hpt : ∀ y : Fin n → Bool,
      robpk_3forrProb f1 y * (robpk_3forrImportanceEst f1 f2 f3 y * robpk_3forrImportanceEst f1 f2 f3 y) =
        robpk_ratInv (robpk_ratOfInt ((2 ^ (2 * n) : Nat) : Int)) *
          robpk_ratOfInt (if boolWalshInt f1 y = 0 then (0 : Int) else boolWalshInt f3 y * boolWalshInt f3 y) := by
    intro y
    unfold robpk_3forrProb robpk_3forrImportanceEst
    by_cases h0 : boolWalshInt f1 y = 0
    · simp only [h0, ↓reduceDIte, mul_zero]
      change (0 : robpk_Rat) = robpk_ratInv _ * 0
      rw [mul_zero]
    · simp only [h0, ↓reduceDIte]
      rw [robpk_ratDiv_eq_mul_inv _ _ h2ne, robpk_ratOfInt_mul]
      have hbf2 : bsign (f2 y) * bsign (f2 y) = 1 := by cases f2 y <;> rfl
      calc robpk_ratOfInt (boolWalshInt f1 y) * robpk_ratOfInt (boolWalshInt f1 y) *
             robpk_ratInv (robpk_ratOfInt ((2 ^ (2 * n) : Nat) : Int)) *
             (robpk_ratDiv (bsign (f2 y) * boolWalshInt f3 y) (boolWalshInt f1 y) h0 *
              robpk_ratDiv (bsign (f2 y) * boolWalshInt f3 y) (boolWalshInt f1 y) h0)
          = robpk_ratInv (robpk_ratOfInt ((2 ^ (2 * n) : Nat) : Int)) *
              ((robpk_ratOfInt (boolWalshInt f1 y) *
                 robpk_ratDiv (bsign (f2 y) * boolWalshInt f3 y) (boolWalshInt f1 y) h0) *
               (robpk_ratOfInt (boolWalshInt f1 y) *
                 robpk_ratDiv (bsign (f2 y) * boolWalshInt f3 y) (boolWalshInt f1 y) h0)) := by poly_ring_r
        _ = robpk_ratInv (robpk_ratOfInt ((2 ^ (2 * n) : Nat) : Int)) *
              (robpk_ratOfInt (bsign (f2 y) * boolWalshInt f3 y) *
               robpk_ratOfInt (bsign (f2 y) * boolWalshInt f3 y)) := by
              rw [robpk_ratDiv_mul_cancel _ _ h0]
        _ = robpk_ratInv (robpk_ratOfInt ((2 ^ (2 * n) : Nat) : Int)) *
              robpk_ratOfInt (boolWalshInt f3 y * boolWalshInt f3 y) := by
              rw [← robpk_ratOfInt_mul]
              congr 2
              calc (bsign (f2 y) * boolWalshInt f3 y) * (bsign (f2 y) * boolWalshInt f3 y)
                  = (bsign (f2 y) * bsign (f2 y)) * (boolWalshInt f3 y * boolWalshInt f3 y) := by poly_ring_r
                _ = boolWalshInt f3 y * boolWalshInt f3 y := by rw [hbf2, Int.one_mul]
  have hcast : ∀ (v : Nat) (F : (Fin v → Bool) → Int),
      cubeSum (fun y => robpk_ratOfInt (F y)) = robpk_ratOfInt (cubeSum F) := by
    intro v F; induction v with
    | zero => rfl
    | succ v' ih' =>
        simp only [cubeSum]
        rw [ih' (fun y => F (bsnoc y false)), ih' (fun y => F (bsnoc y true)), robpk_ratOfInt_add]
  have hsum_eq :
      cubeSum (fun y => robpk_3forrProb f1 y * (robpk_3forrImportanceEst f1 f2 f3 y * robpk_3forrImportanceEst f1 f2 f3 y)) =
        robpk_ratDiv
          (cubeSum (fun y => if boolWalshInt f1 y = 0 then (0 : Int) else boolWalshInt f3 y * boolWalshInt f3 y))
          ((2 ^ (2 * n) : Nat) : Int) h2ne := by
    have hfun : (fun y => robpk_3forrProb f1 y * (robpk_3forrImportanceEst f1 f2 f3 y * robpk_3forrImportanceEst f1 f2 f3 y)) =
        (fun y => robpk_ratInv (robpk_ratOfInt ((2 ^ (2 * n) : Nat) : Int)) *
          robpk_ratOfInt (if boolWalshInt f1 y = 0 then (0 : Int) else boolWalshInt f3 y * boolWalshInt f3 y)) := funext hpt
    rw [hfun, cubeSum_mul_left, hcast, robpk_ratDiv_eq_mul_inv _ _ h2ne, mul_comm]
  have hint_le : cubeSum (fun y => if boolWalshInt f1 y = 0 then (0 : Int) else boolWalshInt f3 y * boolWalshInt f3 y) ≤
      (2 ^ (2 * n) : Int) := by
    rw [← walsh_parseval_int f3]
    have hmono : le
        (cubeSum (fun y : Fin n → Bool => if boolWalshInt f1 y = 0 then (0 : Int) else boolWalshInt f3 y * boolWalshInt f3 y))
        (cubeSum (fun y : Fin n → Bool => boolWalshInt f3 y * boolWalshInt f3 y)) :=
      robpk_cubeSum_mono (R := Int) (fun y : Fin n → Bool => by
        by_cases h0 : boolWalshInt f1 y = 0
        · rw [ite_eq_left h0]; exact mul_self_nonneg _
        · rw [ite_eq_right h0]; exact le_refl _)
    rcases hmono with hlt | heq
    · exact Int.le_of_lt hlt
    · exact Int.le_of_eq heq
  refine ⟨hsum_eq, ?_, hint_le⟩
  rw [hsum_eq]
  have h1eq : (1 : robpk_Rat) = robpk_ratDiv ((2 ^ (2 * n) : Nat) : Int) ((2 ^ (2 * n) : Nat) : Int) h2ne := by
    rw [robpk_ratDiv_eq_mul_inv _ _ h2ne]
    have hneQ : robpk_ratOfInt ((2 ^ (2 * n) : Nat) : Int) ≠ 0 := by
      intro h0; have heq := Quotient.exact h0; change ((2 ^ (2 * n) : Nat) : Int) * 1 = 0 * 1 at heq; omega
    exact (robpk_rat_mul_inv_cancel hneQ).symm
  rw [h1eq, robpk_ratDiv_eq_mul_inv _ _ h2ne, robpk_ratDiv_eq_mul_inv _ _ h2ne]
  have hinv_pos : (0 : robpk_Rat) < robpk_ratInv (robpk_ratOfInt ((2 ^ (2 * n) : Nat) : Int)) :=
    robpk_ratInv_pos (robpk_ratOfInt_pos h2pos)
  have hnum_le : le (robpk_ratOfInt (cubeSum (fun y => if boolWalshInt f1 y = 0 then (0 : Int) else boolWalshInt f3 y * boolWalshInt f3 y)))
                    (robpk_ratOfInt ((2 ^ (2 * n) : Nat) : Int)) := by
    have hpow : (2 ^ (2 * n) : Int) = ((2 ^ (2 * n) : Nat) : Int) := by norm_cast
    rw [hpow] at hint_le
    rcases Int.lt_or_eq_of_le hint_le with hlt | heq
    · left; unfold robpk_ratOfInt; rw [robpk_ratMk_lt_iff]; dsimp only; omega
    · right; rw [heq]
  rw [mul_comm _ (robpk_ratInv _), mul_comm _ (robpk_ratInv _)]
  exact mul_le_mul_of_nonneg_left_ord (Or.inl hinv_pos) hnum_le

/-- **Exact `B`-Sample Weighted Chebyshev Concentration Bound for `3`-Forrelation
    (`robpk_3forr_chebyshev_sample_bound`)**:
    for ANY Boolean functions `f1, f2, f3 : (Fin n → Bool) → Bool`, any `B ≥ 1`, and any
    accuracy `ε : robpk_Rat`, the exact `P_1^{⊗ B}` probability of the bad event
    `(∑_{j=1}^B Z(y_j) - B * Phi_3)^2 ≥ (B * ε)^2` satisfies
    `B * ε^2 * Pr_{P_1^{⊗ B}}[bad] ≤ 1`. -/
theorem robpk_3forr_chebyshev_sample_bound {n B : Nat} (hB : 1 ≤ B)
    (f1 f2 f3 : (Fin n → Bool) → Bool) (ε : robpk_Rat) :
    let μ := robpk_threeForrRat f1 f2 f3
    let bad := fun ys : Fin B → (Fin n → Bool) =>
      let diff := finSum (fun j => robpk_3forrImportanceEst f1 f2 f3 (ys j) - μ)
      le ((intCast (B : Int) : robpk_Rat) * ε * ((intCast (B : Int) : robpk_Rat) * ε)) (diff * diff)
    let badProb := robpk_batchSum (R := robpk_Rat) (n := n) (B := B)
      (fun ys => if bad ys then robpk_batchWeight (robpk_3forrProb f1) ys else 0)
    le ((intCast (B : Int) : robpk_Rat) * (ε * ε) * badProb) (1 : robpk_Rat) := by
  intro μ bad badProb
  let p := robpk_3forrProb f1
  let Z := robpk_3forrImportanceEst f1 f2 f3
  let D : (Fin n → Bool) → robpk_Rat := fun y => Z y - μ
  have hp_sum : cubeSum p = (1 : robpk_Rat) := robpk_3forr_importance_prob_sum_eq_one f1
  have hp_nn : ∀ y, le (0 : robpk_Rat) (p y) := robpk_3forrProb_nonneg f1
  have hwt_nn_all : ∀ (k : Nat) (ys : Fin k → (Fin n → Bool)), le (0 : robpk_Rat) (robpk_batchWeight p ys) := by
    intro k; induction k with
    | zero => intro _; exact Or.inl LinearOrderedCommRing.zero_lt_one
    | succ k ih =>
        intro ys; unfold robpk_batchWeight; simp only [finProd]
        exact mul_nonneg (ih (fun j => ys j.castSucc)) (hp_nn (ys (Fin.last k)))
  have hmean : cubeSum (fun y => p y * D y) = (0 : robpk_Rat) := by
    have hrew : (fun y => p y * D y) = (fun y => p y * Z y + (-(μ * p y))) := by
      funext y; dsimp only [D]; poly_ring_r
    rw [hrew, cubeSum_add, cubeSum_neg, cubeSum_mul_left, hp_sum,
        (robpk_3forr_importance_expectation f1 f2 f3).1]
    dsimp only [μ]; poly_ring_r
  have hvar_le : le (cubeSum (fun y => p y * (D y * D y))) (1 : robpk_Rat) := by
    have hexp : (fun y => p y * (D y * D y)) =
        (fun y => p y * (Z y * Z y) + (-(intCast 2 * μ)) * (p y * Z y) + (μ * μ) * p y) := by
      funext y; dsimp only [D]
      have h2 : (intCast 2 : robpk_Rat) = 1 + 1 := by
        show natCast 2 = 1 + 1; simp only [natCast, zero_add]
      rw [h2]; poly_ring_r
    rw [hexp, cubeSum_add, cubeSum_add, cubeSum_mul_left, cubeSum_mul_left,
        hp_sum, (robpk_3forr_importance_expectation f1 f2 f3).1]
    have h2 : (intCast 2 : robpk_Rat) = 1 + 1 := by
      show natCast 2 = 1 + 1; simp only [natCast, zero_add]
    have hsimp : cubeSum (fun y => p y * (Z y * Z y)) + (-(intCast 2 * μ)) * μ + (μ * μ) * 1 =
        cubeSum (fun y => p y * (Z y * Z y)) - μ * μ := by
      rw [h2]; poly_ring_r
    rw [hsimp]
    have h2m := (robpk_3forr_importance_second_moment_le_one f1 f2 f3).2.1
    have hμ2 : le (0 : robpk_Rat) (μ * μ) := mul_self_nonneg μ
    rw [le_iff_sub_nonneg]
    have hrew2 : (1 : robpk_Rat) - (cubeSum (fun y => p y * (Z y * Z y)) - μ * μ) =
        ((1 : robpk_Rat) - cubeSum (fun y => p y * (Z y * Z y))) + μ * μ := by poly_ring_r
    rw [hrew2]
    exact add_nonneg ((le_iff_sub_nonneg _ _).mp h2m) hμ2
  -- Step 1: Pointwise Markov bound on `(∑_j D(ys_j))^2`
  let thresh : robpk_Rat := (intCast (B : Int) : robpk_Rat) * ε * ((intCast (B : Int) : robpk_Rat) * ε)
  have hpt : ∀ ys : Fin B → (Fin n → Bool),
      le (thresh * (if bad ys then robpk_batchWeight p ys else 0))
         (robpk_batchWeight p ys * (finSum (fun j => D (ys j)) * finSum (fun j => D (ys j)))) := by
    intro ys
    by_cases hbd : bad ys
    · simp only [hbd, ↓reduceIte]
      rw [mul_comm thresh]
      exact mul_le_mul_of_nonneg_left_ord (hwt_nn_all B ys) hbd
    · simp only [hbd, ↓reduceIte, mul_zero]
      exact mul_nonneg (hwt_nn_all B ys) (mul_self_nonneg _)
  have hmarkov := robpk_batchSum_mono hpt
  rw [robpk_batchSum_mul_left] at hmarkov
  -- Step 2: Apply polymorphic i.i.d. centered variance law
  have hiid := robpk_iid_centered_batch_sq p D hmean B
  have hnp1 : ∀ k : Nat, npow (1 : robpk_Rat) k = 1 := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => change npow (1 : robpk_Rat) k * 1 = 1; rw [ih, one_mul]
  rw [hp_sum, one_mul, hnp1, mul_one] at hiid
  rw [hiid] at hmarkov
  -- Step 3: Cancel `(B : robpk_Rat) > 0`
  have hBpos : (0 : robpk_Rat) < (intCast (B : Int) : robpk_Rat) := by
    rw [← robpk_ratOfInt_eq_intCast]; exact robpk_ratOfInt_pos (by omega)
  have hBinv_pos : (0 : robpk_Rat) < robpk_ratInv (intCast (B : Int) : robpk_Rat) :=
    robpk_ratInv_pos hBpos
  have hBne : (intCast (B : Int) : robpk_Rat) ≠ 0 := (ne_of_lt hBpos).symm
  have hcomb : le ((intCast (B : Int) : robpk_Rat) * ((intCast (B : Int) : robpk_Rat) * (ε * ε) * badProb))
                  ((intCast (B : Int) : robpk_Rat) * (1 : robpk_Rat)) := by
    have hL : (intCast (B : Int) : robpk_Rat) * ((intCast (B : Int) : robpk_Rat) * (ε * ε) * badProb) =
        thresh * badProb := by dsimp only [thresh]; poly_ring_r
    rw [hL]
    exact le_trans hmarkov (mul_le_mul_of_nonneg_left_ord (Or.inl hBpos) hvar_le)
  have hscaled := mul_le_mul_of_nonneg_left_ord (Or.inl hBinv_pos) hcomb
  rw [mul_one, ← mul_assoc, mul_comm (robpk_ratInv _), robpk_rat_mul_inv_cancel hBne,
      one_mul] at hscaled
  exact hscaled

-- ============================================================================
-- Section 5: Pillar 4 -- Poly-Fold Width-2/3/4 ROBP Constant-Gap PromiseBQP
-- ============================================================================

/-- Monotone width embedding `ROBP n w1 → ROBP n w2` for any `w1 ≤ w2`, preserving semantics. -/
def robpk_embedWidth {n w1 w2 : Nat} (hw : w1 ≤ w2) (P : ROBP n w1) : ROBP n w2 where
  start := ⟨P.start.val, Nat.lt_of_lt_of_le P.start.isLt hw⟩
  step i b s :=
    if h : s.val < w1 then
      ⟨(P.step i b ⟨s.val, h⟩).val, Nat.lt_of_lt_of_le (P.step i b ⟨s.val, h⟩).isLt hw⟩
    else s
  accept s :=
    if h : s.val < w1 then P.accept ⟨s.val, h⟩ else false

theorem robpk_embedWidth_runFrom {w1 w2 : Nat} (hw : w1 ≤ w2) :
    {n : Nat} → (P : ROBP n w1) → (s : Fin w1) → (x : Fin n → Bool) →
    (robpk_embedWidth hw P).runFrom ⟨s.val, Nat.lt_of_lt_of_le s.isLt hw⟩ x =
      ⟨(P.runFrom s x).val, Nat.lt_of_lt_of_le (P.runFrom s x).isLt hw⟩
  | 0, _, _, _ => rfl
  | _ + 1, P, s, x => by
      simp only [ROBP.runFrom]
      have hdrop : (robpk_embedWidth hw P).dropLast = robpk_embedWidth hw P.dropLast := rfl
      rw [hdrop, robpk_embedWidth_runFrom hw P.dropLast s (fun j => x j.castSucc)]
      unfold robpk_embedWidth
      simp only [(P.dropLast.runFrom s (fun j => x j.castSucc)).isLt, ↓reduceDIte]

theorem robpk_embedWidth_eval {n w1 w2 : Nat} (hw : w1 ≤ w2) (P : ROBP n w1) :
    (robpk_embedWidth hw P).eval = P.eval := by
  funext x
  unfold ROBP.eval ROBP.run
  have hst : (robpk_embedWidth hw P).start = ⟨P.start.val, Nat.lt_of_lt_of_le P.start.isLt hw⟩ := rfl
  rw [hst, robpk_embedWidth_runFrom hw P P.start x]
  unfold robpk_embedWidth
  simp only [(P.runFrom P.start x).isLt, ↓reduceDIte]

/-- Unpermuted width-2 ROBP computing the conjunction `⋀_{i : active i} x_i` of any subset of wires. -/
def robpk_andSubsetROBP2 {n : Nat} (active : Fin n → Bool) : ROBP n 2 where
  start := ⟨1, by decide⟩
  step i b s := if active i then (if b then s else ⟨0, by decide⟩) else s
  accept s := decide (s.val = 1)

private theorem robpk_andSubsetROBP2_runFrom :
    {n : Nat} → (active : Fin n → Bool) → (s : Fin 2) → (x : Fin n → Bool) →
    ((robpk_andSubsetROBP2 active).runFrom s x = ⟨1, by decide⟩ ↔
      s = ⟨1, by decide⟩ ∧ ∀ i : Fin n, active i = true → x i = true)
  | 0, _, s, _ => by
      simp only [ROBP.runFrom]
      exact ⟨fun h => ⟨h, fun i => i.elim0⟩, fun h => h.1⟩
  | n + 1, active, s, x => by
      simp only [ROBP.runFrom]
      have hdrop : (robpk_andSubsetROBP2 active).dropLast =
          robpk_andSubsetROBP2 (fun j : Fin n => active j.castSucc) := rfl
      rw [hdrop]
      have hih := robpk_andSubsetROBP2_runFrom (fun j : Fin n => active j.castSucc) s (fun j => x j.castSucc)
      let prev := (robpk_andSubsetROBP2 (fun j : Fin n => active j.castSucc)).runFrom s (fun j => x j.castSucc)
      change (if active (Fin.last n) then (if x (Fin.last n) then prev else ⟨0, by decide⟩) else prev) = ⟨1, by decide⟩ ↔ _
      constructor
      · intro hstep
        cases ha : active (Fin.last n)
        · rw [ha] at hstep
          have hprev : prev = ⟨1, by decide⟩ := hstep
          have ⟨hs, hall⟩ := hih.mp hprev
          refine ⟨hs, fun i hi => ?_⟩
          revert hi
          refine Fin.lastCases ?_ (fun j => ?_) i
          · intro hlast; rw [ha] at hlast; cases hlast
          · exact hall j
        · rw [ha] at hstep
          cases hx : x (Fin.last n)
          · rw [hx] at hstep; cases hstep
          · rw [hx] at hstep
            have hprev : prev = ⟨1, by decide⟩ := hstep
            have ⟨hs, hall⟩ := hih.mp hprev
            refine ⟨hs, fun i hi => ?_⟩
            revert hi
            refine Fin.lastCases ?_ (fun j => ?_) i
            · intro _; exact hx
            · exact hall j
      · rintro ⟨hs, hall⟩
        have hprev : prev = ⟨1, by decide⟩ :=
          hih.mpr ⟨hs, fun j hj => hall j.castSucc hj⟩
        cases ha : active (Fin.last n)
        · simp [hprev]
        · have hx : x (Fin.last n) = true := hall (Fin.last n) ha
          simp [hx, hprev]

theorem robpk_andSubsetROBP2_eval {n : Nat} (active : Fin n → Bool) (x : Fin n → Bool) :
    (robpk_andSubsetROBP2 active).eval x = true ↔ ∀ i : Fin n, active i = true → x i = true := by
  unfold ROBP.eval ROBP.run
  have hacc : ∀ s : Fin 2, (robpk_andSubsetROBP2 active).accept s = true ↔ s = ⟨1, by decide⟩ := by
    intro s; unfold robpk_andSubsetROBP2; simp only [decide_eq_true_eq]
    constructor
    · intro h; ext; exact h
    · intro h; rw [h]
  rw [hacc, robpk_andSubsetROBP2_runFrom]
  exact ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩

/-- Constant-`false` unpermuted width-2 ROBP. -/
def robpk_constFalseROBP2 (n : Nat) : ROBP n 2 where
  start := ⟨0, by decide⟩
  step _ _ s := s
  accept s := decide (s.val = 1)

theorem robpk_constFalseROBP2_eval (n : Nat) (x : Fin n → Bool) :
    (robpk_constFalseROBP2 n).eval x = false := by
  unfold ROBP.eval ROBP.run
  have hrun : ∀ (k : Nat) (y : Fin k → Bool), (robpk_constFalseROBP2 k).runFrom ⟨0, by decide⟩ y = ⟨0, by decide⟩ := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
        intro y; simp only [ROBP.runFrom]
        have hd : (robpk_constFalseROBP2 (k + 1)).dropLast = robpk_constFalseROBP2 k := rfl
        rw [hd, ih]; rfl
  rw [show (robpk_constFalseROBP2 n).start = ⟨0, by decide⟩ from rfl, hrun n x]
  rfl

/-- Compile any `Junta3Gate m` (`const0`, `Z`, `CZ`, `CCZ`) into an unpermuted width-2 `ROBP m 2`. -/
def robpk_junta3ToROBP2 {m : Nat} : Junta3Gate m → ROBP m 2
  | .const0 => robpk_constFalseROBP2 m
  | .z a => robpk_andSubsetROBP2 (fun i => decide (i = a))
  | .cz a b => robpk_andSubsetROBP2 (fun i => decide (i = a) || decide (i = b))
  | .ccz a b c => robpk_andSubsetROBP2 (fun i => decide (i = a) || decide (i = b) || decide (i = c))

theorem robpk_junta3ToROBP2_eval {m : Nat} (g : Junta3Gate m) :
    (robpk_junta3ToROBP2 g).eval = g.eval := by
  have hbool_eq : ∀ u v : Bool, (u = true ↔ v = true) → u = v := by
    intro u v h; cases u <;> cases v <;> simp at h ⊢
  funext x
  cases g with
  | const0 => exact robpk_constFalseROBP2_eval m x
  | z a =>
      apply hbool_eq
      change (robpk_andSubsetROBP2 (fun i => decide (i = a))).eval x = true ↔ x a = true
      rw [robpk_andSubsetROBP2_eval]
      constructor
      · intro h; exact h a (by simp)
      · intro h i hi; simp only [decide_eq_true_eq] at hi; rw [hi]; exact h
  | cz a b =>
      apply hbool_eq
      change (robpk_andSubsetROBP2 (fun i => decide (i = a) || decide (i = b))).eval x = true ↔ (x a && x b) = true
      rw [robpk_andSubsetROBP2_eval, Bool.and_eq_true]
      constructor
      · intro h; exact ⟨h a (by simp), h b (by simp)⟩
      · rintro ⟨ha, hb⟩ i hi
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hi
        rcases hi with rfl | rfl
        · exact ha
        · exact hb
  | ccz a b c =>
      apply hbool_eq
      change (robpk_andSubsetROBP2 (fun i => decide (i = a) || decide (i = b) || decide (i = c))).eval x = true ↔
             (x a && x b && x c) = true
      rw [robpk_andSubsetROBP2_eval, Bool.and_eq_true, Bool.and_eq_true]
      constructor
      · intro h; exact ⟨⟨h a (by simp), h b (by simp)⟩, h c (by simp)⟩
      · rintro ⟨⟨ha, hb⟩, hc⟩ i hi
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hi
        rcases hi with (rfl | rfl) | rfl
        · exact ha
        · exact hb
        · exact hc

/-- Explicit width-3 `ROBP n 3` computing the 3-qubit `CCZ` / Toffoli phase `x a && x b && x c`. -/
def robpk_width3_toffoli_phase_robp {n : Nat} (a b c : Fin n) : ROBP n 3 :=
  robpk_embedWidth (by decide : 2 ≤ 3) (robpk_junta3ToROBP2 (.ccz a b c))

theorem robpk_width3_toffoli_phase_robp_eval {n : Nat} (a b c : Fin n) :
    (robpk_width3_toffoli_phase_robp a b c).eval = fun x => x a && x b && x c := by
  unfold robpk_width3_toffoli_phase_robp
  rw [robpk_embedWidth_eval, robpk_junta3ToROBP2_eval]
  rfl

/-- Compile any `Junta3Gate m` into an explicit width-3 `ROBP m 3` (and width-4 `ROBP m 4`). -/
def robpk_junta3ToROBP3 {m : Nat} (g : Junta3Gate m) : ROBP m 3 :=
  robpk_embedWidth (by decide : 2 ≤ 3) (robpk_junta3ToROBP2 g)

def robpk_junta3ToROBP4 {m : Nat} (g : Junta3Gate m) : ROBP m 4 :=
  robpk_embedWidth (by decide : 2 ≤ 4) (robpk_junta3ToROBP2 g)

theorem robpk_junta3ToROBP3_eval {m : Nat} (g : Junta3Gate m) :
    (robpk_junta3ToROBP3 g).eval = g.eval := by
  unfold robpk_junta3ToROBP3; rw [robpk_embedWidth_eval, robpk_junta3ToROBP2_eval]

theorem robpk_junta3ToROBP4_eval {m : Nat} (g : Junta3Gate m) :
    (robpk_junta3ToROBP4 g).eval = g.eval := by
  unfold robpk_junta3ToROBP4; rw [robpk_embedWidth_eval, robpk_junta3ToROBP2_eval]

/-- Compile an `{H, Z, CZ, CCZ}` gate list into a poly-fold `k`-Forrelation list of width-3 ROBPs. -/
def robpk_compileHDiagToROBP3 {n : Nat} (gs : List (HDiagGate n)) : List (ROBP (n + 1) 3) :=
  (compileHDiagToKForr gs).map robpk_junta3ToROBP3

/-- Compile an arbitrary `CircuitCode n` into a poly-fold `k`-Forrelation list of width-3 ROBPs. -/
def robpk_compileCircuitToROBP3 {n : Nat} (c : CircuitCode n) : List (ROBP (n + 1) 3) :=
  (compileCircuitToKForr c).map robpk_junta3ToROBP3

/-- Compile a Loschmidt echo `echoCircuit c q` into a poly-fold `k`-Forrelation list of width-3 ROBPs. -/
def robpk_compileEchoToROBP3 {n : Nat} (c : CircuitCode n) (q : Fin n) : List (ROBP (n + 1) 3) :=
  (compileEchoToKForr c q).map robpk_junta3ToROBP3

/-- Compile a Loschmidt echo `echoCircuit c q` into a poly-fold `k`-Forrelation list of width-2 ROBPs. -/
def robpk_compileEchoToROBP2 {n : Nat} (c : CircuitCode n) (q : Fin n) : List (ROBP (n + 1) 2) :=
  (compileEchoToKForr c q).map robpk_junta3ToROBP2

/-- **Poly-Fold Width-3 ROBP Constant-Gap `PromiseBQP`-Completeness (`robpk_poly_kforr_width3_universal`)**:
    for EVERY quantum circuit `c : CircuitCode n` and readout wire `q : Fin n`:
    1. `robpk_compileHDiagToROBP3 gs` has length `1 + 4 * gs.length`, and `robpk_compileCircuitToROBP3 c`
       has length `≤ 1 + 12 * c.length`;
    2. `kForrAmplitude ((robpk_compileCircuitToROBP3 c).map ROBP.eval)` reproduces the exact circuit
       amplitude `(1/√2)^{odd(h')} * evalCircuitMat c 0 0`;
    3. `robpk_compileEchoToROBP3 c q` has length `≤ 13 + 24 * c.length` and reproduces the exact
       Loschmidt echo amplitude `1 - 2 * bornAcceptProb c q` at scale `1` (zero folding decay);
    4. Exact `PromiseBQP` gap equivalence holds at constant gap `±1/3`. -/
theorem robpk_poly_kforr_width3_universal {n : Nat} (c : CircuitCode n) (q : Fin n) :
    (robpk_compileCircuitToROBP3 c).length ≤ 1 + 12 * c.length ∧
    (robpk_compileEchoToROBP3 c q).length ≤ 13 + 24 * c.length ∧
    kForrAmplitude ((robpk_compileCircuitToROBP3 c).map ROBP.eval) =
      (if hDiagHCount (rewriteCircuitToHDiag c) % 2 == 1 then invSqrt2Q else 1) *
        evalCircuitMat c (zeroBasis n) (zeroBasis n) ∧
    kForrAmplitude ((robpk_compileEchoToROBP3 c q).map ROBP.eval) =
      1 - (intCast 2 : DyadicQ) * bornAcceptProb c q ∧
    (le (intCast 2 : DyadicQ) (intCast 3 * bornAcceptProb c q) ↔
      le (intCast 3 * kForrAmplitude ((robpk_compileEchoToROBP3 c q).map ROBP.eval)) (-1)) ∧
    (le (intCast 3 * bornAcceptProb c q) (1 : DyadicQ) ↔
      le (1 : DyadicQ) (intCast 3 * kForrAmplitude ((robpk_compileEchoToROBP3 c q).map ROBP.eval))) := by
  have hmap3 : ∀ gs : List (Junta3Gate (n + 1)),
      (gs.map robpk_junta3ToROBP3).map ROBP.eval = gs.map Junta3Gate.eval := by
    intro gs; rw [List.map_map]
    have hcomp : ROBP.eval ∘ robpk_junta3ToROBP3 = (Junta3Gate.eval : Junta3Gate (n + 1) → _) :=
      funext fun g => robpk_junta3ToROBP3_eval g
    rw [hcomp]
  have hlen_c : (robpk_compileCircuitToROBP3 c).length ≤ 1 + 12 * c.length := by
    unfold robpk_compileCircuitToROBP3; rw [List.length_map]
    exact compileCircuitToKForr_length_le c
  have hlen_e : (robpk_compileEchoToROBP3 c q).length ≤ 13 + 24 * c.length := by
    unfold robpk_compileEchoToROBP3 compileEchoToKForr; rw [List.length_map]
    have h1 := compileCircuitToKForr_length_le (echoCircuit c q)
    have hec : (echoCircuit c q).length = 2 * c.length + 1 := by
      unfold echoCircuit
      rw [List.length_append, List.length_append, List.length_singleton, List.length_reverse]
      omega
    omega
  have hamp_c : kForrAmplitude ((robpk_compileCircuitToROBP3 c).map ROBP.eval) =
      (if hDiagHCount (rewriteCircuitToHDiag c) % 2 == 1 then invSqrt2Q else 1) *
        evalCircuitMat c (zeroBasis n) (zeroBasis n) := by
    unfold robpk_compileCircuitToROBP3
    rw [hmap3]
    exact circuit_reduces_to_whitebox_kforrelation c
  have hamp_e : kForrAmplitude ((robpk_compileEchoToROBP3 c q).map ROBP.eval) =
      1 - (intCast 2 : DyadicQ) * bornAcceptProb c q := by
    unfold robpk_compileEchoToROBP3
    rw [hmap3]
    exact echo_reduces_to_whitebox_kforrelation c q
  have hgap := promiseBQP_iff_kforrelation_gap c q
  have heq_e : kForrAmplitude ((robpk_compileEchoToROBP3 c q).map ROBP.eval) =
      kForrJuntaAmplitude (compileEchoToKForr c q) := by
    unfold robpk_compileEchoToROBP3 kForrJuntaAmplitude
    rw [hmap3]
  rw [← heq_e] at hgap
  exact ⟨hlen_c, hlen_e, hamp_c, hamp_e, hgap.1, hgap.2⟩

/-- Sharpened width-2 universality corollary: even unpermuted width-2 ROBP layers achieve
    constant-gap `PromiseBQP`-completeness at `k = poly(n)`, contrasting with the `L` collapse
    of width-2 ROBPs at `k = 2`. -/
theorem robpk_poly_kforr_width2_universal {n : Nat} (c : CircuitCode n) (q : Fin n) :
    (robpk_compileEchoToROBP2 c q).length ≤ 13 + 24 * c.length ∧
    kForrAmplitude ((robpk_compileEchoToROBP2 c q).map ROBP.eval) =
      1 - (intCast 2 : DyadicQ) * bornAcceptProb c q := by
  have hmap2 : ∀ gs : List (Junta3Gate (n + 1)),
      (gs.map robpk_junta3ToROBP2).map ROBP.eval = gs.map Junta3Gate.eval := by
    intro gs; rw [List.map_map]
    have hcomp : ROBP.eval ∘ robpk_junta3ToROBP2 = (Junta3Gate.eval : Junta3Gate (n + 1) → _) :=
      funext fun g => robpk_junta3ToROBP2_eval g
    rw [hcomp]
  refine ⟨?_, ?_⟩
  · unfold robpk_compileEchoToROBP2 compileEchoToKForr; rw [List.length_map]
    have h1 := compileCircuitToKForr_length_le (echoCircuit c q)
    have hec : (echoCircuit c q).length = 2 * c.length + 1 := by
      unfold echoCircuit
      rw [List.length_append, List.length_append, List.length_singleton, List.length_reverse]
      omega
    omega
  · unfold robpk_compileEchoToROBP2
    rw [hmap2]
    exact echo_reduces_to_whitebox_kforrelation c q

-- ============================================================================
-- Section 6: k = 4 CT-State Wall, Width Lower Bounds, and Derandomization Barriers
-- ============================================================================

/-- Exact integer `4`-Forrelation phase sum:
    `∑_{x, y, z, w} (-1)^{f1(x) ⊕ x·y ⊕ f2(y) ⊕ y·z ⊕ f3(z) ⊕ z·w ⊕ f4(w)}`. -/
def robpk_fourForrSum {n : Nat} (f1 f2 f3 f4 : (Fin n → Bool) → Bool) : Int :=
  cubeSum (fun x : Fin n → Bool =>
    cubeSum (fun y : Fin n → Bool =>
      cubeSum (fun z : Fin n → Bool =>
        cubeSum (fun w : Fin n → Bool =>
          bsign (xor (xor (xor (xor (xor (xor (f1 x) (bitVecDot x y)) (f2 y)) (bitVecDot y z)) (f3 z)) (bitVecDot z w)) (f4 w))))))

/-- Exact normalized `4`-Forrelation amplitude `Phi_4(f1, f2, f3, f4) = (1/√2)^{5n} * robpk_fourForrSum`. -/
def robpk_fourForrAmplitude {n : Nat} (f1 f2 f3 f4 : (Fin n → Bool) → Bool) : DyadicQ :=
  npow invSqrt2Q (5 * n) * intCast (robpk_fourForrSum f1 f2 f3 f4)

/-- Bilinear Walsh-domain factorization of `4`-Forrelation:
    `robpk_fourForrSum f1 f2 f3 f4 = ∑_{y, z} W(f1, y) * (-1)^{f2(y) ⊕ y·z ⊕ f3(z)} * W(f4, z)`. -/
theorem robpk_fourForrSum_eq_walsh_bilin {n : Nat} (f1 f2 f3 f4 : (Fin n → Bool) → Bool) :
    robpk_fourForrSum f1 f2 f3 f4 =
      cubeSum (fun y : Fin n → Bool =>
        cubeSum (fun z : Fin n → Bool =>
          boolWalshInt f1 y * bsign (xor (xor (f2 y) (bitVecDot y z)) (f3 z)) * boolWalshInt f4 z)) := by
  unfold robpk_fourForrSum
  rw [cubeSum_comm]
  congr 1; funext y
  have hpull_z : ∀ x : Fin n → Bool,
      cubeSum (fun z : Fin n → Bool =>
        cubeSum (fun w : Fin n → Bool =>
          bsign (xor (xor (xor (xor (xor (xor (f1 x) (bitVecDot x y)) (f2 y)) (bitVecDot y z)) (f3 z)) (bitVecDot z w)) (f4 w)))) =
      bsign (xor (f1 x) (bitVecDot x y)) *
        cubeSum (fun z : Fin n → Bool =>
          bsign (xor (xor (f2 y) (bitVecDot y z)) (f3 z)) * boolWalshInt f4 z) := by
    intro x
    rw [← cubeSum_mul_left]
    congr 1; funext z
    unfold boolWalshInt
    rw [← cubeSum_mul_left, ← cubeSum_mul_left]
    congr 1; funext w
    rw [bsign_xor, bsign_xor, bsign_xor, bsign_xor, bsign_xor, bsign_xor,
        bsign_xor, bsign_xor, bsign_xor, bitVecDot_comm z w]
    poly_ring_r
  simp only [hpull_z, cubeSum_mul_right]
  rw [← cubeSum_mul_left]
  congr 1; funext z
  unfold boolWalshInt
  poly_ring_r

/-- **Exact `4`-Forrelation Bent Reduction (`robpk_4forr_bent_reduction`)**:
    sandwiching any `(f2, f3)` between width-4 self-dual bent ROBPs `bentMatchingROBP m` yields
    `Phi_4(b_m, f2, f3, b_m) = Phi_2(b_m ⊕ f2, b_m ⊕ f3)` identically, embedding `2`-Forrelation
    of `ROBP_4 ⊕ ROBP_4` pairs inside `4`-Forrelation of width-4 ROBPs. -/
theorem robpk_4forr_bent_reduction (m : Nat) (f2 f3 : (Fin (2 * m) → Bool) → Bool) :
    robpk_fourForrSum (bentMatchingROBP m).eval f2 f3 (bentMatchingROBP m).eval =
      ((2 ^ (2 * m) : Nat) : Int) *
        phaseSum (forrelationPhase (fun y => xor (bentMatching m y) (f2 y))
                                   (fun z => xor (bentMatching m z) (f3 z))) ∧
    robpk_fourForrAmplitude (bentMatchingROBP m).eval f2 f3 (bentMatchingROBP m).eval =
      twoForrAmplitude (fun y => xor (bentMatching m y) (f2 y))
                       (fun z => xor (bentMatching m z) (f3 z)) := by
  have hwalsh_bent : ∀ y : Fin (2 * m) → Bool,
      boolWalshInt (bentMatchingROBP m).eval y = ((2 ^ m : Nat) : Int) * bsign (bentMatching m y) := by
    intro y
    unfold boolWalshInt
    have hrew : (fun x : Fin (2 * m) → Bool => bsign (xor ((bentMatchingROBP m).eval x) (bitVecDot x y))) =
        (fun x => bsign (xor (bitVecDot y x) (bentMatching m x))) := by
      funext x
      rw [bentMatchingROBP_eval m x, bitVecDot_comm x y, Bool.xor_comm]
    rw [hrew, bentMatching_walsh_sum m y]
    norm_cast
  have hint_eq : robpk_fourForrSum (bentMatchingROBP m).eval f2 f3 (bentMatchingROBP m).eval =
      ((2 ^ (2 * m) : Nat) : Int) *
        phaseSum (forrelationPhase (fun y => xor (bentMatching m y) (f2 y))
                                   (fun z => xor (bentMatching m z) (f3 z))) := by
    rw [robpk_fourForrSum_eq_walsh_bilin]
    simp only [hwalsh_bent]
    unfold phaseSum forrelationPhase
    rw [cubeSum_appendVec (fun y z =>
      bsign (xor (xor (xor (bentMatching m y) (f2 y)) (bitVecDot y z)) (xor (bentMatching m z) (f3 z))))]
    rw [← cubeSum_mul_left]
    congr 1; funext y
    rw [← cubeSum_mul_left]
    congr 1; funext z
    have hpow2 : ((2 ^ m : Nat) : Int) * ((2 ^ m : Nat) : Int) = ((2 ^ (2 * m) : Nat) : Int) := by
      rw [← Int.natCast_mul, ← Nat.pow_add]; congr 1; congr 1; omega
    rw [bsign_xor, bsign_xor, bsign_xor, bsign_xor, bsign_xor, bsign_xor]
    calc ((2 ^ m : Nat) : Int) * bsign (bentMatching m y) *
          (bsign (f2 y) * bsign (bitVecDot y z) * bsign (f3 z)) *
          (((2 ^ m : Nat) : Int) * bsign (bentMatching m z))
        = (((2 ^ m : Nat) : Int) * ((2 ^ m : Nat) : Int)) *
          (bsign (bentMatching m y) * bsign (f2 y) * bsign (bitVecDot y z) *
            (bsign (bentMatching m z) * bsign (f3 z))) := by poly_ring_r
      _ = ((2 ^ (2 * m) : Nat) : Int) *
          (bsign (bentMatching m y) * bsign (f2 y) * bsign (bitVecDot y z) *
            (bsign (bentMatching m z) * bsign (f3 z))) := by rw [hpow2]
  refine ⟨hint_eq, ?_⟩
  unfold robpk_fourForrAmplitude twoForrAmplitude
  rw [hint_eq, intCast_mul]
  have h2pow_half : ∀ r : Nat, npow halfQ r * (intCast ((2 ^ r : Nat) : Int) : DyadicQ) = 1 := by
    intro r; induction r with
    | zero => change (1 : DyadicQ) * intCast 1 = 1; rw [intCast_one, one_mul]
    | succ k ih =>
        rw [Nat.pow_succ, Int.natCast_mul, intCast_mul]
        have hnp : npow halfQ (k + 1) = npow halfQ k * halfQ := rfl
        have h2h : halfQ * (intCast ((2 : Nat) : Int) : DyadicQ) = 1 := by
          show DyadicQ.mk Dyadic.half * DyadicQ.mk (Dyadic.ofInt 2) = 1
          rw [← DyadicQ.mk_mul, ← DyadicQ.mk_one]; exact Quotient.sound (by decide)
        rw [hnp]
        calc npow halfQ k * halfQ * (intCast ((2 ^ k : Nat) : Int) * intCast ((2 : Nat) : Int))
            = (npow halfQ k * intCast ((2 ^ k : Nat) : Int)) *
              (halfQ * intCast ((2 : Nat) : Int)) := by poly_ring_r
          _ = 1 := by rw [ih, h2h, one_mul]
  have hexp : 5 * (2 * m) = 3 * (2 * m) + (2 * m + 2 * m) := by omega
  rw [hexp, npow_add, npow_add, invSqrt2Q_npow_sq]
  calc npow invSqrt2Q (3 * (2 * m)) * npow halfQ (2 * m) *
        (intCast ((2 ^ (2 * m) : Nat) : Int) *
          intCast (phaseSum (forrelationPhase (fun y => xor (bentMatching m y) (f2 y))
                                             (fun z => xor (bentMatching m z) (f3 z)))))
      = (npow halfQ (2 * m) * intCast ((2 ^ (2 * m) : Nat) : Int)) *
        (npow invSqrt2Q (3 * (2 * m)) *
          intCast (phaseSum (forrelationPhase (fun y => xor (bentMatching m y) (f2 y))
                                             (fun z => xor (bentMatching m z) (f3 z))))) := by poly_ring_r
    _ = npow invSqrt2Q (3 * (2 * m)) *
        intCast (phaseSum (forrelationPhase (fun y => xor (bentMatching m y) (f2 y))
                                           (fun z => xor (bentMatching m z) (f3 z)))) := by
          rw [h2pow_half (2 * m), one_mul]

/-- **Universal `4`-Forrelation Uniform-`(y, z)` Second-Moment Blowup (`robpk_4forr_uniform_second_moment_eq_pow2`)**:
    for EVERY four Boolean functions `f1, f2, f3, f4 : (Fin n → Bool) → Bool`, the unbiased
    uniform-`(y, z)` estimator `U(y, z) = 2^{-n/2} W(f1, y) W(f4, z) (-1)^{f2(y) ⊕ y·z ⊕ f3(z)}`
    has exact second moment `E_{y, z}[U(y, z)^2] = 2^n` identically. -/
theorem robpk_4forr_uniform_second_moment_eq_pow2 {n : Nat} (f1 f2 f3 f4 : (Fin n → Bool) → Bool) :
    let U_int := fun y z : Fin n → Bool =>
      boolWalshInt f1 y * bsign (xor (xor (f2 y) (bitVecDot y z)) (f3 z)) * boolWalshInt f4 z
    cubeSum (fun y => cubeSum (fun z => U_int y z * U_int y z)) = ((2 ^ (4 * n) : Nat) : Int) ∧
    npow halfQ (3 * n) * intCast (cubeSum (fun y => cubeSum (fun z => U_int y z * U_int y z))) =
      (intCast ((2 ^ n : Nat) : Int) : DyadicQ) := by
  intro U_int
  have hsq : ∀ y z : Fin n → Bool,
      U_int y z * U_int y z = (boolWalshInt f1 y * boolWalshInt f1 y) * (boolWalshInt f4 z * boolWalshInt f4 z) := by
    intro y z; dsimp only [U_int]
    have hb : bsign (xor (xor (f2 y) (bitVecDot y z)) (f3 z)) *
              bsign (xor (xor (f2 y) (bitVecDot y z)) (f3 z)) = 1 := by
      cases xor (xor (f2 y) (bitVecDot y z)) (f3 z) <;> rfl
    calc boolWalshInt f1 y * bsign (xor (xor (f2 y) (bitVecDot y z)) (f3 z)) * boolWalshInt f4 z *
         (boolWalshInt f1 y * bsign (xor (xor (f2 y) (bitVecDot y z)) (f3 z)) * boolWalshInt f4 z)
        = (boolWalshInt f1 y * boolWalshInt f1 y) * (boolWalshInt f4 z * boolWalshInt f4 z) *
          (bsign (xor (xor (f2 y) (bitVecDot y z)) (f3 z)) *
           bsign (xor (xor (f2 y) (bitVecDot y z)) (f3 z))) := by poly_ring_r
      _ = (boolWalshInt f1 y * boolWalshInt f1 y) * (boolWalshInt f4 z * boolWalshInt f4 z) := by
          rw [hb, Int.mul_one]
  have hint : cubeSum (fun y => cubeSum (fun z => U_int y z * U_int y z)) = ((2 ^ (4 * n) : Nat) : Int) := by
    simp only [hsq, cubeSum_mul_left, walsh_parseval_int f4, cubeSum_mul_right, walsh_parseval_int f1]
    have hpow : (2 ^ (2 * n) : Int) * (2 ^ (2 * n) : Int) = ((2 ^ (4 * n) : Nat) : Int) := by
      have hc : (2 ^ (2 * n) : Int) = ((2 ^ (2 * n) : Nat) : Int) := by norm_cast
      rw [hc, ← Int.natCast_mul, ← Nat.pow_add]; congr 1; congr 1; omega
    exact hpow
  refine ⟨hint, ?_⟩
  rw [hint]
  have h4n : ((2 ^ (4 * n) : Nat) : Int) = ((2 ^ (3 * n) : Nat) : Int) * ((2 ^ n : Nat) : Int) := by
    rw [← Int.natCast_mul, ← Nat.pow_add]; congr 1; congr 1; omega
  have h2pow_half : ∀ r : Nat, npow halfQ r * (intCast ((2 ^ r : Nat) : Int) : DyadicQ) = 1 := by
    intro r; induction r with
    | zero => change (1 : DyadicQ) * intCast 1 = 1; rw [intCast_one, one_mul]
    | succ k ih =>
        rw [Nat.pow_succ, Int.natCast_mul, intCast_mul]
        have hnp : npow halfQ (k + 1) = npow halfQ k * halfQ := rfl
        have h2h : halfQ * (intCast ((2 : Nat) : Int) : DyadicQ) = 1 := by
          show DyadicQ.mk Dyadic.half * DyadicQ.mk (Dyadic.ofInt 2) = 1
          rw [← DyadicQ.mk_mul, ← DyadicQ.mk_one]; exact Quotient.sound (by decide)
        rw [hnp]
        calc npow halfQ k * halfQ * (intCast ((2 ^ k : Nat) : Int) * intCast ((2 : Nat) : Int))
            = (npow halfQ k * intCast ((2 ^ k : Nat) : Int)) *
              (halfQ * intCast ((2 : Nat) : Int)) := by poly_ring_r
          _ = 1 := by rw [ih, h2h, one_mul]
  rw [h4n, intCast_mul, ← mul_assoc, h2pow_half (3 * n), one_mul]

/-- Fourier support cardinality `|supp(W(f, ·))|`. -/
def robpk_walshSupportSize {n : Nat} (f : (Fin n → Bool) → Bool) : Int :=
  cubeSum (fun y : Fin n → Bool => if boolWalshInt f y = 0 then (0 : Int) else 1)

/-- **Exact `4`-Forrelation CT-Product Importance-Sampling Second Moment
    (`robpk_4forr_ct_product_second_moment_exact`)**:
    under independent CT-state Fourier sampling `(y, z) ~ P_1(y) * P_4(z)`, the unbiased estimator
    `W(y, z) = 2^{3n/2} (-1)^{f2(y) ⊕ y·z ⊕ f3(z)} / (W(f1, y) W(f4, z))` has exact second moment
    `E_{P_1 × P_4}[W(y, z)^2] = |supp(W(f1))| * |supp(W(f4))| / 2^n`. -/
theorem robpk_4forr_ct_product_second_moment_exact {n : Nat} (f1 f4 : (Fin n → Bool) → Bool) :
    cubeSum (fun y : Fin n → Bool =>
      cubeSum (fun z : Fin n → Bool =>
        robpk_3forrProb f1 y * robpk_3forrProb f4 z *
          (if h1 : boolWalshInt f1 y = 0 then (0 : robpk_Rat)
           else if h4 : boolWalshInt f4 z = 0 then 0
           else robpk_ratDiv ((2 ^ (3 * n) : Nat) : Int)
                  ((boolWalshInt f1 y * boolWalshInt f1 y) * (boolWalshInt f4 z * boolWalshInt f4 z))
                  (by
                    intro h0
                    have hne1 : boolWalshInt f1 y * boolWalshInt f1 y ≠ 0 := by
                      intro h1sq; rcases Int.mul_eq_zero.mp h1sq with h | h <;> exact h1 h
                    have hne4 : boolWalshInt f4 z * boolWalshInt f4 z ≠ 0 := by
                      intro h4sq; rcases Int.mul_eq_zero.mp h4sq with h | h <;> exact h4 h
                    rcases Int.mul_eq_zero.mp h0 with h | h
                    · exact hne1 h
                    · exact hne4 h)))) =
      robpk_ratDiv (robpk_walshSupportSize f1 * robpk_walshSupportSize f4) ((2 ^ n : Nat) : Int)
        (Int.ne_of_gt (Int.natCast_pos.mpr (Nat.two_pow_pos n))) := by
  have h2n_ne : ((2 ^ n : Nat) : Int) ≠ 0 := Int.ne_of_gt (Int.natCast_pos.mpr (Nat.two_pow_pos n))
  have h22n_ne : ((2 ^ (2 * n) : Nat) : Int) ≠ 0 := Int.ne_of_gt (Int.natCast_pos.mpr (Nat.two_pow_pos (2 * n)))
  have h2nQ_ne : robpk_ratOfInt ((2 ^ n : Nat) : Int) ≠ 0 := by
    intro h0; have heq := Quotient.exact h0; change ((2 ^ n : Nat) : Int) * 1 = 0 * 1 at heq; omega
  have h22nQ_ne : robpk_ratOfInt ((2 ^ (2 * n) : Nat) : Int) ≠ 0 := by
    intro h0; have heq := Quotient.exact h0; change ((2 ^ (2 * n) : Nat) : Int) * 1 = 0 * 1 at heq; omega
  have hpt : ∀ y z : Fin n → Bool,
      robpk_3forrProb f1 y * robpk_3forrProb f4 z *
        (if h1 : boolWalshInt f1 y = 0 then (0 : robpk_Rat)
         else if h4 : boolWalshInt f4 z = 0 then 0
         else robpk_ratDiv ((2 ^ (3 * n) : Nat) : Int)
                ((boolWalshInt f1 y * boolWalshInt f1 y) * (boolWalshInt f4 z * boolWalshInt f4 z))
                (by
                  intro h0
                  have hne1 : boolWalshInt f1 y * boolWalshInt f1 y ≠ 0 := by
                    intro h1sq; rcases Int.mul_eq_zero.mp h1sq with h | h <;> exact h1 h
                  have hne4 : boolWalshInt f4 z * boolWalshInt f4 z ≠ 0 := by
                    intro h4sq; rcases Int.mul_eq_zero.mp h4sq with h | h <;> exact h4 h
                  rcases Int.mul_eq_zero.mp h0 with h | h
                  · exact hne1 h
                  · exact hne4 h)) =
      robpk_ratInv (robpk_ratOfInt ((2 ^ n : Nat) : Int)) *
        (robpk_ratOfInt (if boolWalshInt f1 y = 0 then (0 : Int) else 1) *
         robpk_ratOfInt (if boolWalshInt f4 z = 0 then (0 : Int) else 1)) := by
    intro y z
    by_cases h1 : boolWalshInt f1 y = 0
    · simp only [h1, ↓reduceDIte, ↓reduceIte, mul_zero]
      change (0 : robpk_Rat) = robpk_ratInv _ * (0 * _)
      rw [zero_mul, mul_zero]
    · by_cases h4 : boolWalshInt f4 z = 0
      · simp only [h1, h4, ↓reduceDIte, ↓reduceIte, mul_zero]
        change (0 : robpk_Rat) = robpk_ratInv _ * (_ * 0)
        rw [mul_zero, mul_zero]
      · simp only [h1, h4, ↓reduceDIte, ↓reduceIte]
        have hd_ne : (boolWalshInt f1 y * boolWalshInt f1 y) * (boolWalshInt f4 z * boolWalshInt f4 z) ≠ 0 := by
          intro h0
          have hne1 : boolWalshInt f1 y * boolWalshInt f1 y ≠ 0 := by
            intro h1sq; rcases Int.mul_eq_zero.mp h1sq with h | h <;> exact h1 h
          have hne4 : boolWalshInt f4 z * boolWalshInt f4 z ≠ 0 := by
            intro h4sq; rcases Int.mul_eq_zero.mp h4sq with h | h <;> exact h4 h
          rcases Int.mul_eq_zero.mp h0 with h | h
          · exact hne1 h
          · exact hne4 h
        unfold robpk_3forrProb
        rw [robpk_ratDiv_eq_mul_inv _ _ h22n_ne, robpk_ratDiv_eq_mul_inv _ _ h22n_ne]
        have hcancel :
            robpk_ratOfInt (boolWalshInt f1 y * boolWalshInt f1 y) *
              robpk_ratOfInt (boolWalshInt f4 z * boolWalshInt f4 z) *
              robpk_ratDiv ((2 ^ (3 * n) : Nat) : Int)
                ((boolWalshInt f1 y * boolWalshInt f1 y) * (boolWalshInt f4 z * boolWalshInt f4 z)) hd_ne =
            robpk_ratOfInt ((2 ^ (3 * n) : Nat) : Int) := by
          rw [← robpk_ratOfInt_mul]
          exact robpk_ratDiv_mul_cancel _ _ hd_ne
        have hpow_split : robpk_ratOfInt ((2 ^ (2 * n) : Nat) : Int) * robpk_ratOfInt ((2 ^ (2 * n) : Nat) : Int) =
            robpk_ratOfInt ((2 ^ (3 * n) : Nat) : Int) * robpk_ratOfInt ((2 ^ n : Nat) : Int) := by
          rw [← robpk_ratOfInt_mul, ← robpk_ratOfInt_mul, ← Int.natCast_mul, ← Int.natCast_mul,
              ← Nat.pow_add, ← Nat.pow_add]
          congr 2; congr 1; omega
        have hpow_inv :
            robpk_ratInv (robpk_ratOfInt ((2 ^ (2 * n) : Nat) : Int)) *
              robpk_ratInv (robpk_ratOfInt ((2 ^ (2 * n) : Nat) : Int)) *
              robpk_ratOfInt ((2 ^ (3 * n) : Nat) : Int) =
            robpk_ratInv (robpk_ratOfInt ((2 ^ n : Nat) : Int)) := by
          have hmul_both :
              robpk_ratOfInt ((2 ^ (2 * n) : Nat) : Int) * robpk_ratOfInt ((2 ^ (2 * n) : Nat) : Int) *
                (robpk_ratInv (robpk_ratOfInt ((2 ^ (2 * n) : Nat) : Int)) *
                 robpk_ratInv (robpk_ratOfInt ((2 ^ (2 * n) : Nat) : Int)) *
                 robpk_ratOfInt ((2 ^ (3 * n) : Nat) : Int)) =
              robpk_ratOfInt ((2 ^ (2 * n) : Nat) : Int) * robpk_ratOfInt ((2 ^ (2 * n) : Nat) : Int) *
                robpk_ratInv (robpk_ratOfInt ((2 ^ n : Nat) : Int)) := by
            have hL :
                robpk_ratOfInt ((2 ^ (2 * n) : Nat) : Int) * robpk_ratOfInt ((2 ^ (2 * n) : Nat) : Int) *
                  (robpk_ratInv (robpk_ratOfInt ((2 ^ (2 * n) : Nat) : Int)) *
                   robpk_ratInv (robpk_ratOfInt ((2 ^ (2 * n) : Nat) : Int)) *
                   robpk_ratOfInt ((2 ^ (3 * n) : Nat) : Int)) =
                (robpk_ratOfInt ((2 ^ (2 * n) : Nat) : Int) * robpk_ratInv (robpk_ratOfInt ((2 ^ (2 * n) : Nat) : Int))) *
                (robpk_ratOfInt ((2 ^ (2 * n) : Nat) : Int) * robpk_ratInv (robpk_ratOfInt ((2 ^ (2 * n) : Nat) : Int))) *
                robpk_ratOfInt ((2 ^ (3 * n) : Nat) : Int) := by poly_ring_r
            rw [hL, robpk_rat_mul_inv_cancel h22nQ_ne, one_mul, one_mul, hpow_split,
                mul_assoc, robpk_rat_mul_inv_cancel h2nQ_ne, mul_one]
          have h2 := congrArg (fun x : robpk_Rat =>
            robpk_ratInv (robpk_ratOfInt ((2 ^ (2 * n) : Nat) : Int)) *
              (robpk_ratInv (robpk_ratOfInt ((2 ^ (2 * n) : Nat) : Int)) * x)) hmul_both
          have hsimp : ∀ x : robpk_Rat,
              robpk_ratInv (robpk_ratOfInt ((2 ^ (2 * n) : Nat) : Int)) *
                (robpk_ratInv (robpk_ratOfInt ((2 ^ (2 * n) : Nat) : Int)) *
                  (robpk_ratOfInt ((2 ^ (2 * n) : Nat) : Int) * robpk_ratOfInt ((2 ^ (2 * n) : Nat) : Int) * x)) = x := by
            intro x
            calc _ = (robpk_ratOfInt ((2 ^ (2 * n) : Nat) : Int) * robpk_ratInv (robpk_ratOfInt ((2 ^ (2 * n) : Nat) : Int))) *
                     (robpk_ratOfInt ((2 ^ (2 * n) : Nat) : Int) * robpk_ratInv (robpk_ratOfInt ((2 ^ (2 * n) : Nat) : Int))) * x := by
                       poly_ring_r
              _ = x := by rw [robpk_rat_mul_inv_cancel h22nQ_ne, one_mul, one_mul]
          rwa [hsimp, hsimp] at h2
        calc robpk_ratOfInt (boolWalshInt f1 y * boolWalshInt f1 y) *
               robpk_ratInv (robpk_ratOfInt ((2 ^ (2 * n) : Nat) : Int)) *
             (robpk_ratOfInt (boolWalshInt f4 z * boolWalshInt f4 z) *
               robpk_ratInv (robpk_ratOfInt ((2 ^ (2 * n) : Nat) : Int))) *
             robpk_ratDiv ((2 ^ (3 * n) : Nat) : Int)
               ((boolWalshInt f1 y * boolWalshInt f1 y) * (boolWalshInt f4 z * boolWalshInt f4 z)) hd_ne
            = robpk_ratInv (robpk_ratOfInt ((2 ^ (2 * n) : Nat) : Int)) *
              robpk_ratInv (robpk_ratOfInt ((2 ^ (2 * n) : Nat) : Int)) *
              (robpk_ratOfInt (boolWalshInt f1 y * boolWalshInt f1 y) *
               robpk_ratOfInt (boolWalshInt f4 z * boolWalshInt f4 z) *
               robpk_ratDiv ((2 ^ (3 * n) : Nat) : Int)
                 ((boolWalshInt f1 y * boolWalshInt f1 y) * (boolWalshInt f4 z * boolWalshInt f4 z)) hd_ne) := by poly_ring_r
          _ = robpk_ratInv (robpk_ratOfInt ((2 ^ (2 * n) : Nat) : Int)) *
              robpk_ratInv (robpk_ratOfInt ((2 ^ (2 * n) : Nat) : Int)) *
              robpk_ratOfInt ((2 ^ (3 * n) : Nat) : Int) := by rw [hcancel]
          _ = robpk_ratInv (robpk_ratOfInt ((2 ^ n : Nat) : Int)) := hpow_inv
          _ = robpk_ratInv (robpk_ratOfInt ((2 ^ n : Nat) : Int)) * (1 * 1) := by rw [mul_one, mul_one]
  have hcast : ∀ (v : Nat) (F : (Fin v → Bool) → Int),
      cubeSum (fun y => robpk_ratOfInt (F y)) = robpk_ratOfInt (cubeSum F) := by
    intro v F; induction v with
    | zero => rfl
    | succ v' ih' =>
        simp only [cubeSum]
        rw [ih' (fun y => F (bsnoc y false)), ih' (fun y => F (bsnoc y true)), robpk_ratOfInt_add]
  have hinner : ∀ y : Fin n → Bool,
      cubeSum (fun z : Fin n → Bool =>
        robpk_3forrProb f1 y * robpk_3forrProb f4 z *
          (if h1 : boolWalshInt f1 y = 0 then (0 : robpk_Rat)
           else if h4 : boolWalshInt f4 z = 0 then 0
           else robpk_ratDiv ((2 ^ (3 * n) : Nat) : Int)
                  ((boolWalshInt f1 y * boolWalshInt f1 y) * (boolWalshInt f4 z * boolWalshInt f4 z))
                  (by
                    intro h0
                    have hne1 : boolWalshInt f1 y * boolWalshInt f1 y ≠ 0 := by
                      intro h1sq; rcases Int.mul_eq_zero.mp h1sq with h | h <;> exact h1 h
                    have hne4 : boolWalshInt f4 z * boolWalshInt f4 z ≠ 0 := by
                      intro h4sq; rcases Int.mul_eq_zero.mp h4sq with h | h <;> exact h4 h
                    rcases Int.mul_eq_zero.mp h0 with h | h
                    · exact hne1 h
                    · exact hne4 h))) =
      robpk_ratInv (robpk_ratOfInt ((2 ^ n : Nat) : Int)) *
        (robpk_ratOfInt (if boolWalshInt f1 y = 0 then (0 : Int) else 1) *
         robpk_ratOfInt (robpk_walshSupportSize f4)) := by
    intro y
    have hfun : (fun z : Fin n → Bool =>
        robpk_3forrProb f1 y * robpk_3forrProb f4 z *
          (if h1 : boolWalshInt f1 y = 0 then (0 : robpk_Rat)
           else if h4 : boolWalshInt f4 z = 0 then 0
           else robpk_ratDiv ((2 ^ (3 * n) : Nat) : Int)
                  ((boolWalshInt f1 y * boolWalshInt f1 y) * (boolWalshInt f4 z * boolWalshInt f4 z))
                  (by
                    intro h0
                    have hne1 : boolWalshInt f1 y * boolWalshInt f1 y ≠ 0 := by
                      intro h1sq; rcases Int.mul_eq_zero.mp h1sq with h | h <;> exact h1 h
                    have hne4 : boolWalshInt f4 z * boolWalshInt f4 z ≠ 0 := by
                      intro h4sq; rcases Int.mul_eq_zero.mp h4sq with h | h <;> exact h4 h
                    rcases Int.mul_eq_zero.mp h0 with h | h
                    · exact hne1 h
                    · exact hne4 h))) =
        (fun z => (robpk_ratInv (robpk_ratOfInt ((2 ^ n : Nat) : Int)) *
            robpk_ratOfInt (if boolWalshInt f1 y = 0 then (0 : Int) else 1)) *
          robpk_ratOfInt (if boolWalshInt f4 z = 0 then (0 : Int) else 1)) := by
      funext z; rw [hpt y z]; poly_ring_r
    rw [hfun, cubeSum_mul_left, hcast, mul_assoc]; rfl
  simp only [hinner, cubeSum_mul_left, cubeSum_mul_right, hcast]
  rw [robpk_ratDiv_eq_mul_inv _ _ h2n_ne, robpk_ratOfInt_mul]
  unfold robpk_walshSupportSize
  poly_ring_r

/-- Exact bent specialization: for width-4 bent `f1 = f4 = (bentMatchingROBP m).eval` on `n = 2 * m`
    bits, `|supp(W(b_m))| = 2^{2m}` and the CT-product second moment equals `2^{2m} = 2^n`. -/
theorem robpk_4forr_bent_ct_second_moment_eq_pow2 (m : Nat) :
    robpk_walshSupportSize (bentMatchingROBP m).eval = ((2 ^ (2 * m) : Nat) : Int) ∧
    robpk_ratDiv
      (robpk_walshSupportSize (bentMatchingROBP m).eval * robpk_walshSupportSize (bentMatchingROBP m).eval)
      ((2 ^ (2 * m) : Nat) : Int)
      (Int.ne_of_gt (Int.natCast_pos.mpr (Nat.two_pow_pos (2 * m)))) =
      robpk_ratOfInt ((2 ^ (2 * m) : Nat) : Int) := by
  have hsupp : robpk_walshSupportSize (bentMatchingROBP m).eval = ((2 ^ (2 * m) : Nat) : Int) := by
    unfold robpk_walshSupportSize
    have hnz : ∀ y : Fin (2 * m) → Bool, boolWalshInt (bentMatchingROBP m).eval y ≠ 0 := by
      intro y
      have hwb : boolWalshInt (bentMatchingROBP m).eval y = ((2 ^ m : Nat) : Int) * bsign (bentMatching m y) := by
        unfold boolWalshInt
        have hrew : (fun x : Fin (2 * m) → Bool => bsign (xor ((bentMatchingROBP m).eval x) (bitVecDot x y))) =
            (fun x => bsign (xor (bitVecDot y x) (bentMatching m x))) := by
          funext x; rw [bentMatchingROBP_eval m x, bitVecDot_comm x y, Bool.xor_comm]
        rw [hrew, bentMatching_walsh_sum m y]; norm_cast
      rw [hwb]
      have hpos : (0 : Int) < ((2 ^ m : Nat) : Int) := Int.natCast_pos.mpr (Nat.two_pow_pos m)
      cases bentMatching m y with
      | false =>
          change ((2 ^ m : Nat) : Int) * 1 ≠ 0; omega
      | true =>
          change ((2 ^ m : Nat) : Int) * (-1) ≠ 0; omega
    have hfun : (fun y : Fin (2 * m) → Bool => if boolWalshInt (bentMatchingROBP m).eval y = 0 then (0 : Int) else 1) =
        (fun _ => (1 : Int)) := funext fun y => ite_eq_right (hnz y)
    rw [hfun, robpk_cubeSum_const, robpk_intCast_int_eq, Int.mul_one]
  refine ⟨hsupp, ?_⟩
  rw [hsupp]
  have hne : ((2 ^ (2 * m) : Nat) : Int) ≠ 0 := Int.ne_of_gt (Int.natCast_pos.mpr (Nat.two_pow_pos (2 * m)))
  have hneQ : robpk_ratOfInt ((2 ^ (2 * m) : Nat) : Int) ≠ 0 := by
    intro h0; have heq := Quotient.exact h0; change ((2 ^ (2 * m) : Nat) : Int) * 1 = 0 * 1 at heq; omega
  rw [robpk_ratDiv_eq_mul_inv _ _ hne, robpk_ratOfInt_mul, mul_assoc,
      robpk_rat_mul_inv_cancel hneQ, mul_one]

/-- Constructive square-root-free AM-HM / Cauchy-Schwarz inequality over the Boolean hypercube:
    for any strictly positive `a : (Fin v → Bool) → robpk_Rat`,
    `(2^v)^2 ≤ (∑_x a(x)) * (∑_x a(x)^{-1})`. -/
theorem robpk_am_hm_cubeSum {v : Nat} (a : (Fin v → Bool) → robpk_Rat)
    (hpos : ∀ x, (0 : robpk_Rat) < a x) :
    le (robpk_ratOfInt ((2 ^ (2 * v) : Nat) : Int))
       (cubeSum a * cubeSum (fun x => robpk_ratInv (a x))) := by
  have h2 : (robpk_ratOfInt 2 : robpk_Rat) = 1 + 1 := by
    rw [robpk_ratOfInt_eq_intCast]; show natCast 2 = 1 + 1; simp only [natCast, zero_add]
  have hdouble :
      (1 + 1 : robpk_Rat) * (cubeSum a * cubeSum (fun x => robpk_ratInv (a x)) -
                             robpk_ratOfInt ((2 ^ (2 * v) : Nat) : Int)) =
      cubeSum (fun x : Fin v → Bool => cubeSum (fun y : Fin v → Bool =>
        (a x - a y) * (a x - a y) * (robpk_ratInv (a x) * robpk_ratInv (a y)))) := by
    have hpt : ∀ x y : Fin v → Bool,
        (a x - a y) * (a x - a y) * (robpk_ratInv (a x) * robpk_ratInv (a y)) =
          a x * robpk_ratInv (a y) + a y * robpk_ratInv (a x) - (1 + 1) := by
      intro x y
      have hnx : a x ≠ 0 := (ne_of_lt (hpos x)).symm
      have hny : a y ≠ 0 := (ne_of_lt (hpos y)).symm
      calc (a x - a y) * (a x - a y) * (robpk_ratInv (a x) * robpk_ratInv (a y))
          = (a x * robpk_ratInv (a x)) * (a x * robpk_ratInv (a y)) +
            (a y * robpk_ratInv (a y)) * (a y * robpk_ratInv (a x)) -
            (1 + 1) * ((a x * robpk_ratInv (a x)) * (a y * robpk_ratInv (a y))) := by poly_ring_r
        _ = a x * robpk_ratInv (a y) + a y * robpk_ratInv (a x) - (1 + 1) := by
            rw [robpk_rat_mul_inv_cancel hnx, robpk_rat_mul_inv_cancel hny]; poly_ring_r
    have hsum1 : cubeSum (fun x : Fin v → Bool => cubeSum (fun y : Fin v → Bool =>
        a x * robpk_ratInv (a y))) = cubeSum a * cubeSum (fun y => robpk_ratInv (a y)) := by
      simp only [cubeSum_mul_left, cubeSum_mul_right]
    have hsum2 : cubeSum (fun x : Fin v → Bool => cubeSum (fun y : Fin v → Bool =>
        a y * robpk_ratInv (a x))) = cubeSum a * cubeSum (fun y => robpk_ratInv (a y)) := by
      rw [cubeSum_comm]
      simp only [cubeSum_mul_left, cubeSum_mul_right]
    have hsum_const : cubeSum (fun _ : Fin v → Bool => cubeSum (fun _ : Fin v → Bool => (1 + 1 : robpk_Rat))) =
        (1 + 1) * robpk_ratOfInt ((2 ^ (2 * v) : Nat) : Int) := by
      rw [robpk_cubeSum_const v (1 + 1 : robpk_Rat), robpk_cubeSum_const v]
      rw [← robpk_ratOfInt_eq_intCast, ← mul_assoc, ← robpk_ratOfInt_mul, ← Int.natCast_mul, ← Nat.pow_add]
      have h2v : v + v = 2 * v := by omega
      rw [h2v, mul_comm]
    have hsplit : cubeSum (fun x : Fin v → Bool => cubeSum (fun y : Fin v → Bool =>
        (a x - a y) * (a x - a y) * (robpk_ratInv (a x) * robpk_ratInv (a y)))) =
        cubeSum (fun x => cubeSum (fun y => a x * robpk_ratInv (a y))) +
        cubeSum (fun x => cubeSum (fun y => a y * robpk_ratInv (a x))) -
        cubeSum (fun _ : Fin v → Bool => cubeSum (fun _ : Fin v → Bool => (1 + 1 : robpk_Rat))) := by
      have hrew : (fun x : Fin v → Bool => cubeSum (fun y : Fin v → Bool =>
          (a x - a y) * (a x - a y) * (robpk_ratInv (a x) * robpk_ratInv (a y)))) =
          (fun x => cubeSum (fun y => a x * robpk_ratInv (a y)) +
                    cubeSum (fun y => a y * robpk_ratInv (a x)) +
                    -(cubeSum (fun _ : Fin v → Bool => (1 + 1 : robpk_Rat)))) := by
        funext x
        have hrew2 : (fun y : Fin v → Bool =>
            (a x - a y) * (a x - a y) * (robpk_ratInv (a x) * robpk_ratInv (a y))) =
            (fun y => a x * robpk_ratInv (a y) + a y * robpk_ratInv (a x) + -(1 + 1)) := by
          funext y; rw [hpt x y, sub_eq_add_neg]
        rw [hrew2, cubeSum_add, cubeSum_add, cubeSum_neg]
      rw [hrew, cubeSum_add, cubeSum_add, cubeSum_neg, sub_eq_add_neg]
    rw [hsplit, hsum1, hsum2, hsum_const]; poly_ring_r
  have hnn : le (0 : robpk_Rat)
      ((1 + 1 : robpk_Rat) * (cubeSum a * cubeSum (fun x => robpk_ratInv (a x)) -
                              robpk_ratOfInt ((2 ^ (2 * v) : Nat) : Int))) := by
    rw [hdouble]
    exact robpk_cubeSum_nonneg (fun x => robpk_cubeSum_nonneg (fun y =>
      mul_nonneg (mul_self_nonneg _)
        (Or.inl (mul_pos (robpk_ratInv_pos (hpos x)) (robpk_ratInv_pos (hpos y))))))
  rw [le_iff_sub_nonneg]
  have h2pos : (0 : robpk_Rat) < (1 + 1 : robpk_Rat) := add_pos LinearOrderedCommRing.zero_lt_one LinearOrderedCommRing.zero_lt_one
  have h2inv_pos : (0 : robpk_Rat) < robpk_ratInv (1 + 1 : robpk_Rat) := robpk_ratInv_pos h2pos
  have h2ne : (1 + 1 : robpk_Rat) ≠ 0 := (ne_of_lt h2pos).symm
  have hmul := mul_le_mul_of_nonneg_left_ord (Or.inl h2inv_pos) hnn
  rw [mul_zero, ← mul_assoc, mul_comm (robpk_ratInv _), robpk_rat_mul_inv_cancel h2ne, one_mul] at hmul
  exact hmul

/-- **Universal Information-Theoretic `4`-Forrelation `(y, z)` Sign-Problem Lower Bound
    (`robpk_4forr_bent_l1_sign_problem`)**:
    for ANY strictly positive joint probability distribution `Q(y, z)` on `{0, 1}^{2m} × {0, 1}^{2m}`
    (`∑_{y, z} Q(y, z) = 1`), the second moment `2^{-6m} ∑_{y, z} Q(y, z)^{-1}` of the unbiased
    importance estimator for `Phi_4(b_m, f2, f3, b_m)` is at least `2^{2m}`. -/
theorem robpk_4forr_bent_l1_sign_problem (m : Nat)
    (Q : (Fin (2 * m) → Bool) → (Fin (2 * m) → Bool) → robpk_Rat)
    (hpos : ∀ y z, (0 : robpk_Rat) < Q y z)
    (hsum : cubeSum (fun y => cubeSum (fun z => Q y z)) = (1 : robpk_Rat)) :
    le (robpk_ratOfInt ((2 ^ (2 * m) : Nat) : Int))
       (robpk_ratInv (robpk_ratOfInt ((2 ^ (6 * m) : Nat) : Int)) *
         cubeSum (fun y => cubeSum (fun z => robpk_ratInv (Q y z)))) := by
  let a : (Fin (2 * m + 2 * m) → Bool) → robpk_Rat := fun u => Q (splitLeft u) (splitRight u)
  have hapos : ∀ u, (0 : robpk_Rat) < a u := fun u => hpos (splitLeft u) (splitRight u)
  have hca : cubeSum a = 1 := by
    unfold a; rw [cubeSum_appendVec (fun y z => Q y z)]; exact hsum
  have hci : cubeSum (fun u => robpk_ratInv (a u)) =
      cubeSum (fun y => cubeSum (fun z => robpk_ratInv (Q y z))) := by
    unfold a; exact cubeSum_appendVec (fun y z => robpk_ratInv (Q y z))
  have ham := robpk_am_hm_cubeSum a hapos
  rw [hca, one_mul, hci] at ham
  have h6pos : (0 : robpk_Rat) < robpk_ratOfInt ((2 ^ (6 * m) : Nat) : Int) :=
    robpk_ratOfInt_pos (Int.natCast_pos.mpr (Nat.two_pow_pos (6 * m)))
  have h6inv_pos : (0 : robpk_Rat) < robpk_ratInv (robpk_ratOfInt ((2 ^ (6 * m) : Nat) : Int)) :=
    robpk_ratInv_pos h6pos
  have h6ne : robpk_ratOfInt ((2 ^ (6 * m) : Nat) : Int) ≠ 0 := (ne_of_lt h6pos).symm
  have hscaled := mul_le_mul_of_nonneg_left_ord (Or.inl h6inv_pos) ham
  have h8eq : robpk_ratOfInt ((2 ^ (2 * (2 * m + 2 * m)) : Nat) : Int) =
      robpk_ratOfInt ((2 ^ (6 * m) : Nat) : Int) * robpk_ratOfInt ((2 ^ (2 * m) : Nat) : Int) := by
    rw [← robpk_ratOfInt_mul, ← Int.natCast_mul, ← Nat.pow_add]
    congr 2; congr 1; omega
  rw [h8eq, ← mul_assoc, mul_comm (robpk_ratInv _), robpk_rat_mul_inv_cancel h6ne, one_mul] at hscaled
  exact hscaled

-- Constructive Myhill-Nerode Exponential ROBP Width Lower Bounds

private theorem robpk_exists_fin_diff {r : Nat} {a b : Fin r → Bool} (hne : a ≠ b) :
    ∃ j : Fin r, a j ≠ b j := by
  let p : Fin r → Bool := fun j => decide (a j ≠ b j)
  have hnotall : ¬ ∀ j : Fin r, p j = false := by
    intro hall; apply hne; funext j
    have hj := hall j; dsimp only [p] at hj
    by_cases h : a j = b j
    · exact h
    · simp [h] at hj
  have hfind : ∀ (L : List (Fin r)), (¬ ∀ j ∈ L, p j = false) → ∃ j ∈ L, p j = true := by
    intro L; induction L with
    | nil => intro hn; exfalso; exact hn (fun _ h => nomatch h)
    | cons x xs ih =>
        intro hn
        cases hpx : p x with
        | true => exact ⟨x, List.mem_cons_self .., hpx⟩
        | false =>
            have hxs : ¬ ∀ j ∈ xs, p j = false := fun hall => hn (fun j hj => by
              rcases List.mem_cons.mp hj with rfl | hmem
              · exact hpx
              · exact hall j hmem)
            obtain ⟨j, hjm, hpj⟩ := ih hxs
            exact ⟨j, List.mem_cons_of_mem x hjm, hpj⟩
  obtain ⟨j, _, hpj⟩ := hfind (List.finRange r) (fun hall => hnotall (fun j => hall j (List.mem_finRange j)))
  dsimp only [p] at hpj
  exact ⟨j, of_decide_eq_true hpj⟩

/-- **General Myhill-Nerode Induced-Matching ROBP Width Lower Bound (`robpk_induced_matching_width_lb`)**:
    if a Boolean function `f : (Fin (k + m) → Bool) → Bool` admits `r` prefix patterns
    `prefBits : (Fin r → Bool) → (Fin k → Bool)` and `r` suffix probes `probe : Fin r → (Fin m → Bool)`
    such that `f (appendVec (prefBits a) (probe j)) ⊕ f (appendVec (prefBits a) base) = a j` for all
    `a : Fin r → Bool` and `j : Fin r`, then EVERY ROBP `P : ROBP (k + m) w` computing `f` must
    have width `w ≥ 2^r`. -/
theorem robpk_induced_matching_width_lb {k m w r : Nat}
    (P : ROBP (k + m) w) (f : (Fin (k + m) → Bool) → Bool) (heval : ∀ x, P.eval x = f x)
    (prefBits : (Fin r → Bool) → (Fin k → Bool))
    (base : Fin m → Bool) (probe : Fin r → (Fin m → Bool))
    (hmatch : ∀ (a : Fin r → Bool) (j : Fin r),
      xor (f (appendVec (prefBits a) (probe j))) (f (appendVec (prefBits a) base)) = a j) :
    2 ^ r ≤ w := by
  let pref : Fin (2 ^ r) → (Fin k → Bool) := fun idx => prefBits (decodeBits idx)
  apply robp_width_ge_of_distinct_residuals P f heval pref
  intro i1 i2 hne
  have hbits_ne : decodeBits i1 ≠ decodeBits i2 := fun h => hne (by
    rw [← encodeBits_decodeBits i1, ← encodeBits_decodeBits i2, h])
  obtain ⟨j, hj⟩ := robpk_exists_fin_diff hbits_ne
  by_cases hbase : f (appendVec (pref i1) base) = f (appendVec (pref i2) base)
  · refine ⟨probe j, fun hprobe => hj ?_⟩
    rw [← hmatch (decodeBits i1) j, ← hmatch (decodeBits i2) j]
    dsimp only [pref] at hprobe hbase
    rw [hprobe, hbase]
  · exact ⟨base, hbase⟩

private def robpk_pairPartner {m : Nat} (j : Fin (2 * m)) : Fin (2 * m) :=
  if h : j.val % 2 = 0 then ⟨j.val + 1, by omega⟩ else ⟨j.val - 1, by omega⟩

private theorem robpk_bentMatching_flip :
    (m : Nat) → (u : Fin (2 * m) → Bool) → (j : Fin (2 * m)) →
    xor (bentMatching m (vecXor u (singleMask j))) (bentMatching m u) = u (robpk_pairPartner j)
  | 0, _, j => j.elim0
  | m + 1, u, j => by
      let u0 : Fin (2 * m) → Bool := fun t => u ⟨t.val, by omega⟩
      let s0 : Fin (2 * m) → Bool := fun t => singleMask j ⟨t.val, by omega⟩
      have hstep : bentMatching (m + 1) (vecXor u (singleMask j)) =
          xor (bentMatching m (vecXor u0 s0))
              (xor (u ⟨2 * m, by omega⟩) (singleMask j ⟨2 * m, by omega⟩) &&
               xor (u ⟨2 * m + 1, by omega⟩) (singleMask j ⟨2 * m + 1, by omega⟩)) := rfl
      have hbase : bentMatching (m + 1) u =
          xor (bentMatching m u0) (u ⟨2 * m, by omega⟩ && u ⟨2 * m + 1, by omega⟩) := rfl
      rw [hstep, hbase]
      by_cases hlt : j.val < 2 * m
      · let j0 : Fin (2 * m) := ⟨j.val, hlt⟩
        have hs0 : s0 = singleMask j0 := by
          funext t; unfold s0 singleMask j0
          by_cases ht : t.val = j.val
          · have he2 : t = ⟨j.val, hlt⟩ := Fin.ext ht
            have he1 : (⟨t.val, by omega⟩ : Fin (2 * (m + 1))) = j := Fin.ext ht
            rw [he1, he2]; simp only [decide_true]
          · have he1 : (⟨t.val, by omega⟩ : Fin (2 * (m + 1))) ≠ j := fun h => ht (congrArg Fin.val h)
            have he2 : t ≠ ⟨j.val, hlt⟩ := fun h => ht (congrArg Fin.val h)
            simp only [he1, he2, decide_false]
        have hsm0 : singleMask j ⟨2 * m, by omega⟩ = false := by
          unfold singleMask; have hne : (⟨2 * m, by omega⟩ : Fin (2 * (m + 1))) ≠ j := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          simp [hne]
        have hsm1 : singleMask j ⟨2 * m + 1, by omega⟩ = false := by
          unfold singleMask; have hne : (⟨2 * m + 1, by omega⟩ : Fin (2 * (m + 1))) ≠ j := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          simp [hne]
        rw [hs0, hsm0, hsm1, Bool.xor_false, Bool.xor_false]
        have hcancel : ∀ a b c : Bool, xor (xor a c) (xor b c) = xor a b := by decide
        rw [hcancel, robpk_bentMatching_flip m u0 j0]
        dsimp only [u0, j0, robpk_pairPartner]
        by_cases hev : j.val % 2 = 0 <;> simp [hev]
      · have hs0 : s0 = vecZero := by
          funext t; unfold s0 singleMask vecZero zeroVec
          have hne : (⟨t.val, by omega⟩ : Fin (2 * (m + 1))) ≠ j := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          simp [hne]
        have hxor0 : vecXor u0 vecZero = u0 := by
          funext t; unfold vecXor vecZero zeroVec; cases u0 t <;> rfl
        rw [hs0, hxor0]
        have hcancel : ∀ a b c : Bool, xor (xor a b) (xor a c) = xor b c := by decide
        rw [hcancel]
        by_cases hj0 : j.val = 2 * m
        · have hsm0 : singleMask j ⟨2 * m, by omega⟩ = true := by
            unfold singleMask; have heq : (⟨2 * m, by omega⟩ : Fin (2 * (m + 1))) = j := Fin.ext hj0.symm
            simp [heq]
          have hsm1 : singleMask j ⟨2 * m + 1, by omega⟩ = false := by
            unfold singleMask; have hne : (⟨2 * m + 1, by omega⟩ : Fin (2 * (m + 1))) ≠ j := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            simp [hne]
          rw [hsm0, hsm1]
          have hp : robpk_pairPartner j = ⟨2 * m + 1, by omega⟩ := by
            unfold robpk_pairPartner; have hev : j.val % 2 = 0 := by omega
            simp only [hev, ↓reduceDIte]; ext; dsimp; omega
          rw [hp]
          cases u ⟨2 * m, by omega⟩ <;> cases u ⟨2 * m + 1, by omega⟩ <;> rfl
        · have hj1 : j.val = 2 * m + 1 := by have := j.isLt; omega
          have hsm0 : singleMask j ⟨2 * m, by omega⟩ = false := by
            unfold singleMask; have hne : (⟨2 * m, by omega⟩ : Fin (2 * (m + 1))) ≠ j := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            simp [hne]
          have hsm1 : singleMask j ⟨2 * m + 1, by omega⟩ = true := by
            unfold singleMask; have heq : (⟨2 * m + 1, by omega⟩ : Fin (2 * (m + 1))) = j := Fin.ext hj1.symm
            simp [heq]
          rw [hsm0, hsm1]
          have hp : robpk_pairPartner j = ⟨2 * m, by omega⟩ := by
            unfold robpk_pairPartner; have hodd : ¬ (j.val % 2 = 0) := by omega
            simp only [hodd, ↓reduceDIte]; ext; dsimp; omega
          rw [hp]
          cases u ⟨2 * m, by omega⟩ <;> cases u ⟨2 * m + 1, by omega⟩ <;> rfl

/-- **AA15 2-Block Suffix-XOR Fold Exponential ROBP Width Lower Bound (`robpk_aa15_block_fold_width_lb`)**:
    for ANY `m : Nat` and ANY right-block function `f2 : (Fin (2 * m) → Bool) → Bool`, the 2-block
    folded function `F(w0, w1) = bentMatching m (vecXor w0 w1) ⊕ f2 w1` on `2*m + 2*m` bits
    requires ROBP width `w ≥ 2^(2 * m)` across the block cut. -/
theorem robpk_aa15_block_fold_width_lb (m w : Nat)
    (f2 : (Fin (2 * m) → Bool) → Bool)
    (P : ROBP (2 * m + 2 * m) w)
    (heval : ∀ z, P.eval z = xor (bentMatching m (vecXor (splitLeft z) (splitRight z))) (f2 (splitRight z))) :
    2 ^ (2 * m) ≤ w := by
  let F : (Fin (2 * m + 2 * m) → Bool) → Bool :=
    fun z => xor (bentMatching m (vecXor (splitLeft z) (splitRight z))) (f2 (splitRight z))
  apply robp_width_ge_of_distinct_residuals P F heval (fun idx => decodeBits idx)
  intro i1 i2 hne
  have hbits_ne : decodeBits i1 ≠ decodeBits i2 := fun h => hne (by
    rw [← encodeBits_decodeBits i1, ← encodeBits_decodeBits i2, h])
  obtain ⟨j, hj⟩ := robpk_exists_fin_diff hbits_ne
  by_cases hbase : F (appendVec (decodeBits i1) vecZero) = F (appendVec (decodeBits i2) vecZero)
  · refine ⟨singleMask (robpk_pairPartner j), fun hprobe => hj ?_⟩
    have hdiff : ∀ u : Fin (2 * m) → Bool,
        xor (F (appendVec u (singleMask (robpk_pairPartner j)))) (F (appendVec u vecZero)) =
          xor (u j) (xor (f2 (singleMask (robpk_pairPartner j))) (f2 vecZero)) := by
      intro u
      dsimp only [F]
      rw [splitLeft_appendVec, splitRight_appendVec, splitLeft_appendVec, splitRight_appendVec]
      have hxz : vecXor u vecZero = u := by funext t; unfold vecXor vecZero zeroVec; cases u t <;> rfl
      rw [hxz]
      have hpp : robpk_pairPartner (robpk_pairPartner j) = j := by
        unfold robpk_pairPartner
        by_cases hev : j.val % 2 = 0
        · have hodd : ¬ ((j.val + 1) % 2 = 0) := by omega
          simp only [hev, ↓reduceDIte, hodd]
          ext; dsimp
        · have hev2 : (j.val - 1) % 2 = 0 := by omega
          simp only [hev, ↓reduceDIte, hev2]
          ext; dsimp; omega
      have hfl := robpk_bentMatching_flip m u (robpk_pairPartner j)
      rw [hpp] at hfl
      have hrearr : ∀ a b c d : Bool, xor (xor a c) (xor b d) = xor (xor a b) (xor c d) := by decide
      rw [hrearr, hfl]
    have h1 := hdiff (decodeBits i1)
    have h2 := hdiff (decodeBits i2)
    rw [hprobe, hbase, h2] at h1
    have hxor_cancel : ∀ a b c : Bool, xor a c = xor b c → a = b := by decide
    exact hxor_cancel _ _ _ h1.symm
  · exact ⟨vecZero, hbase⟩

/-- **Clock-MUX Exponential ROBP Width Lower Bound (`robpk_clock_mux_width_lb`)**:
    for any `T ≤ 2^r`, reading `T` data bits before the `r`-bit clock register in
    `MUX(x, t) = x[encodeBits t]` requires ROBP width `w ≥ 2^T`. -/
theorem robpk_clock_mux_width_lb {T r w : Nat} (hT : T ≤ 2 ^ r)
    (P : ROBP (T + r) w)
    (heval : ∀ z : Fin (T + r) → Bool,
      P.eval z =
        if h : (encodeBits (splitRight (m := T) (n := r) z)).val < T then
          splitLeft (m := T) (n := r) z ⟨(encodeBits (splitRight (m := T) (n := r) z)).val, h⟩
        else false) :
    2 ^ T ≤ w := by
  let muxFn : (Fin (T + r) → Bool) → Bool := fun z =>
    if h : (encodeBits (splitRight (m := T) (n := r) z)).val < T then
      splitLeft (m := T) (n := r) z ⟨(encodeBits (splitRight (m := T) (n := r) z)).val, h⟩
    else false
  apply robp_width_ge_of_distinct_residuals P muxFn heval (fun idx => decodeBits idx)
  intro i1 i2 hne
  have hbits_ne : decodeBits i1 ≠ decodeBits i2 := fun h => hne (by
    rw [← encodeBits_decodeBits i1, ← encodeBits_decodeBits i2, h])
  obtain ⟨j, hj⟩ := robpk_exists_fin_diff hbits_ne
  refine ⟨decodeBits ⟨j.val, Nat.lt_of_lt_of_le j.isLt hT⟩, ?_⟩
  dsimp only [muxFn]
  rw [splitLeft_appendVec, splitRight_appendVec, splitLeft_appendVec, splitRight_appendVec,
      encodeBits_decodeBits]
  simp only [j.isLt, ↓reduceDIte]
  exact hj

-- Derandomization Barriers: Raw-Estimator PRG Impossibility & Small-Bias Failure

/-- Unpermuted width-2 ROBP computing the linear parity function `x ↦ bitVecDot a x`. -/
def robpk_linearParityROBP2 {n : Nat} (a : Fin n → Bool) : ROBP n 2 where
  start := ⟨0, by decide⟩
  step i b s :=
    if a i && b then ⟨1 - s.val, by omega⟩ else s
  accept s := decide (s.val = 1)

theorem robpk_linearParityROBP2_eval {n : Nat} (a : Fin n → Bool) (x : Fin n → Bool) :
    (robpk_linearParityROBP2 a).eval x = bitVecDot a x := by
  have hrun : ∀ (k : Nat) (av xv : Fin k → Bool),
      (robpk_linearParityROBP2 av).run xv = if bitVecDot av xv then ⟨1, by decide⟩ else ⟨0, by decide⟩ := by
    intro k; induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
        intro av xv
        unfold ROBP.run
        simp only [ROBP.runFrom]
        have hd : (robpk_linearParityROBP2 av).dropLast = robpk_linearParityROBP2 (fun j => av j.castSucc) := rfl
        rw [hd]
        change (robpk_linearParityROBP2 av).step (Fin.last k) (xv (Fin.last k))
          ((robpk_linearParityROBP2 (fun j => av j.castSucc)).run (fun j => xv j.castSucc)) = _
        rw [ih (fun j => av j.castSucc) (fun j => xv j.castSucc)]
        unfold robpk_linearParityROBP2 bitVecDot
        simp only [finXor]
        have hstep : ∀ p a b : Bool,
            (if a && b then (⟨1 - (if p then (⟨1, by decide⟩ : Fin 2) else ⟨0, by decide⟩).val, by omega⟩ : Fin 2)
             else (if p then ⟨1, by decide⟩ else ⟨0, by decide⟩)) =
            (if xor p (a && b) then ⟨1, by decide⟩ else ⟨0, by decide⟩) := by decide
        exact hstep _ _ _
  unfold ROBP.eval
  rw [hrun n a x]
  cases bitVecDot a x <;> rfl

/-- **Universal Black-Box PRG Barrier on the Raw Uniform-`y` Walsh Estimator
    (`robpk_no_prg_raw_walsh_estimator`)**:
    for ANY deterministic generator `G : Fin M → (Fin n → Bool)` with `1 ≤ M`, picking the
    width-2 unpermuted ROBP `P_a := robpk_linearParityROBP2 (G 0)` and `g ≡ false`:
    1. True `2`-Forrelation sum is `2^n` (normalized `Phi(P_a, 0) = 2^{-n/2}`);
    2. `X_int(y) ≥ 0` everywhere and `X_int(G 0) = 2^n`, so the empirical generator sum satisfies
       `∑_{s : Fin M} X_int(G s) ≥ 2^n` (normalized empirical average `≥ 2^{n/2} / M`).
    Thus no generator with `M < 2^{n/2}` (seed length `< n/2`) can fool the raw estimator `X_int`
    even for width-2 ROBPs. -/
theorem robpk_no_prg_raw_walsh_estimator {n M : Nat} (hM : 1 ≤ M)
    (G : Fin M → (Fin n → Bool)) :
    let a := G ⟨0, hM⟩
    let f := (robpk_linearParityROBP2 a).eval
    phaseSum (forrelationPhase f (fun _ => false)) = ((2 ^ n : Nat) : Int) ∧
    ((2 ^ n : Nat) : Int) ≤ finSum (fun s : Fin M => robpk_2forrEstimatorInt f (fun _ => false) (G s)) := by
  intro a f
  have hwalsh : ∀ y : Fin n → Bool,
      boolWalshInt f y = if encodeBits y = encodeBits a then ((2 ^ n : Nat) : Int) else 0 := by
    intro y
    unfold boolWalshInt f
    have hrew : (fun x : Fin n → Bool => bsign (xor ((robpk_linearParityROBP2 a).eval x) (bitVecDot x y))) =
        (fun x => bsign (bitVecDot x (vecXor a y))) := by
      funext x
      rw [robpk_linearParityROBP2_eval, bitVecDot_comm a x, bitVecDot_xor_right]
    rw [hrew]
    change phaseSum (fun x => bitVecDot x (vecXor a y)) = _
    rw [phaseSum_bitVecDot]
    by_cases hya : encodeBits y = encodeBits a
    · have hy : y = a := by rw [← decodeBits_encodeBits y, ← decodeBits_encodeBits a, hya]
      rw [hy]
      have hz : vecXor a a = vecZero := by funext i; unfold vecXor vecZero zeroVec; cases a i <;> rfl
      rw [ite_eq_left hz, ite_eq_left rfl]; norm_cast
    · have hya' : y ≠ a := fun h => hya (congrArg encodeBits h)
      have hne : vecXor a y ≠ vecZero := fun h => hya' (by
        funext i; have hi := congrFun h i; unfold vecXor vecZero zeroVec at hi
        cases ha : a i <;> cases hy : y i <;> simp [ha, hy] at hi ⊢)
      rw [ite_eq_right hne, ite_eq_right hya]
  have htrue : phaseSum (forrelationPhase f (fun _ => false)) = ((2 ^ n : Nat) : Int) := by
    rw [forrelation_eq_walsh_dot]
    have hrew : (fun y : Fin n → Bool => boolWalshInt f y * bsign false) =
        (fun y => if encodeBits y = encodeBits a then ((2 ^ n : Nat) : Int) else 0) := by
      funext y; rw [hwalsh y]
      change (if encodeBits y = encodeBits a then ((2 ^ n : Nat) : Int) else 0) * 1 = _
      rw [Int.mul_one]
    rw [hrew, cubeSum_eq_finSum (R := Int)]
    have hrew2 : (fun idx : Fin (2 ^ n) =>
          if encodeBits (decodeBits idx) = encodeBits a then ((2 ^ n : Nat) : Int) else 0) =
        (fun idx : Fin (2 ^ n) => if idx = encodeBits a then ((2 ^ n : Nat) : Int) else 0) := by
      funext idx; rw [encodeBits_decodeBits]
    rw [hrew2, finSum_single]
  refine ⟨htrue, ?_⟩
  have hpt : ∀ s : Fin M,
      (if s = ⟨0, hM⟩ then ((2 ^ n : Nat) : Int) else 0) ≤
        robpk_2forrEstimatorInt f (fun _ => false) (G s) := by
    intro s
    unfold robpk_2forrEstimatorInt
    rw [hwalsh (G s)]
    change _ ≤ (if encodeBits (G s) = encodeBits a then ((2 ^ n : Nat) : Int) else 0) * 1
    rw [Int.mul_one]
    by_cases hs : s = ⟨0, hM⟩
    · subst hs; rw [ite_eq_left rfl, ite_eq_left rfl]; exact Int.le_refl _
    · rw [ite_eq_right hs]
      by_cases hga : encodeBits (G s) = encodeBits a
      · rw [ite_eq_left hga]; exact Int.natCast_nonneg _
      · rw [ite_eq_right hga]; exact Int.le_refl 0
  have hsum := robpk_finSum_le_of_pointwise hpt
  rw [finSum_single] at hsum
  exact hsum

/-- **Exponentially Small-Bias Distribution Breaking Width-4 Bent `2`-Forrelation
    (`robpk_bent_zero_set_small_bias_breaks`)**:
    let `S_0 = { y : Fin (2 * m) → Bool | bentMatching m y = false }`. Then:
    1. Exact size: `2 * |S_0| = 2^{2m} + 2^m`;
    2. Exact linear bias on every nonzero `α`: `2 * ∑_{y ∈ S_0} (-1)^{y · α} = 2^m * (-1)^{b_m(α)}`,
       so every nonzero character has bias `± 1 / (2^m + 1)` (exponentially small);
    3. On `(bentMatchingROBP m, const false)`, the uniform-`y` estimator equals `+2^m` (normalized `+1`)
       on EVERY element of `S_0`, yielding empirical average `+1` vs. true `2`-Forrelation `2^{-m}`. -/
theorem robpk_bent_zero_set_small_bias_breaks (m : Nat) :
    let ind0 := fun y : Fin (2 * m) → Bool => if bentMatching m y = false then (1 : Int) else 0
    2 * cubeSum ind0 = ((2 ^ (2 * m) : Nat) : Int) + ((2 ^ m : Nat) : Int) ∧
    (∀ α : Fin (2 * m) → Bool, α ≠ vecZero →
      2 * cubeSum (fun y => ind0 y * bsign (bitVecDot y α)) =
        ((2 ^ m : Nat) : Int) * bsign (bentMatching m α)) ∧
    (∀ y : Fin (2 * m) → Bool, bentMatching m y = false →
      robpk_2forrEstimatorInt (bentMatchingROBP m).eval (fun _ => false) y = ((2 ^ m : Nat) : Int)) ∧
    phaseSum (forrelationPhase (bentMatchingROBP m).eval (fun _ => false)) = ((2 ^ (2 * m) : Nat) : Int) := by
  intro ind0
  have hind_id : ∀ y : Fin (2 * m) → Bool, 2 * ind0 y = 1 + bsign (bentMatching m y) := by
    intro y; dsimp only [ind0]; cases bentMatching m y <;> rfl
  have hsum_bent : cubeSum (fun y : Fin (2 * m) → Bool => bsign (bentMatching m y)) = ((2 ^ m : Nat) : Int) := by
    have h0 := bentMatching_walsh_sum m vecZero
    have hrew : (fun y : Fin (2 * m) → Bool => bsign (xor (bitVecDot vecZero y) (bentMatching m y))) =
        (fun y => bsign (bentMatching m y)) := by
      funext y
      have hd : bitVecDot vecZero y = false := by rw [bitVecDot_comm]; exact bitVecDot_zero_right y
      rw [hd, Bool.false_xor]
    have hb0 : ∀ k : Nat, bentMatching k vecZero = false := by
      intro k; induction k with
      | zero => rfl
      | succ k ih =>
          simp only [bentMatching]
          have hsub : (fun j : Fin (2 * k) => vecZero (v := 2 * (k + 1)) ⟨j.val, by omega⟩) = vecZero := rfl
          rw [hsub, ih]; rfl
    rw [hrew, hb0 m] at h0
    change cubeSum (fun y => bsign (bentMatching m y)) = (2 ^ m : Int) * 1 at h0
    rw [Int.mul_one] at h0
    norm_cast at h0 ⊢
  have hcard : 2 * cubeSum ind0 = ((2 ^ (2 * m) : Nat) : Int) + ((2 ^ m : Nat) : Int) := by
    rw [← cubeSum_mul_left]
    have hfun : (fun y : Fin (2 * m) → Bool => 2 * ind0 y) = (fun y => (1 : Int) + bsign (bentMatching m y)) :=
      funext hind_id
    rw [hfun, cubeSum_add, robpk_cubeSum_const, robpk_intCast_int_eq, Int.mul_one, hsum_bent]
  have hbias : ∀ α : Fin (2 * m) → Bool, α ≠ vecZero →
      2 * cubeSum (fun y => ind0 y * bsign (bitVecDot y α)) =
        ((2 ^ m : Nat) : Int) * bsign (bentMatching m α) := by
    intro α hα
    rw [← cubeSum_mul_left]
    have hfun : (fun y : Fin (2 * m) → Bool => 2 * (ind0 y * bsign (bitVecDot y α))) =
        (fun y => bsign (bitVecDot y α) + bsign (xor (bitVecDot α y) (bentMatching m y))) := by
      funext y
      calc 2 * (ind0 y * bsign (bitVecDot y α)) = (2 * ind0 y) * bsign (bitVecDot y α) := by poly_ring_r
        _ = (1 + bsign (bentMatching m y)) * bsign (bitVecDot y α) := by rw [hind_id y]
        _ = bsign (bitVecDot y α) + bsign (xor (bitVecDot α y) (bentMatching m y)) := by
            rw [bitVecDot_comm α y, bsign_xor]; poly_ring_r
    rw [hfun, cubeSum_add]
    have hlin : cubeSum (fun y : Fin (2 * m) → Bool => bsign (bitVecDot y α)) = 0 := by
      change phaseSum (fun y => bitVecDot y α) = 0
      rw [phaseSum_bitVecDot]; simp [hα]
    rw [hlin, Int.zero_add, bentMatching_walsh_sum m α]
    norm_cast
  have hwalsh_bent : ∀ y : Fin (2 * m) → Bool,
      boolWalshInt (bentMatchingROBP m).eval y = ((2 ^ m : Nat) : Int) * bsign (bentMatching m y) := by
    intro y
    unfold boolWalshInt
    have hrew : (fun x : Fin (2 * m) → Bool => bsign (xor ((bentMatchingROBP m).eval x) (bitVecDot x y))) =
        (fun x => bsign (xor (bitVecDot y x) (bentMatching m x))) := by
      funext x; rw [bentMatchingROBP_eval m x, bitVecDot_comm x y, Bool.xor_comm]
    rw [hrew, bentMatching_walsh_sum m y]; norm_cast
  have hest : ∀ y : Fin (2 * m) → Bool, bentMatching m y = false →
      robpk_2forrEstimatorInt (bentMatchingROBP m).eval (fun _ => false) y = ((2 ^ m : Nat) : Int) := by
    intro y hy
    unfold robpk_2forrEstimatorInt
    rw [hwalsh_bent y, hy]; simp [bsign]
  have htrue : phaseSum (forrelationPhase (bentMatchingROBP m).eval (fun _ => false)) = ((2 ^ (2 * m) : Nat) : Int) := by
    rw [forrelation_eq_walsh_dot]
    have hfun : (fun y : Fin (2 * m) → Bool => boolWalshInt (bentMatchingROBP m).eval y * bsign false) =
        (fun y => ((2 ^ m : Nat) : Int) * bsign (bentMatching m y)) := by
      funext y; rw [hwalsh_bent y]; change _ * 1 = _; rw [Int.mul_one]
    rw [hfun, cubeSum_mul_left, hsum_bent, ← Int.natCast_mul, ← Nat.pow_add]
    congr 1; congr 1; omega
  exact ⟨hcard, hbias, hest, htrue⟩

end PvPCore
