/-
  PvPCore/QuadraticOrder.lean
  Constructive real-embedding orders for quadratic integer rings `Z[sqrt(d)]`.
  Signed squares give a decidable positivity test; nonsquareness of `d` gives trichotomy.
-/

import PvPCore.Algebra
import PvPCore.Tactics

namespace PvPCore

/-- Signed square `sgnSq z = z * |z|`. -/
def sgnSq (z : Int) : Int :=
  if 0 ≤ z then z * z else -(z * z)

theorem sgnSq_of_nonneg {z : Int} (h : 0 ≤ z) : sgnSq z = z * z := by
  simp [sgnSq, h]

theorem sgnSq_of_neg {z : Int} (h : ¬ 0 ≤ z) : sgnSq z = -(z * z) := by
  simp [sgnSq, h]

theorem sgnSq_neg (z : Int) : sgnSq (-z) = -sgnSq z := by
  unfold sgnSq
  have hsq : -z * -z = z * z := by poly_ring_r
  rcases Int.lt_trichotomy z 0 with h | h | h
  · simp only [show 0 ≤ -z by omega, show ¬ 0 ≤ z by omega, ↓reduceIte, hsq, Int.neg_neg]
  · subst h; rfl
  · simp only [show ¬ 0 ≤ -z by omega, show 0 ≤ z by omega, ↓reduceIte, hsq]

theorem sgnSq_mul_pos {c : Int} (hc : 0 < c) (z : Int) :
    sgnSq (c * z) = (c * c) * sgnSq z := by
  unfold sgnSq
  by_cases hz : 0 ≤ z
  · have hcz : 0 ≤ c * z := Int.mul_nonneg (Int.le_of_lt hc) hz
    simp only [hz, hcz, ↓reduceIte]
    poly_ring_r
  · have hzlt : z < 0 := by omega
    have hcz : ¬ (0 ≤ c * z) := by
      have := Int.mul_neg_of_pos_of_neg hc hzlt
      omega
    simp only [hz, hcz, ↓reduceIte]
    poly_ring_r

private theorem int_le_or_lt (a b : Int) : a ≤ b ∨ b < a := by omega

private theorem sq_lt_of_pos {a b : Int} (ha : 0 < a) (hb : 0 < b) (h : a * a < b * b) :
    a < b := by
  refine Int.not_le.mp fun hle => ?_
  have : b * b ≤ a * a := Int.mul_le_mul hle hle (by omega) (by omega)
  omega

private theorem sq_lt_sq_of_pos {a b : Int} (ha : 0 < a) (h : a < b) : a * a < b * b :=
  Int.lt_trans (Int.mul_lt_mul_of_pos_left h ha) (Int.mul_lt_mul_of_pos_right h (by omega))

private theorem quad_lt_of_mul_lt_mul_left_pos {c a b : Int} (hc : 0 < c) (h : c * a < c * b) :
    a < b := by
  refine Int.not_le.mp fun hle => ?_
  have : c * b ≤ c * a := Int.mul_le_mul_of_nonneg_left hle (by omega)
  omega

/-- Signed squaring is strictly monotone over `Int`. -/
theorem sgnSq_lt_sgnSq_iff (a b : Int) : a < b ↔ sgnSq a < sgnSq b := by
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · rw [sgnSq_of_nonneg ha, sgnSq_of_nonneg hb]
    constructor
    · intro hab
      rcases Decidable.em (a = 0) with rfl | ha0
      · have hbpos : 0 < b := by omega
        have := Int.mul_pos hbpos hbpos
        simp only [Int.zero_mul]
        omega
      · exact sq_lt_sq_of_pos (by omega) hab
    · intro hsq
      refine Int.not_le.mp fun hba => ?_
      have := Int.mul_le_mul hba hba (by omega) (by omega)
      omega
  · rw [sgnSq_of_nonneg ha, sgnSq_of_neg hb]
    have ha2 : 0 ≤ a * a := Int.mul_nonneg ha ha
    have hb2 : 0 < b * b := Int.mul_pos_of_neg_of_neg (by omega) (by omega)
    constructor <;> intro h <;> omega
  · rw [sgnSq_of_neg ha, sgnSq_of_nonneg hb]
    have ha2 : 0 < a * a := Int.mul_pos_of_neg_of_neg (by omega) (by omega)
    have hb2 : 0 ≤ b * b := Int.mul_nonneg hb hb
    constructor <;> intro h <;> omega
  · rw [sgnSq_of_neg ha, sgnSq_of_neg hb]
    constructor
    · intro hab
      have hrev : -b < -a := by omega
      have hsq := sq_lt_sq_of_pos (by omega : 0 < -b) hrev
      rw [Int.neg_mul_neg, Int.neg_mul_neg] at hsq
      omega
    · intro hsq
      have hsq' : (-b) * (-b) < (-a) * (-a) := by
        rw [Int.neg_mul_neg, Int.neg_mul_neg]
        omega
      have := sq_lt_of_pos (by omega : 0 < -b) (by omega : 0 < -a) hsq'
      omega

/-- Exact real-embedding positivity of `u + v * sqrt(d)`. -/
def quadPos (d u v : Int) : Prop :=
  0 < sgnSq u + d * sgnSq v

instance (d u v : Int) : Decidable (quadPos d u v) := by
  unfold quadPos
  infer_instance

/-- Sign-quadrant characterization of quadratic real-embedding positivity. -/
theorem quadPos_pos_iff {d : Int} (hd : 0 < d) (u v : Int) :
    quadPos d u v ↔
      (0 ≤ u ∧ 0 ≤ v ∧ (0 < u ∨ 0 < v)) ∨
      (0 < u ∧ v < 0 ∧ d * (v * v) < u * u) ∨
      (u < 0 ∧ 0 < v ∧ u * u < d * (v * v)) := by
  unfold quadPos
  have h1 := int_mul_self_nonneg u
  have h2 := int_mul_self_nonneg v
  by_cases hu : 0 ≤ u <;> by_cases hv : 0 ≤ v
  · rw [sgnSq_of_nonneg hu, sgnSq_of_nonneg hv]
    have hdv : 0 ≤ d * (v * v) := Int.mul_nonneg (Int.le_of_lt hd) h2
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
      · have := Int.mul_pos hd (Int.mul_pos hv' hv'); omega
      · omega
      · omega
  · rw [sgnSq_of_nonneg hu, sgnSq_of_neg hv, Int.mul_neg]
    constructor
    · intro h
      have hu' : 0 < u := by
        rcases Int.lt_or_le 0 u with hp | hp
        · exact hp
        · have hu0 : u = 0 := by omega
          subst hu0
          have hv2 : 0 < v * v := Int.mul_pos_of_neg_of_neg (by omega) (by omega)
          have := Int.mul_pos hd hv2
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
  · rw [sgnSq_of_neg hu, sgnSq_of_neg hv, Int.mul_neg]
    have h1 : 0 < u * u := Int.mul_pos_of_neg_of_neg (by omega) (by omega)
    have h2 : 0 < v * v := Int.mul_pos_of_neg_of_neg (by omega) (by omega)
    have hdv : 0 < d * (v * v) := Int.mul_pos hd h2
    constructor
    · intro h; omega
    · rintro (⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, h, _⟩) <;> omega

private theorem quadPos_add_mixed {d u1 v1 u2 v2 : Int} (hd : 0 < d)
    (hu1 : 0 < u1) (hv1 : v1 < 0) (hsq1 : d * (v1 * v1) < u1 * u1)
    (hu2 : u2 < 0) (hv2 : 0 < v2) (hsq2 : u2 * u2 < d * (v2 * v2)) :
    quadPos d (u1 + u2) (v1 + v2) := by
  rw [quadPos_pos_iff hd]
  have hAD_gt_BC : (-u2) * (-v1) < u1 * v2 := by
    have hm1 : (-u2) * (-u2) * (d * ((-v1) * (-v1))) <
        d * (v2 * v2) * (d * ((-v1) * (-v1))) :=
      Int.mul_lt_mul_of_pos_right (by rwa [Int.neg_mul_neg])
        (Int.mul_pos hd (Int.mul_pos (by omega : 0 < -v1) (by omega : 0 < -v1)))
    have hm2 : d * (v2 * v2) * (d * ((-v1) * (-v1))) < d * (v2 * v2) * (u1 * u1) :=
      Int.mul_lt_mul_of_pos_left (by rwa [Int.neg_mul_neg])
        (Int.mul_pos hd (Int.mul_pos hv2 hv2))
    have hsq : ((-u2) * (-v1)) * ((-u2) * (-v1)) < (u1 * v2) * (u1 * v2) := by
      have e1 : (-u2) * (-u2) * (d * ((-v1) * (-v1))) =
          d * (((-u2) * (-v1)) * ((-u2) * (-v1))) := by poly_ring_r
      have e2 : d * (v2 * v2) * (u1 * u1) = d * ((u1 * v2) * (u1 * v2)) := by poly_ring_r
      rw [e1] at hm1
      rw [e2] at hm2
      exact quad_lt_of_mul_lt_mul_left_pos hd (Int.lt_trans hm1 hm2)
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
          have hvlt : -v1 < v2 := quad_lt_of_mul_lt_mul_left_pos (by omega : 0 < -u2) hAD_gt_BC
          omega
      refine ⟨hupos, hvs, ?_⟩
      have hlin : u1 * (-(v1 + v2)) < (-v1) * (u1 + u2) := by
        have e1 : u1 * (-(v1 + v2)) = (-u2) * (-v1) - u1 * v2 + (-v1) * (u1 + u2) := by
          poly_ring_r
        omega
      have hsq_lin := sq_lt_sq_of_pos (Int.mul_pos hu1 (by omega)) hlin
      have hstep : d * ((-v1) * (-v1)) * ((v1 + v2) * (v1 + v2)) <
          (u1 * u1) * ((v1 + v2) * (v1 + v2)) :=
        Int.mul_lt_mul_of_pos_right (by rwa [Int.neg_mul_neg])
          (Int.mul_pos_of_neg_of_neg (by omega) (by omega))
      have htot : ((-v1) * (-v1)) * (d * ((v1 + v2) * (v1 + v2))) <
          ((-v1) * (-v1)) * ((u1 + u2) * (u1 + u2)) := by
        have e1 : ((-v1) * (-v1)) * (d * ((v1 + v2) * (v1 + v2))) =
            d * ((-v1) * (-v1)) * ((v1 + v2) * (v1 + v2)) := by poly_ring_r
        have e2 : (u1 * u1) * ((v1 + v2) * (v1 + v2)) =
            (u1 * (-(v1 + v2))) * (u1 * (-(v1 + v2))) := by poly_ring_r
        have e3 : ((-v1) * (-v1)) * ((u1 + u2) * (u1 + u2)) =
            ((-v1) * (u1 + u2)) * ((-v1) * (u1 + u2)) := by poly_ring_r
        omega
      exact quad_lt_of_mul_lt_mul_left_pos (Int.mul_pos (by omega) (by omega)) htot
  · rcases Int.lt_or_le 0 (v1 + v2) with hvs | hvs
    · right; right
      refine ⟨hus, hvs, ?_⟩
      have hlin : v2 * (-(u1 + u2)) < (-u2) * (v1 + v2) := by
        have e1 : v2 * (-(u1 + u2)) = (-u2) * (-v1) - u1 * v2 + (-u2) * (v1 + v2) := by
          poly_ring_r
        omega
      have hsq_lin := sq_lt_sq_of_pos (Int.mul_pos hv2 (by omega)) hlin
      have hstep : ((-u2) * (-u2)) * ((v1 + v2) * (v1 + v2)) <
          (d * (v2 * v2)) * ((v1 + v2) * (v1 + v2)) :=
        Int.mul_lt_mul_of_pos_right (by rwa [Int.neg_mul_neg]) (Int.mul_pos hvs hvs)
      have htot : (v2 * v2) * ((u1 + u2) * (u1 + u2)) <
          (v2 * v2) * (d * ((v1 + v2) * (v1 + v2))) := by
        have e1 : (v2 * v2) * ((u1 + u2) * (u1 + u2)) =
            (v2 * (-(u1 + u2))) * (v2 * (-(u1 + u2))) := by poly_ring_r
        have e2 : ((-u2) * (-u2)) * ((v1 + v2) * (v1 + v2)) =
            ((-u2) * (v1 + v2)) * ((-u2) * (v1 + v2)) := by poly_ring_r
        have e3 : (v2 * v2) * (d * ((v1 + v2) * (v1 + v2))) =
            (d * (v2 * v2)) * ((v1 + v2) * (v1 + v2)) := by poly_ring_r
        omega
      exact quad_lt_of_mul_lt_mul_left_pos (Int.mul_pos hv2 hv2) htot
    · exfalso
      have hBC : u1 * v2 ≤ (-u2) * (-v1) :=
        Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
      omega

/-- Positivity is closed under quadratic addition. -/
theorem quadPos_add {d u1 v1 u2 v2 : Int} (hd : 0 < d)
    (h1 : quadPos d u1 v1) (h2 : quadPos d u2 v2) :
    quadPos d (u1 + u2) (v1 + v2) := by
  have negsq : ∀ t : Int, (-t) * (-t) = t * t := fun t => by poly_ring_r
  have h1' := (quadPos_pos_iff hd u1 v1).mp h1
  have h2' := (quadPos_pos_iff hd u2 v2).mp h2
  rcases h1' with ⟨hu1, hv1, hor1⟩ | ⟨hu1, hv1, hsq1⟩ | ⟨hu1, hv1, hsq1⟩
  · rw [quadPos_pos_iff hd]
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
        have hBd := Int.mul_le_mul_of_nonneg_left hB (Int.le_of_lt hd)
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
        have hBd := Int.mul_le_mul_of_nonneg_left hB (Int.le_of_lt hd)
        omega
  · rcases h2' with ⟨hu2, hv2, _⟩ | ⟨hu2, hv2, hsq2⟩ | ⟨hu2, hv2, hsq2⟩
    · rw [quadPos_pos_iff hd]
      rcases int_le_or_lt 0 (v1 + v2) with hvs | hvs
      · left; exact ⟨by omega, hvs, Or.inl (by omega)⟩
      · right; left
        refine ⟨by omega, by omega, ?_⟩
        have hA : u1 * u1 ≤ (u1 + u2) * (u1 + u2) :=
          Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
        have hB : (-(v1 + v2)) * (-(v1 + v2)) ≤ (-v1) * (-v1) :=
          Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
        rw [negsq, negsq] at hB
        have hBd := Int.mul_le_mul_of_nonneg_left hB (Int.le_of_lt hd)
        omega
    · rw [quadPos_pos_iff hd]; right; left
      refine ⟨by omega, by omega, ?_⟩
      have hprod_sq : (d * ((-v1) * (-v2))) * (d * ((-v1) * (-v2))) <
          (u1 * u2) * (u1 * u2) := by
        have hpos2 : 0 < d * (v2 * v2) :=
          Int.mul_pos hd (Int.mul_pos_of_neg_of_neg hv2 hv2)
        have hm1 : d * (v1 * v1) * (d * (v2 * v2)) < u1 * u1 * (d * (v2 * v2)) :=
          Int.mul_lt_mul_of_pos_right hsq1 hpos2
        have hm2 : u1 * u1 * (d * (v2 * v2)) < u1 * u1 * (u2 * u2) :=
          Int.mul_lt_mul_of_pos_left hsq2 (Int.mul_pos hu1 hu1)
        have e1 : (d * ((-v1) * (-v2))) * (d * ((-v1) * (-v2))) =
            d * (v1 * v1) * (d * (v2 * v2)) := by poly_ring_r
        have e2 : (u1 * u2) * (u1 * u2) = u1 * u1 * (u2 * u2) := by poly_ring_r
        omega
      have hcross : d * ((-v1) * (-v2)) < u1 * u2 :=
        sq_lt_of_pos (Int.mul_pos hd (Int.mul_pos (by omega : 0 < -v1) (by omega : 0 < -v2)))
          (Int.mul_pos hu1 hu2) hprod_sq
      have e1 : (u1 + u2) * (u1 + u2) - d * ((v1 + v2) * (v1 + v2)) =
          (u1 * u1 - d * (v1 * v1)) + (u2 * u2 - d * (v2 * v2)) +
            2 * (u1 * u2 - d * ((-v1) * (-v2))) := by poly_ring_r
      omega
    · exact quadPos_add_mixed hd hu1 hv1 hsq1 hu2 hv2 hsq2
  · rcases h2' with ⟨hu2, hv2, _⟩ | ⟨hu2, hv2, hsq2⟩ | ⟨hu2, hv2, hsq2⟩
    · rw [quadPos_pos_iff hd]
      rcases int_le_or_lt 0 (u1 + u2) with hus | hus
      · left; exact ⟨hus, by omega, Or.inr (by omega)⟩
      · right; right
        refine ⟨by omega, by omega, ?_⟩
        have hA : (-(u1 + u2)) * (-(u1 + u2)) ≤ (-u1) * (-u1) :=
          Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
        have hB : v1 * v1 ≤ (v1 + v2) * (v1 + v2) :=
          Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
        rw [negsq, negsq] at hA
        have hBd := Int.mul_le_mul_of_nonneg_left hB (Int.le_of_lt hd)
        omega
    · rw [Int.add_comm u1 u2, Int.add_comm v1 v2]
      exact quadPos_add_mixed hd hu2 hv2 hsq2 hu1 hv1 hsq1
    · rw [quadPos_pos_iff hd]; right; right
      refine ⟨by omega, by omega, ?_⟩
      have hprod_sq : ((-u1) * (-u2)) * ((-u1) * (-u2)) <
          (d * (v1 * v2)) * (d * (v1 * v2)) := by
        have hpos1 : 0 < u1 * u1 := Int.mul_pos_of_neg_of_neg hu1 hu1
        have hpos2 : 0 < d * (v2 * v2) := Int.mul_pos hd (Int.mul_pos hv2 hv2)
        have hm1 : u1 * u1 * (u2 * u2) < u1 * u1 * (d * (v2 * v2)) :=
          Int.mul_lt_mul_of_pos_left hsq2 hpos1
        have hm2 : u1 * u1 * (d * (v2 * v2)) < (d * (v1 * v1)) * (d * (v2 * v2)) :=
          Int.mul_lt_mul_of_pos_right hsq1 hpos2
        have e1 : ((-u1) * (-u2)) * ((-u1) * (-u2)) = u1 * u1 * (u2 * u2) := by poly_ring_r
        have e2 : (d * (v1 * v2)) * (d * (v1 * v2)) =
            (d * (v1 * v1)) * (d * (v2 * v2)) := by poly_ring_r
        omega
      have hcross : (-u1) * (-u2) < d * (v1 * v2) :=
        sq_lt_of_pos (Int.mul_pos (by omega) (by omega))
          (Int.mul_pos hd (Int.mul_pos hv1 hv2)) hprod_sq
      have e1 : d * ((v1 + v2) * (v1 + v2)) - (u1 + u2) * (u1 + u2) =
          (d * (v1 * v1) - u1 * u1) + (d * (v2 * v2) - u2 * u2) +
            2 * (d * (v1 * v2) - (-u1) * (-u2)) := by poly_ring_r
      omega

/-- Positive scaling preserves and reflects quadratic positivity. -/
theorem quadPos_scale_pos {d c u v : Int} (_hd : 0 < d) (hc : 0 < c) :
    quadPos d (c * u) (c * v) ↔ quadPos d u v := by
  unfold quadPos
  rw [sgnSq_mul_pos hc, sgnSq_mul_pos hc]
  have heq : c * c * sgnSq u + d * (c * c * sgnSq v) =
      (c * c) * (sgnSq u + d * sgnSq v) := by poly_ring_r
  rw [heq]
  constructor
  · intro h
    apply quad_lt_of_mul_lt_mul_left_pos (Int.mul_pos hc hc)
    simpa using h
  · exact Int.mul_pos (Int.mul_pos hc hc)

private theorem quadPos_mul_sqrtD {d u v : Int} (hd : 0 < d) (h : quadPos d u v) :
    quadPos d (d * v) u := by
  have h1 := (quadPos_pos_iff hd u v).mp h
  rw [quadPos_pos_iff hd]
  have e : (d * v) * (d * v) = d * (d * (v * v)) := by poly_ring_r
  rcases h1 with ⟨hu, hv, hor⟩ | ⟨hu, hv, hsq⟩ | ⟨hu, hv, hsq⟩
  · left
    refine ⟨Int.mul_nonneg (Int.le_of_lt hd) hv, hu, ?_⟩
    rcases hor with hu' | hv'
    · exact Or.inr hu'
    · exact Or.inl (Int.mul_pos hd hv')
  · right; right
    refine ⟨Int.mul_neg_of_pos_of_neg hd hv, hu, ?_⟩
    rw [e]
    exact Int.mul_lt_mul_of_pos_left hsq hd
  · right; left
    refine ⟨Int.mul_pos hd hv, hu, ?_⟩
    rw [e]
    exact Int.mul_lt_mul_of_pos_left hsq hd

private theorem quadPos_mul_nonneg_left {d u1 v1 u2 v2 : Int} (hd : 0 < d)
    (hu1 : 0 ≤ u1) (hv1 : 0 ≤ v1) (hor1 : 0 < u1 ∨ 0 < v1)
    (h2 : quadPos d u2 v2) :
    quadPos d (u1 * u2 + d * v1 * v2) (u1 * v2 + v1 * u2) := by
  rcases Int.lt_or_le 0 u1 with hu1p | hu1p
  · rcases Int.lt_or_le 0 v1 with hv1p | hv1p
    · have hA : quadPos d (u1 * u2) (u1 * v2) := (quadPos_scale_pos hd hu1p).mpr h2
      have hB : quadPos d (v1 * (d * v2)) (v1 * u2) :=
        (quadPos_scale_pos hd hv1p).mpr (quadPos_mul_sqrtD hd h2)
      have hsum := quadPos_add hd hA hB
      have heq1 : u1 * u2 + v1 * (d * v2) = u1 * u2 + d * v1 * v2 := by poly_ring_r
      rwa [heq1] at hsum
    · have hv10 : v1 = 0 := by omega
      subst hv10
      have heq1 : u1 * u2 + d * 0 * v2 = u1 * u2 := by poly_ring_r
      have heq2 : u1 * v2 + 0 * u2 = u1 * v2 := by poly_ring_r
      rw [heq1, heq2]
      exact (quadPos_scale_pos hd hu1p).mpr h2
  · have hu10 : u1 = 0 := by omega
    have hv1p : 0 < v1 := by omega
    subst hu10
    have hB : quadPos d (v1 * (d * v2)) (v1 * u2) :=
      (quadPos_scale_pos hd hv1p).mpr (quadPos_mul_sqrtD hd h2)
    have heq1 : v1 * (d * v2) = 0 * u2 + d * v1 * v2 := by poly_ring_r
    have heq2 : v1 * u2 = 0 * v2 + v1 * u2 := by poly_ring_r
    rwa [heq1, heq2] at hB

/-- Positivity is closed under quadratic multiplication. -/
theorem quadPos_mul {d u1 v1 u2 v2 : Int} (hd : 0 < d)
    (h1 : quadPos d u1 v1) (h2 : quadPos d u2 v2) :
    quadPos d (u1 * u2 + d * v1 * v2) (u1 * v2 + v1 * u2) := by
  have h1' := (quadPos_pos_iff hd u1 v1).mp h1
  have h2' := (quadPos_pos_iff hd u2 v2).mp h2
  have hnorm : (u1 * u2 + d * v1 * v2) * (u1 * u2 + d * v1 * v2) -
      d * ((u1 * v2 + v1 * u2) * (u1 * v2 + v1 * u2)) =
      (u1 * u1 - d * (v1 * v1)) * (u2 * u2 - d * (v2 * v2)) := by poly_ring_r
  have hcomm1 : u1 * u2 + d * v1 * v2 = u2 * u1 + d * v2 * v1 := by poly_ring_r
  have hcomm2 : u1 * v2 + v1 * u2 = u2 * v1 + v2 * u1 := by poly_ring_r
  rcases h1' with ⟨hu1, hv1, hor1⟩ | ⟨hu1, hv1, hsq1⟩ | ⟨hu1, hv1, hsq1⟩
  · exact quadPos_mul_nonneg_left hd hu1 hv1 hor1 h2
  · rcases h2' with ⟨hu2, hv2, hor2⟩ | ⟨hu2, hv2, hsq2⟩ | ⟨hu2, hv2, hsq2⟩
    · rw [hcomm1, hcomm2]
      exact quadPos_mul_nonneg_left hd hu2 hv2 hor2 h1
    · rw [quadPos_pos_iff hd]; right; left
      have hA : 0 < u1 * u2 := Int.mul_pos hu1 hu2
      have hB : 0 < v1 * v2 := Int.mul_pos_of_neg_of_neg hv1 hv2
      have hBd : 0 < d * (v1 * v2) := Int.mul_pos hd hB
      have hC : u1 * v2 < 0 := Int.mul_neg_of_pos_of_neg hu1 hv2
      have hD : v1 * u2 < 0 := Int.mul_neg_of_neg_of_pos hv1 hu2
      have e : d * v1 * v2 = d * (v1 * v2) := by poly_ring_r
      have hpos_norm : 0 < (u1 * u1 - d * (v1 * v1)) * (u2 * u2 - d * (v2 * v2)) :=
        Int.mul_pos (by omega) (by omega)
      exact ⟨by omega, by omega, by omega⟩
    · rw [quadPos_pos_iff hd]; right; right
      have hA : u1 * u2 < 0 := Int.mul_neg_of_pos_of_neg hu1 hu2
      have hB : v1 * v2 < 0 := Int.mul_neg_of_neg_of_pos hv1 hv2
      have hBd : d * (v1 * v2) < 0 := Int.mul_neg_of_pos_of_neg hd hB
      have hC : 0 < u1 * v2 := Int.mul_pos hu1 hv2
      have hD : 0 < v1 * u2 := Int.mul_pos_of_neg_of_neg hv1 hu2
      have e : d * v1 * v2 = d * (v1 * v2) := by poly_ring_r
      have hneg_norm : (u1 * u1 - d * (v1 * v1)) * (u2 * u2 - d * (v2 * v2)) < 0 :=
        Int.mul_neg_of_pos_of_neg (by omega) (by omega)
      exact ⟨by omega, by omega, by omega⟩
  · rcases h2' with ⟨hu2, hv2, hor2⟩ | ⟨hu2, hv2, hsq2⟩ | ⟨hu2, hv2, hsq2⟩
    · rw [hcomm1, hcomm2]
      exact quadPos_mul_nonneg_left hd hu2 hv2 hor2 h1
    · rw [quadPos_pos_iff hd]; right; right
      have hA : u1 * u2 < 0 := Int.mul_neg_of_neg_of_pos hu1 hu2
      have hB : v1 * v2 < 0 := Int.mul_neg_of_pos_of_neg hv1 hv2
      have hBd : d * (v1 * v2) < 0 := Int.mul_neg_of_pos_of_neg hd hB
      have hC : 0 < u1 * v2 := Int.mul_pos_of_neg_of_neg hu1 hv2
      have hD : 0 < v1 * u2 := Int.mul_pos hv1 hu2
      have e : d * v1 * v2 = d * (v1 * v2) := by poly_ring_r
      have hneg_norm : (u1 * u1 - d * (v1 * v1)) * (u2 * u2 - d * (v2 * v2)) < 0 :=
        Int.mul_neg_of_neg_of_pos (by omega) (by omega)
      exact ⟨by omega, by omega, by omega⟩
    · rw [quadPos_pos_iff hd]; right; left
      have hA : 0 < u1 * u2 := Int.mul_pos_of_neg_of_neg hu1 hu2
      have hB : 0 < v1 * v2 := Int.mul_pos hv1 hv2
      have hBd : 0 < d * (v1 * v2) := Int.mul_pos hd hB
      have hC : u1 * v2 < 0 := Int.mul_neg_of_neg_of_pos hu1 hv2
      have hD : v1 * u2 < 0 := Int.mul_neg_of_pos_of_neg hv1 hu2
      have e : d * v1 * v2 = d * (v1 * v2) := by poly_ring_r
      have hpos_norm : 0 < (u1 * u1 - d * (v1 * v1)) * (u2 * u2 - d * (v2 * v2)) :=
        Int.mul_pos_of_neg_of_neg (by omega) (by omega)
      exact ⟨by omega, by omega, by omega⟩

/-- Nonsquareness gives exact positive, zero, or negative trichotomy. -/
theorem quadPos_trichotomy {d u v : Int} (hd : 0 < d)
    (hnsq : ∀ a b : Int, a * a = d * (b * b) → a = 0 ∧ b = 0) :
    quadPos d u v ∨ (u = 0 ∧ v = 0) ∨ quadPos d (-u) (-v) := by
  unfold quadPos
  have hneg : sgnSq (-u) + d * sgnSq (-v) = -(sgnSq u + d * sgnSq v) := by
    rw [sgnSq_neg, sgnSq_neg]
    poly_ring_r
  rw [hneg]
  rcases Int.lt_trichotomy 0 (sgnSq u + d * sgnSq v) with hp | h0 | hn
  · exact Or.inl hp
  · right; left
    unfold sgnSq at h0
    have h1 := int_mul_self_nonneg u
    have h2 := int_mul_self_nonneg v
    by_cases hu : 0 ≤ u <;> by_cases hv : 0 ≤ v <;> simp only [hu, hv, ↓reduceIte] at h0
    · have hdv : 0 ≤ d * (v * v) := Int.mul_nonneg (Int.le_of_lt hd) h2
      have hu_le : u * u ≤ 0 := by
        have hle := Int.add_le_add_left hdv (u * u)
        rwa [Int.add_zero, ← h0] at hle
      have hu2 : u * u = 0 := Int.le_antisymm hu_le h1
      rw [hu2, Int.zero_add] at h0
      have hv2 : v * v = 0 :=
        (Int.mul_eq_zero.mp h0.symm).elim (fun hdz => absurd hdz (Int.ne_of_gt hd)) id
      exact ⟨(Int.mul_eq_zero.mp hu2).elim id id, (Int.mul_eq_zero.mp hv2).elim id id⟩
    · have heq : u * u = d * (v * v) := by
        have hsub : u * u - d * (v * v) = 0 := by
          have hid : u * u - d * (v * v) = u * u + d * -(v * v) := by poly_ring_r
          rw [hid, ← h0]
        exact Int.sub_eq_zero.mp hsub
      exact hnsq u v heq
    · have heq : u * u = d * (v * v) := by
        have hsub : d * (v * v) - u * u = 0 := by
          have hid : d * (v * v) - u * u = -(u * u) + d * (v * v) := by poly_ring_r
          rw [hid, ← h0]
        exact (Int.sub_eq_zero.mp hsub).symm
      exact hnsq u v heq
    · have hpos1 : 0 < u * u := Int.mul_pos_of_neg_of_neg (Int.not_le.mp hu) (Int.not_le.mp hu)
      have hpos2 : 0 < v * v := Int.mul_pos_of_neg_of_neg (Int.not_le.mp hv) (Int.not_le.mp hv)
      have hsum_pos : 0 < u * u + d * (v * v) := Int.add_pos hpos1 (Int.mul_pos hd hpos2)
      have hsum_zero : u * u + d * (v * v) = 0 := by
        have hid : u * u + d * (v * v) = -(-(u * u) + d * -(v * v)) := by poly_ring_r
        rw [hid, ← h0]; rfl
      rw [hsum_zero] at hsum_pos
      exact absurd hsum_pos (Int.lt_irrefl 0)
  · exact Or.inr (Or.inr (by omega))

end PvPCore
