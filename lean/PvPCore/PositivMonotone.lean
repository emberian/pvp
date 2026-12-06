/-
  PvPCore/PositivMonotone.lean
  Exact Householder wire-contraction algebra, Archimedean fourth-moment polynomial counterexamples
  (Lie-tangent first variation, rational m=3->2 kill, dyadic 17->16 Householder doubling kill,
  vs. Diophantine octagon finiteness and O(2, Z[1/sqrt(2)]) slice monotonicity), the
  non-Archimedean sqrt(2)-adic minor valuation monotone over Finitary Geometry of Interaction,
  and the general nonzero-self-loop Redheffer minor identity, odd-prime Z[1/5] blind-spot,
  common-denominator bound, and prime-birth (7 -> 13) witnesses.
-/

import PvPCore.Catalytic

namespace PvPCore

open CommRingOps

/-! ### Section 0: Structural `Fin (n + 1)` Sums, Permutations, and Ordered `DyadicQ` -/

section FinHelpers

variable {R : Type} [CommRingOps R]

/-- Split a finite sum over `Fin (n + 1)` at `0` and `Fin.succ`. -/
theorem finSum_succ {n : Nat} (f : Fin (n + 1) → R) :
    finSum f = f 0 + finSum (fun i : Fin n => f i.succ) := by
  induction n with
  | zero =>
      change 0 + f (Fin.last 0) = f 0 + 0
      have h0 : (Fin.last 0 : Fin 1) = 0 := rfl
      rw [h0, zero_add, add_zero]
  | succ n ih =>
      change finSum (fun i : Fin (n + 1) => f i.castSucc) + f (Fin.last (n + 1)) =
        f 0 + (finSum (fun i : Fin n => f i.castSucc.succ) + f (Fin.last n).succ)
      rw [ih (fun i : Fin (n + 1) => f i.castSucc)]
      have h0 : ((0 : Fin (n + 1)).castSucc : Fin (n + 2)) = 0 := rfl
      have hcs : ∀ i : Fin n, (i.succ.castSucc : Fin (n + 2)) = i.castSucc.succ := fun _ => rfl
      have hlast : (Fin.last (n + 1) : Fin (n + 2)) = (Fin.last n).succ := rfl
      rw [h0, hlast, add_assoc, finSum_congr (fun i => congrArg f (hcs i))]

/-- Sum of `1` over `Fin n` equals `natCast n`. -/
theorem finSum_one (n : Nat) : finSum (fun _ : Fin n => (1 : R)) = natCast n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [finSum]
      rw [ih]
      rfl

/-- Sum of a constant `c` over `Fin n` equals `natCast n * c`. -/
theorem finSum_const (n : Nat) (c : R) : finSum (fun _ : Fin n => c) = natCast n * c := by
  have h : (fun _ : Fin n => c) = (fun _ : Fin n => (1 : R) * c) :=
    funext (fun _ => (one_mul c).symm)
  rw [h, finSum_mul_right, finSum_one]

/-- Reindexing `finSum` by a permutation `P : Perm n` preserves the sum. -/
theorem finSum_perm {n : Nat} (P : Perm n) (f : Fin n → R) :
    finSum (fun i => f (P.toFun i)) = finSum f := by
  have expand : ∀ j : Fin n, f j = finSum (fun i : Fin n => if P.toFun i = j then f j else 0) := by
    intro j
    have hcongr : (fun i : Fin n => if P.toFun i = j then f j else 0) =
        (fun i : Fin n => if i = P.invFun j then f j else 0) := by
      funext i
      by_cases h : P.toFun i = j
      · have h' : i = P.invFun j := (P.toFun_eq_iff i j).mp h
        simp only [h', P.right_inv, ↓reduceIte]
      · have h' : i ≠ P.invFun j := fun heq => h ((P.toFun_eq_iff i j).mpr heq)
        simp only [h, h', ↓reduceIte]
    rw [hcongr, finSum_single]
  conv => rhs; rw [finSum_congr expand]
  rw [finSum_comm]
  apply finSum_congr
  intro i
  rw [finSum_congr (g := fun j => if P.toFun i = j then f (P.toFun i) else 0)
    (fun j => by by_cases hij : P.toFun i = j <;> simp [hij])]
  exact (finSum_single_right (P.toFun i) (f (P.toFun i))).symm

end FinHelpers

/-! #### Irrationality of `sqrt(2)` and Real-Embedding Order on `DyadicQ` -/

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

/-- Signed square `sgn(z) * z^2`: strictly monotone and homogeneous of degree `2` for `c > 0`. -/
def sgnSq (z : Int) : Int := if 0 ≤ z then z * z else -(z * z)

private theorem sgnSq_neg (z : Int) : sgnSq (-z) = -sgnSq z := by
  unfold sgnSq
  rcases Decidable.em (z = 0) with rfl | hne
  · decide
  · by_cases hz : 0 ≤ z
    · have hneg : ¬ (0 ≤ -z) := by omega
      simp only [hz, hneg, ↓reduceIte, Int.neg_mul_neg]
    · have hpos : 0 ≤ -z := by omega
      simp only [hz, hpos, ↓reduceIte, Int.neg_mul_neg, Int.neg_neg]

private theorem sgnSq_mul_pos {c : Int} (hc : 0 < c) (z : Int) :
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

/-- Exact real positivity predicate `(a + b * sqrt(2)) / 2^k > 0`. -/
def isPos (x : Dyadic) : Prop :=
  0 < sgnSq x.a + 2 * sgnSq x.b

instance (x : Dyadic) : Decidable (isPos x) := by
  unfold isPos; infer_instance

private theorem sqrt2Pos_iff (u v : Int) :
    0 < sgnSq u + 2 * sgnSq v ↔
      (0 ≤ u ∧ 0 ≤ v ∧ (0 < u ∨ 0 < v)) ∨
      (0 < u ∧ v < 0 ∧ 2 * (v * v) < u * u) ∨
      (u < 0 ∧ 0 < v ∧ u * u < 2 * (v * v)) := by
  unfold sgnSq
  by_cases hu : 0 ≤ u <;> by_cases hv : 0 ≤ v
  · conv => lhs; simp only [hu, hv, ↓reduceIte]
    constructor
    · intro h
      left
      refine ⟨hu, hv, ?_⟩
      if hu0 : 0 < u then exact Or.inl hu0
      else if hv0 : 0 < v then exact Or.inr hv0
      else
        have : u = 0 := by omega
        have : v = 0 := by omega
        subst this; subst ‹u = 0›
        omega
    · rintro (⟨_, _, hpos | hpos⟩ | ⟨_, hvn, _⟩ | ⟨hun, _, _⟩)
      · have h1 : 0 < u * u := Int.mul_pos hpos hpos
        have h2 : 0 ≤ v * v := Int.mul_nonneg hv hv
        omega
      · have h1 : 0 ≤ u * u := Int.mul_nonneg hu hu
        have h2 : 0 < v * v := Int.mul_pos hpos hpos
        omega
      · omega
      · omega
  · conv => lhs; simp only [hu, hv, ↓reduceIte]
    constructor
    · intro h
      right; left
      have hvn : v < 0 := by omega
      have hv2 : 0 < v * v := Int.mul_pos_of_neg_of_neg hvn hvn
      have hu2 : 2 * (v * v) < u * u := by omega
      have hup : 0 < u := by
        rcases Decidable.em (u = 0) with rfl | hne
        · simp at hu2; omega
        · omega
      exact ⟨hup, hvn, hu2⟩
    · rintro (⟨_, hvp, _⟩ | ⟨_, _, hsq⟩ | ⟨hun, _, _⟩) <;> omega
  · conv => lhs; simp only [hu, hv, ↓reduceIte]
    constructor
    · intro h
      right; right
      have hun : u < 0 := by omega
      have hu2 : 0 < u * u := Int.mul_pos_of_neg_of_neg hun hun
      have hv2 : u * u < 2 * (v * v) := by omega
      have hvp : 0 < v := by
        rcases Decidable.em (v = 0) with rfl | hne
        · simp at hv2; omega
        · omega
      exact ⟨hun, hvp, hv2⟩
    · rintro (⟨hup, _, _⟩ | ⟨hup, _, _⟩ | ⟨_, _, hsq⟩) <;> omega
  · conv => lhs; simp only [hu, hv, ↓reduceIte]
    constructor
    · intro h
      have hun : u < 0 := by omega
      have hvn : v < 0 := by omega
      have hu2 : 0 < u * u := Int.mul_pos_of_neg_of_neg hun hun
      have hv2 : 0 < v * v := Int.mul_pos_of_neg_of_neg hvn hvn
      omega
    · rintro (⟨hup, _, _⟩ | ⟨hup, _, _⟩ | ⟨_, hvp, _⟩) <;> omega

private theorem sqrt2Pos_mul_sqrt2 (u v : Int) :
    0 < sgnSq (2 * v) + 2 * sgnSq u ↔ 0 < sgnSq u + 2 * sgnSq v := by
  have h : sgnSq (2 * v) = 4 * sgnSq v := sgnSq_mul_pos (by decide : (0 : Int) < 2) v
  constructor <;> intro hp <;> omega

private theorem sqrt2Pos_cross {u1 v1 u2 v2 : Int}
    (hu1 : 0 < u1) (hv1 : v1 < 0) (hsq1 : 2 * (v1 * v1) < u1 * u1)
    (hv2 : 0 < v2) (hsq2 : u2 * u2 < 2 * (v2 * v2)) :
    u2 * v1 < u1 * v2 := by
  have hid : (u1 * v2) * (u1 * v2) - (u2 * v1) * (u2 * v1) =
      (u1 * u1 - 2 * (v1 * v1)) * (v2 * v2) +
      (v1 * v1) * (2 * (v2 * v2) - u2 * u2) := by poly_ring_r
  have hp1 : 0 < (u1 * u1 - 2 * (v1 * v1)) * (v2 * v2) :=
    Int.mul_pos (by omega) (Int.mul_pos hv2 hv2)
  have hp2 : 0 < (v1 * v1) * (2 * (v2 * v2) - u2 * u2) :=
    Int.mul_pos (Int.mul_pos_of_neg_of_neg hv1 hv1) (by omega)
  have hpos_uv : 0 < u1 * v2 := Int.mul_pos hu1 hv2
  rcases Decidable.em (u2 * v1 < u1 * v2) with hlt | hnlt
  · exact hlt
  · have : (u2 * v1) * (u2 * v1) - (u1 * v2) * (u1 * v2) =
        (u2 * v1 - u1 * v2) * (u2 * v1 + u1 * v2) := by poly_ring_r
    have hp : 0 ≤ (u2 * v1 - u1 * v2) * (u2 * v1 + u1 * v2) :=
      Int.mul_nonneg (by omega) (by omega)
    omega

private theorem sqrt2Pos_add_nonneg_u {u1 v1 u2 v2 : Int}
    (hu : 0 ≤ u1 + u2)
    (h1 : 0 < sgnSq u1 + 2 * sgnSq v1) (h2 : 0 < sgnSq u2 + 2 * sgnSq v2) :
    0 < sgnSq (u1 + u2) + 2 * sgnSq (v1 + v2) := by
  rw [sqrt2Pos_iff] at h1 h2 ⊢
  by_cases hv : 0 ≤ v1 + v2
  · left
    refine ⟨hu, hv, ?_⟩
    rcases Decidable.em (u1 + u2 = 0) with hu0 | hune
    · rcases Decidable.em (v1 + v2 = 0) with hv0 | hvne
      · exfalso
        have hu2eq : u2 = -u1 := by omega
        have hv2eq : v2 = -v1 := by omega
        subst hu2eq; subst hv2eq
        rcases h1 with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;>
          rcases h2 with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;>
          (try omega)
        · have e1 : (-u1) * (-u1) = u1 * u1 := Int.neg_mul_neg u1 u1
          have e2 : (-v1) * (-v1) = v1 * v1 := Int.neg_mul_neg v1 v1
          omega
        · have e1 : (-u1) * (-u1) = u1 * u1 := Int.neg_mul_neg u1 u1
          have e2 : (-v1) * (-v1) = v1 * v1 := Int.neg_mul_neg v1 v1
          omega
      · exact Or.inr (by omega)
    · exact Or.inl (by omega)
  · right; left
    have hvn : v1 + v2 < 0 := by omega
    rcases h1 with ⟨hu1, hv1, _⟩ | ⟨hu1, hv1, hsq1⟩ | ⟨hu1, hv1, hsq1⟩
    · rcases h2 with ⟨_, hv2, _⟩ | ⟨hu2, hv2, hsq2⟩ | ⟨_, hv2, _⟩
      · omega
      · have hv_bound : (v1 + v2) * (v1 + v2) ≤ v2 * v2 := by
          have : v2 * v2 - (v1 + v2) * (v1 + v2) = (-v1) * (v1 + 2 * v2) := by poly_ring_r
          have hp : 0 ≤ (-v1) * (v1 + 2 * v2) :=
            Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
          omega
        have hu_bound : u2 * u2 ≤ (u1 + u2) * (u1 + u2) := by
          have : (u1 + u2) * (u1 + u2) - u2 * u2 = u1 * (u1 + 2 * u2) := by poly_ring_r
          have hp : 0 ≤ u1 * (u1 + 2 * u2) := Int.mul_nonneg hu1 (by omega)
          omega
        exact ⟨by omega, hvn, by omega⟩
      · omega
    · rcases h2 with ⟨hu2, hv2, _⟩ | ⟨hu2, hv2, hsq2⟩ | ⟨_, hv2, hsq2⟩
      · have hv_bound : (v1 + v2) * (v1 + v2) ≤ v1 * v1 := by
          have : v1 * v1 - (v1 + v2) * (v1 + v2) = (-v2) * (v2 + 2 * v1) := by poly_ring_r
          have hp : 0 ≤ (-v2) * (v2 + 2 * v1) :=
            Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
          omega
        have hu_bound : u1 * u1 ≤ (u1 + u2) * (u1 + u2) := by
          have : (u1 + u2) * (u1 + u2) - u1 * u1 = u2 * (u2 + 2 * u1) := by poly_ring_r
          have hp : 0 ≤ u2 * (u2 + 2 * u1) := Int.mul_nonneg hu2 (by omega)
          omega
        exact ⟨by omega, hvn, by omega⟩
      · have hcs : 2 * (v1 * v2) < u1 * u2 := by
          rcases Decidable.em (2 * (v1 * v2) < u1 * u2) with hlt | hnlt
          · exact hlt
          · exfalso
            have hpos1 : 0 < u1 * u2 := Int.mul_pos hu1 hu2
            have hsq_le : (u1 * u2) * (u1 * u2) ≤ (2 * (v1 * v2)) * (2 * (v1 * v2)) := by
              have : (2 * (v1 * v2)) * (2 * (v1 * v2)) - (u1 * u2) * (u1 * u2) =
                  (2 * (v1 * v2) - u1 * u2) * (2 * (v1 * v2) + u1 * u2) := by poly_ring_r
              have hp : 0 ≤ (2 * (v1 * v2) - u1 * u2) * (2 * (v1 * v2) + u1 * u2) :=
                Int.mul_nonneg (by omega) (by omega)
              omega
            have hid : (u1 * u2) * (u1 * u2) - (2 * (v1 * v2)) * (2 * (v1 * v2)) =
                (u1 * u1 - 2 * (v1 * v1)) * (u2 * u2) +
                2 * (v1 * v1) * (u2 * u2 - 2 * (v2 * v2)) := by poly_ring_r
            have hpA : 0 < (u1 * u1 - 2 * (v1 * v1)) * (u2 * u2) :=
              Int.mul_pos (by omega) (Int.mul_pos hu2 hu2)
            have hpB : 0 ≤ 2 * (v1 * v1) * (u2 * u2 - 2 * (v2 * v2)) :=
              Int.mul_nonneg (Int.mul_nonneg (by decide) (Int.mul_nonneg_of_nonpos_of_nonpos
                (Int.le_of_lt hv1) (Int.le_of_lt hv1))) (by omega)
            omega
        have hexp : (u1 + u2) * (u1 + u2) - 2 * ((v1 + v2) * (v1 + v2)) =
            (u1 * u1 - 2 * (v1 * v1)) + (u2 * u2 - 2 * (v2 * v2)) +
            2 * (u1 * u2 - 2 * (v1 * v2)) := by poly_ring_r
        exact ⟨by omega, hvn, by omega⟩
      · have hcross := sqrt2Pos_cross hu1 hv1 hsq1 hv2 hsq2
        have hu12_pos : 0 < u1 + u2 := by
          have hid : (-v1) * (u1 + u2) = u1 * (-v1 - v2) + (u1 * v2 - u2 * v1) := by poly_ring_r
          have hp1 : 0 < u1 * (-v1 - v2) := Int.mul_pos hu1 (by omega)
          rcases Decidable.em (0 < u1 + u2) with h | hn
          · exact h
          · have : (-v1) * (u1 + u2) ≤ 0 :=
              Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
            omega
        have hsq_final : 2 * ((v1 + v2) * (v1 + v2)) < (u1 + u2) * (u1 + u2) := by
          have hid1 : (-v1) * (u1 + u2) - u1 * (-v1 - v2) = u1 * v2 - u2 * v1 := by poly_ring_r
          have hposL : 0 < u1 * (-v1 - v2) := Int.mul_pos hu1 (by omega)
          have hsq1_lt : (u1 * (-v1 - v2)) * (u1 * (-v1 - v2)) <
              ((-v1) * (u1 + u2)) * ((-v1) * (u1 + u2)) := by
            have : ((-v1) * (u1 + u2)) * ((-v1) * (u1 + u2)) -
                (u1 * (-v1 - v2)) * (u1 * (-v1 - v2)) =
                ((-v1) * (u1 + u2) - u1 * (-v1 - v2)) *
                ((-v1) * (u1 + u2) + u1 * (-v1 - v2)) := by poly_ring_r
            have hp : 0 < ((-v1) * (u1 + u2) - u1 * (-v1 - v2)) *
                ((-v1) * (u1 + u2) + u1 * (-v1 - v2)) := Int.mul_pos (by omega) (by omega)
            omega
          have hsq2_lt : (v1 * v1) * (2 * ((v1 + v2) * (v1 + v2))) <
              (u1 * (-v1 - v2)) * (u1 * (-v1 - v2)) := by
            have hid2 : (u1 * (-v1 - v2)) * (u1 * (-v1 - v2)) -
                (v1 * v1) * (2 * ((v1 + v2) * (v1 + v2))) =
                (u1 * u1 - 2 * (v1 * v1)) * ((v1 + v2) * (v1 + v2)) := by poly_ring_r
            have hp : 0 < (u1 * u1 - 2 * (v1 * v1)) * ((v1 + v2) * (v1 + v2)) :=
              Int.mul_pos (by omega) (Int.mul_pos_of_neg_of_neg hvn hvn)
            omega
          have heqR : ((-v1) * (u1 + u2)) * ((-v1) * (u1 + u2)) =
              (v1 * v1) * ((u1 + u2) * (u1 + u2)) := by poly_ring_r
          have hv1sq : 0 < v1 * v1 := Int.mul_pos_of_neg_of_neg hv1 hv1
          rcases Decidable.em (2 * ((v1 + v2) * (v1 + v2)) < (u1 + u2) * (u1 + u2)) with h | hn
          · exact h
          · have : (v1 * v1) * ((u1 + u2) * (u1 + u2) - 2 * ((v1 + v2) * (v1 + v2))) ≤ 0 :=
              Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hv1sq) (by omega)
            have hid3 : (v1 * v1) * ((u1 + u2) * (u1 + u2)) -
                (v1 * v1) * (2 * ((v1 + v2) * (v1 + v2))) =
                (v1 * v1) * ((u1 + u2) * (u1 + u2) - 2 * ((v1 + v2) * (v1 + v2))) := by poly_ring_r
            omega
        exact ⟨hu12_pos, hvn, hsq_final⟩
    · rcases h2 with ⟨_, hv2, _⟩ | ⟨hu2, hv2, hsq2⟩ | ⟨_, hv2, _⟩
      · omega
      · have hcross := sqrt2Pos_cross hu2 hv2 hsq2 hv1 hsq1
        have hu12_pos : 0 < u1 + u2 := by
          have hid : (-v2) * (u1 + u2) = u2 * (-v1 - v2) + (u2 * v1 - u1 * v2) := by poly_ring_r
          have hp1 : 0 < u2 * (-v1 - v2) := Int.mul_pos hu2 (by omega)
          rcases Decidable.em (0 < u1 + u2) with h | hn
          · exact h
          · have : (-v2) * (u1 + u2) ≤ 0 :=
              Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
            omega
        have hsq_final : 2 * ((v1 + v2) * (v1 + v2)) < (u1 + u2) * (u1 + u2) := by
          have hid1 : (-v2) * (u1 + u2) - u2 * (-v1 - v2) = u2 * v1 - u1 * v2 := by poly_ring_r
          have hposL : 0 < u2 * (-v1 - v2) := Int.mul_pos hu2 (by omega)
          have hsq1_lt : (u2 * (-v1 - v2)) * (u2 * (-v1 - v2)) <
              ((-v2) * (u1 + u2)) * ((-v2) * (u1 + u2)) := by
            have : ((-v2) * (u1 + u2)) * ((-v2) * (u1 + u2)) -
                (u2 * (-v1 - v2)) * (u2 * (-v1 - v2)) =
                ((-v2) * (u1 + u2) - u2 * (-v1 - v2)) *
                ((-v2) * (u1 + u2) + u2 * (-v1 - v2)) := by poly_ring_r
            have hp : 0 < ((-v2) * (u1 + u2) - u2 * (-v1 - v2)) *
                ((-v2) * (u1 + u2) + u2 * (-v1 - v2)) := Int.mul_pos (by omega) (by omega)
            omega
          have hsq2_lt : (v2 * v2) * (2 * ((v1 + v2) * (v1 + v2))) <
              (u2 * (-v1 - v2)) * (u2 * (-v1 - v2)) := by
            have hid2 : (u2 * (-v1 - v2)) * (u2 * (-v1 - v2)) -
                (v2 * v2) * (2 * ((v1 + v2) * (v1 + v2))) =
                (u2 * u2 - 2 * (v2 * v2)) * ((v1 + v2) * (v1 + v2)) := by poly_ring_r
            have hp : 0 < (u2 * u2 - 2 * (v2 * v2)) * ((v1 + v2) * (v1 + v2)) :=
              Int.mul_pos (by omega) (Int.mul_pos_of_neg_of_neg hvn hvn)
            omega
          have heqR : ((-v2) * (u1 + u2)) * ((-v2) * (u1 + u2)) =
              (v2 * v2) * ((u1 + u2) * (u1 + u2)) := by poly_ring_r
          have hv2sq : 0 < v2 * v2 := Int.mul_pos_of_neg_of_neg hv2 hv2
          rcases Decidable.em (2 * ((v1 + v2) * (v1 + v2)) < (u1 + u2) * (u1 + u2)) with h | hn
          · exact h
          · have : (v2 * v2) * ((u1 + u2) * (u1 + u2) - 2 * ((v1 + v2) * (v1 + v2))) ≤ 0 :=
              Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hv2sq) (by omega)
            have hid3 : (v2 * v2) * ((u1 + u2) * (u1 + u2)) -
                (v2 * v2) * (2 * ((v1 + v2) * (v1 + v2))) =
                (v2 * v2) * ((u1 + u2) * (u1 + u2) - 2 * ((v1 + v2) * (v1 + v2))) := by poly_ring_r
            omega
        exact ⟨hu12_pos, hvn, hsq_final⟩
      · omega

private theorem sqrt2Pos_add {u1 v1 u2 v2 : Int}
    (h1 : 0 < sgnSq u1 + 2 * sgnSq v1) (h2 : 0 < sgnSq u2 + 2 * sgnSq v2) :
    0 < sgnSq (u1 + u2) + 2 * sgnSq (v1 + v2) := by
  by_cases hu : 0 ≤ u1 + u2
  · exact sqrt2Pos_add_nonneg_u hu h1 h2
  · by_cases hv : 0 ≤ v1 + v2
    · rw [← sqrt2Pos_mul_sqrt2]
      have heq : 2 * (v1 + v2) = 2 * v1 + 2 * v2 := by poly_ring_r
      rw [heq]
      exact sqrt2Pos_add_nonneg_u (by omega)
        ((sqrt2Pos_mul_sqrt2 u1 v1).mpr h1) ((sqrt2Pos_mul_sqrt2 u2 v2).mpr h2)
    · exfalso
      have h1' := (sqrt2Pos_iff u1 v1).mp h1
      have h2' := (sqrt2Pos_iff u2 v2).mp h2
      rcases h1' with ⟨_, _, _⟩ | ⟨hu1, hv1, hsq1⟩ | ⟨hu1, hv1, hsq1⟩ <;>
        rcases h2' with ⟨_, _, _⟩ | ⟨hu2, hv2, hsq2⟩ | ⟨hu2, hv2, hsq2⟩ <;>
        (try omega)
      · have hcross := sqrt2Pos_cross hu1 hv1 hsq1 hv2 hsq2
        have hid : (-v1) * (u1 + u2) = u1 * (-v1 - v2) + (u1 * v2 - u2 * v1) := by poly_ring_r
        have hp1 : 0 < u1 * (-v1 - v2) := Int.mul_pos hu1 (by omega)
        have hn1 : (-v1) * (u1 + u2) < 0 := Int.mul_neg_of_pos_of_neg (by omega) (by omega)
        omega
      · have hcross := sqrt2Pos_cross hu2 hv2 hsq2 hv1 hsq1
        have hid : (-v2) * (u1 + u2) = u2 * (-v1 - v2) + (u2 * v1 - u1 * v2) := by poly_ring_r
        have hp1 : 0 < u2 * (-v1 - v2) := Int.mul_pos hu2 (by omega)
        have hn1 : (-v2) * (u1 + u2) < 0 := Int.mul_neg_of_pos_of_neg (by omega) (by omega)
        omega

private theorem sqrt2Pos_mul_nonneg_left {u1 v1 u2 v2 : Int}
    (hu1 : 0 ≤ u1) (hv1 : 0 ≤ v1) (hor1 : 0 < u1 ∨ 0 < v1)
    (h2 : 0 < sgnSq u2 + 2 * sgnSq v2) :
    0 < sgnSq (u1 * u2 + 2 * v1 * v2) + 2 * sgnSq (u1 * v2 + v1 * u2) := by
  by_cases hu1p : 0 < u1
  · by_cases hv1p : 0 < v1
    · have hA : 0 < sgnSq (u1 * u2) + 2 * sgnSq (u1 * v2) := by
        rw [sgnSq_mul_pos hu1p, sgnSq_mul_pos hu1p]
        have : u1 * u1 * sgnSq u2 + 2 * (u1 * u1 * sgnSq v2) =
            (u1 * u1) * (sgnSq u2 + 2 * sgnSq v2) := by poly_ring_r
        rw [this]
        exact Int.mul_pos (Int.mul_pos hu1p hu1p) h2
      have hB : 0 < sgnSq (v1 * (2 * v2)) + 2 * sgnSq (v1 * u2) := by
        rw [sgnSq_mul_pos hv1p, sgnSq_mul_pos hv1p]
        have : v1 * v1 * sgnSq (2 * v2) + 2 * (v1 * v1 * sgnSq u2) =
            (v1 * v1) * (sgnSq (2 * v2) + 2 * sgnSq u2) := by poly_ring_r
        rw [this]
        exact Int.mul_pos (Int.mul_pos hv1p hv1p) ((sqrt2Pos_mul_sqrt2 u2 v2).mpr h2)
      have heq : u1 * u2 + v1 * (2 * v2) = u1 * u2 + 2 * v1 * v2 := by poly_ring_r
      rw [← heq]
      exact sqrt2Pos_add hA hB
    · have hv10 : v1 = 0 := by omega
      subst hv10
      have heq1 : u1 * u2 + 2 * 0 * v2 = u1 * u2 := by poly_ring_r
      have heq2 : u1 * v2 + 0 * u2 = u1 * v2 := by poly_ring_r
      rw [heq1, heq2, sgnSq_mul_pos hu1p, sgnSq_mul_pos hu1p]
      have : u1 * u1 * sgnSq u2 + 2 * (u1 * u1 * sgnSq v2) =
          (u1 * u1) * (sgnSq u2 + 2 * sgnSq v2) := by poly_ring_r
      rw [this]
      exact Int.mul_pos (Int.mul_pos hu1p hu1p) h2
  · have hu10 : u1 = 0 := by omega
    have hv1p : 0 < v1 := by omega
    subst hu10
    have heq1 : 0 * u2 + 2 * v1 * v2 = v1 * (2 * v2) := by poly_ring_r
    have heq2 : 0 * v2 + v1 * u2 = v1 * u2 := by poly_ring_r
    rw [heq1, heq2, sgnSq_mul_pos hv1p, sgnSq_mul_pos hv1p]
    have : v1 * v1 * sgnSq (2 * v2) + 2 * (v1 * v1 * sgnSq u2) =
        (v1 * v1) * (sgnSq (2 * v2) + 2 * sgnSq u2) := by poly_ring_r
    rw [this]
    exact Int.mul_pos (Int.mul_pos hv1p hv1p) ((sqrt2Pos_mul_sqrt2 u2 v2).mpr h2)

private theorem sqrt2Pos_mul {u1 v1 u2 v2 : Int}
    (h1 : 0 < sgnSq u1 + 2 * sgnSq v1) (h2 : 0 < sgnSq u2 + 2 * sgnSq v2) :
    0 < sgnSq (u1 * u2 + 2 * v1 * v2) + 2 * sgnSq (u1 * v2 + v1 * u2) := by
  have h1' := (sqrt2Pos_iff u1 v1).mp h1
  have h2' := (sqrt2Pos_iff u2 v2).mp h2
  have hnorm : (u1 * u2 + 2 * v1 * v2) * (u1 * u2 + 2 * v1 * v2) -
      2 * ((u1 * v2 + v1 * u2) * (u1 * v2 + v1 * u2)) =
      (u1 * u1 - 2 * (v1 * v1)) * (u2 * u2 - 2 * (v2 * v2)) := by poly_ring_r
  have hcomm1 : u1 * u2 + 2 * v1 * v2 = u2 * u1 + 2 * v2 * v1 := by poly_ring_r
  have hcomm2 : u1 * v2 + v1 * u2 = u2 * v1 + v2 * u1 := by poly_ring_r
  rcases h1' with ⟨hu1, hv1, hor1⟩ | ⟨hu1, hv1, hsq1⟩ | ⟨hu1, hv1, hsq1⟩
  · exact sqrt2Pos_mul_nonneg_left hu1 hv1 hor1 h2
  · rcases h2' with ⟨hu2, hv2, hor2⟩ | ⟨hu2, hv2, hsq2⟩ | ⟨hu2, hv2, hsq2⟩
    · rw [hcomm1, hcomm2]
      exact sqrt2Pos_mul_nonneg_left hu2 hv2 hor2 h1
    · rw [sqrt2Pos_iff]; right; left
      have hA : 0 < u1 * u2 := Int.mul_pos hu1 hu2
      have hB : 0 < v1 * v2 := Int.mul_pos_of_neg_of_neg hv1 hv2
      have hC : u1 * v2 < 0 := Int.mul_neg_of_pos_of_neg hu1 hv2
      have hD : v1 * u2 < 0 := Int.mul_neg_of_neg_of_pos hv1 hu2
      have e : 2 * v1 * v2 = 2 * (v1 * v2) := by poly_ring_r
      have hp : 0 < (u1 * u1 - 2 * (v1 * v1)) * (u2 * u2 - 2 * (v2 * v2)) :=
        Int.mul_pos (by omega) (by omega)
      exact ⟨by omega, by omega, by omega⟩
    · rw [sqrt2Pos_iff]; right; right
      have hA : u1 * u2 < 0 := Int.mul_neg_of_pos_of_neg hu1 hu2
      have hB : v1 * v2 < 0 := Int.mul_neg_of_neg_of_pos hv1 hv2
      have hC : 0 < u1 * v2 := Int.mul_pos hu1 hv2
      have hD : 0 < v1 * u2 := Int.mul_pos_of_neg_of_neg hv1 hu2
      have e : 2 * v1 * v2 = 2 * (v1 * v2) := by poly_ring_r
      have hn : (u1 * u1 - 2 * (v1 * v1)) * (u2 * u2 - 2 * (v2 * v2)) < 0 :=
        Int.mul_neg_of_pos_of_neg (by omega) (by omega)
      exact ⟨by omega, by omega, by omega⟩
  · rcases h2' with ⟨hu2, hv2, hor2⟩ | ⟨hu2, hv2, hsq2⟩ | ⟨hu2, hv2, hsq2⟩
    · rw [hcomm1, hcomm2]
      exact sqrt2Pos_mul_nonneg_left hu2 hv2 hor2 h1
    · rw [sqrt2Pos_iff]; right; right
      have hA : u1 * u2 < 0 := Int.mul_neg_of_neg_of_pos hu1 hu2
      have hB : v1 * v2 < 0 := Int.mul_neg_of_pos_of_neg hv1 hv2
      have hC : 0 < u1 * v2 := Int.mul_pos_of_neg_of_neg hu1 hv2
      have hD : 0 < v1 * u2 := Int.mul_pos hv1 hu2
      have e : 2 * v1 * v2 = 2 * (v1 * v2) := by poly_ring_r
      have hn : (u1 * u1 - 2 * (v1 * v1)) * (u2 * u2 - 2 * (v2 * v2)) < 0 :=
        Int.mul_neg_of_neg_of_pos (by omega) (by omega)
      exact ⟨by omega, by omega, by omega⟩
    · rw [sqrt2Pos_iff]; right; left
      have hA : 0 < u1 * u2 := Int.mul_pos_of_neg_of_neg hu1 hu2
      have hB : 0 < v1 * v2 := Int.mul_pos hv1 hv2
      have hC : u1 * v2 < 0 := Int.mul_neg_of_neg_of_pos hu1 hv2
      have hD : v1 * u2 < 0 := Int.mul_neg_of_pos_of_neg hv1 hu2
      have e : 2 * v1 * v2 = 2 * (v1 * v2) := by poly_ring_r
      have hp : 0 < (u1 * u1 - 2 * (v1 * v1)) * (u2 * u2 - 2 * (v2 * v2)) :=
        Int.mul_pos_of_neg_of_neg (by omega) (by omega)
      exact ⟨by omega, by omega, by omega⟩

theorem isPos_congr {x y : Dyadic} (h : x ≈ y) : isPos x ↔ isPos y := by
  unfold isPos
  have hp1 : 0 < pow2Int y.k := pow2Int_pos y.k
  have hp2 : 0 < pow2Int x.k := pow2Int_pos x.k
  have h1 : (pow2Int y.k * pow2Int y.k) * (sgnSq x.a + 2 * sgnSq x.b) =
      sgnSq (pow2Int y.k * x.a) + 2 * sgnSq (pow2Int y.k * x.b) := by
    rw [sgnSq_mul_pos hp1, sgnSq_mul_pos hp1]; poly_ring_r
  have h2 : (pow2Int x.k * pow2Int x.k) * (sgnSq y.a + 2 * sgnSq y.b) =
      sgnSq (pow2Int x.k * y.a) + 2 * sgnSq (pow2Int x.k * y.b) := by
    rw [sgnSq_mul_pos hp2, sgnSq_mul_pos hp2]; poly_ring_r
  have ha : pow2Int y.k * x.a = pow2Int x.k * y.a := by
    rw [Int.mul_comm, h.1, Int.mul_comm]
  have hb : pow2Int y.k * x.b = pow2Int x.k * y.b := by
    rw [Int.mul_comm, h.2, Int.mul_comm]
  have heq : (pow2Int y.k * pow2Int y.k) * (sgnSq x.a + 2 * sgnSq x.b) =
      (pow2Int x.k * pow2Int x.k) * (sgnSq y.a + 2 * sgnSq y.b) := by
    rw [h1, h2, ha, hb]
  have hsq1 : 0 < pow2Int y.k * pow2Int y.k := Int.mul_pos hp1 hp1
  have hsq2 : 0 < pow2Int x.k * pow2Int x.k := Int.mul_pos hp2 hp2
  constructor
  · intro hx
    have hprod : 0 < (pow2Int x.k * pow2Int x.k) * (sgnSq y.a + 2 * sgnSq y.b) := by
      rw [← heq]; exact Int.mul_pos hsq1 hx
    rcases Decidable.em (0 < sgnSq y.a + 2 * sgnSq y.b) with hy | hny
    · exact hy
    · have : (pow2Int x.k * pow2Int x.k) * (sgnSq y.a + 2 * sgnSq y.b) ≤ 0 :=
        Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hsq2) (by omega)
      omega
  · intro hy
    have hprod : 0 < (pow2Int y.k * pow2Int y.k) * (sgnSq x.a + 2 * sgnSq x.b) := by
      rw [heq]; exact Int.mul_pos hsq2 hy
    rcases Decidable.em (0 < sgnSq x.a + 2 * sgnSq x.b) with hx | hnx
    · exact hx
    · have : (pow2Int y.k * pow2Int y.k) * (sgnSq x.a + 2 * sgnSq x.b) ≤ 0 :=
        Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hsq1) (by omega)
      omega

theorem isPos_add {x y : Dyadic} (hx : isPos x) (hy : isPos y) : isPos (add x y) := by
  rw [isPos_congr (add_spec x y)]
  unfold isPos
  dsimp only
  have hp1 : 0 < pow2Int y.k := pow2Int_pos y.k
  have hp2 : 0 < pow2Int x.k := pow2Int_pos x.k
  have hx' : 0 < sgnSq (x.a * pow2Int y.k) + 2 * sgnSq (x.b * pow2Int y.k) := by
    rw [Int.mul_comm x.a, Int.mul_comm x.b, sgnSq_mul_pos hp1, sgnSq_mul_pos hp1]
    have : pow2Int y.k * pow2Int y.k * sgnSq x.a + 2 * (pow2Int y.k * pow2Int y.k * sgnSq x.b) =
        (pow2Int y.k * pow2Int y.k) * (sgnSq x.a + 2 * sgnSq x.b) := by poly_ring_r
    rw [this]
    exact Int.mul_pos (Int.mul_pos hp1 hp1) hx
  have hy' : 0 < sgnSq (y.a * pow2Int x.k) + 2 * sgnSq (y.b * pow2Int x.k) := by
    rw [Int.mul_comm y.a, Int.mul_comm y.b, sgnSq_mul_pos hp2, sgnSq_mul_pos hp2]
    have : pow2Int x.k * pow2Int x.k * sgnSq y.a + 2 * (pow2Int x.k * pow2Int x.k * sgnSq y.b) =
        (pow2Int x.k * pow2Int x.k) * (sgnSq y.a + 2 * sgnSq y.b) := by poly_ring_r
    rw [this]
    exact Int.mul_pos (Int.mul_pos hp2 hp2) hy
  exact sqrt2Pos_add hx' hy'

theorem isPos_mul {x y : Dyadic} (hx : isPos x) (hy : isPos y) : isPos (mul x y) :=
  sqrt2Pos_mul hx hy

theorem isPos_trichotomy (x : Dyadic) : isPos x ∨ (x ≈ zero) ∨ isPos (neg x) := by
  unfold isPos neg
  dsimp only
  rw [sgnSq_neg, sgnSq_neg]
  rcases Int.lt_trichotomy 0 (sgnSq x.a + 2 * sgnSq x.b) with hp | h0 | hn
  · exact Or.inl hp
  · right; left
    have hab : x.a = 0 ∧ x.b = 0 := by
      unfold sgnSq at h0
      by_cases ha : 0 ≤ x.a <;> by_cases hb : 0 ≤ x.b <;> simp only [ha, hb, ↓reduceIte] at h0
      · have ha2 : 0 ≤ x.a * x.a := Int.mul_nonneg ha ha
        have hb2 : 0 ≤ x.b * x.b := Int.mul_nonneg hb hb
        have ha0 : x.a * x.a = 0 := by omega
        have hb0 : x.b * x.b = 0 := by omega
        exact ⟨(Int.mul_eq_zero.mp ha0).elim id id, (Int.mul_eq_zero.mp hb0).elim id id⟩
      · exact int_sq_eq_two_sq (by omega)
      · exact int_sq_eq_two_sq (by omega)
      · have ha2 : 0 < x.a * x.a := Int.mul_pos_of_neg_of_neg (by omega) (by omega)
        have hb2 : 0 < x.b * x.b := Int.mul_pos_of_neg_of_neg (by omega) (by omega)
        omega
    constructor <;> simp [zero, hab.1, hab.2]
  · exact Or.inr (Or.inr (by omega))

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

end DyadicQ

/-! ### Section 1: Exact Householder Master Equation for Causal `FinGoI` Wire Contraction -/

/-- Matrix-vector product `(V r)_i = sum_l V_{i,l} * r_l`. -/
def matVec {m n : Nat} {R : Type} [Zero R] [Add R] [Mul R]
    (V : Mat m n R) (r : Fin n → R) : Fin m → R :=
  fun i => finSum (fun l : Fin n => V i l * r l)

/-- Exact `(k + 1) × (k + 1)` Householder wire-lift of a `k × k` matrix `V` along `r : Fin k → R`:
    `(0, 0) ↦ 0`, `(0, j+1) ↦ r j`, `(i+1, 0) ↦ (V r)_i`, `(i+1, j+1) ↦ V i j - (V r)_i * r j`. -/
def householderLift {k : Nat} {R : Type} [CommRingOps R]
    (V : Mat k k R) (r : Fin k → R) : Mat (k + 1) (k + 1) R :=
  Fin.cases
    (Fin.cases 0 r)
    (fun i => Fin.cases (matVec V r i) (fun j => V i j - matVec V r i * r j))

/-- Single-wire causal `FinGoI` contraction eliminating wire `0` (with internal wire `U 0 0 = 0`):
    `(contractWire0 U)_{i, j} = U_{i+1, j+1} + U_{i+1, 0} * U_{0, j+1}`. -/
def contractWire0 {k : Nat} {R : Type} [Add R] [Mul R]
    (U : Mat (k + 1) (k + 1) R) : Mat k k R :=
  fun i j => U i.succ j.succ + U i.succ 0 * U 0 j.succ

@[simp] theorem householderLift_zero_zero {k : Nat} {R : Type} [CommRingOps R]
    (V : Mat k k R) (r : Fin k → R) :
    householderLift V r 0 0 = 0 := rfl

@[simp] theorem householderLift_zero_succ {k : Nat} {R : Type} [CommRingOps R]
    (V : Mat k k R) (r : Fin k → R) (j : Fin k) :
    householderLift V r 0 j.succ = r j := rfl

@[simp] theorem householderLift_succ_zero {k : Nat} {R : Type} [CommRingOps R]
    (V : Mat k k R) (r : Fin k → R) (i : Fin k) :
    householderLift V r i.succ 0 = matVec V r i := rfl

@[simp] theorem householderLift_succ_succ {k : Nat} {R : Type} [CommRingOps R]
    (V : Mat k k R) (r : Fin k → R) (i j : Fin k) :
    householderLift V r i.succ j.succ = V i j - matVec V r i * r j := rfl

/-- Exact causal wire-0 contraction recovers `V`: `contractWire0 (householderLift V r) = V`
    (holds algebraically for all `r`, and for unit `r` where `householderLift V r` is orthogonal). -/
theorem contractWire0_householderLift {k : Nat} {R : Type} [CommRingOps R]
    (V : Mat k k R) (r : Fin k → R) :
    contractWire0 (householderLift V r) = V := by
  funext i j
  simp only [contractWire0, householderLift_succ_succ, householderLift_succ_zero,
    householderLift_zero_succ]
  poly_ring_r

/-- Bridge to `FinGoI.execGoI`: for any `(k + 1) × (k + 1)` `Dyadic` conduct `U`,
    reindexing `Fin (1 + k)` to `Fin (k + 1)` and running open 1-step Schur-complement GoI
    execution `execGoI` on wire `0` with oracle `I_1` agrees entrywise with `contractWire0 U`. -/
theorem contractWire0_eq_execGoI_1wire {k : Nat} (U : Mat (k + 1) (k + 1) Dyadic) :
    let U' : Mat (1 + k) (1 + k) Dyadic := fun i j => U ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
    MatEquiv
      (execGoI (block11 U') (block12 U') (block21 U') (block22 U') (matId 1) 1)
      (contractWire0 U) := by
  intro U' i j
  have h0s : ∀ x : Fin k, U' (Fin.castAdd k (Fin.last 0)) (Fin.natAdd 1 x) = U 0 x.succ := by
    intro x; dsimp only [U']; congr 1 <;> (ext; simp [Fin.natAdd]; omega)
  have hs0 : ∀ x : Fin k, U' (Fin.natAdd 1 x) (Fin.castAdd k (Fin.last 0)) = U x.succ 0 := by
    intro x; dsimp only [U']; congr 1 <;> (ext; simp [Fin.natAdd]; omega)
  have hss : ∀ x y : Fin k, U' (Fin.natAdd 1 x) (Fin.natAdd 1 y) = U x.succ y.succ := by
    intro x y; dsimp only [U']; congr 1 <;> (ext; simp [Fin.natAdd]; omega)
  simp only [execGoI, neumannSum, matPow, matZero, block12, block21, block22,
    matAdd, matMul, matId, contractWire0, finSum, eq_self, ↓reduceIte, h0s, hs0, hss,
    show (0 : Dyadic) = Dyadic.zero from rfl, show (1 : Dyadic) = Dyadic.one from rfl]
  dyadic_ring

section HouseholderOrthogonal

variable {k : Nat} {R : Type} [CommRingOps R]

/-- Helper: if `V^T V = I_k`, then `(V^T (V r))_j = r_j`. -/
private theorem vt_matVec_eq {V : Mat k k R} (hVtV : matMul (transpose V) V = matId k)
    (r : Fin k → R) (j : Fin k) :
    finSum (fun i : Fin k => V i j * matVec V r i) = r j := by
  unfold matVec
  have h1 : (fun i : Fin k => V i j * finSum (fun l : Fin k => V i l * r l)) =
      (fun i : Fin k => finSum (fun l : Fin k => (V i j * V i l) * r l)) := by
    funext i
    rw [← finSum_mul_left]
    exact finSum_congr (fun l => (mul_assoc _ _ _).symm)
  rw [h1, finSum_comm]
  have h2 : (fun l : Fin k => finSum (fun i : Fin k => (V i j * V i l) * r l)) =
      (fun l : Fin k => (matMul (transpose V) V) j l * r l) := by
    funext l
    rw [finSum_mul_right]
    rfl
  rw [h2, hVtV]
  change (matMul (matId k) (fun l (_ : Fin 1) => r l)) j 0 = r j
  rw [matMul_id_left]

/-- Helper: if `V^T V = I_k` and `r^T r = 1`, then `(V r)^T (V r) = 1`. -/
private theorem matVec_norm_sq {V : Mat k k R} (hVtV : matMul (transpose V) V = matId k)
    {r : Fin k → R} (hr : finSum (fun l : Fin k => r l * r l) = 1) :
    finSum (fun i : Fin k => matVec V r i * matVec V r i) = 1 := by
  have h1 : (fun i : Fin k => matVec V r i * matVec V r i) =
      (fun i : Fin k => finSum (fun l : Fin k => r l * (V i l * matVec V r i))) := by
    funext i
    calc matVec V r i * matVec V r i
        = finSum (fun l : Fin k => V i l * r l) * matVec V r i := rfl
      _ = finSum (fun l : Fin k => (V i l * r l) * matVec V r i) := (finSum_mul_right _ _).symm
      _ = finSum (fun l : Fin k => r l * (V i l * matVec V r i)) :=
          finSum_congr (fun l => by poly_ring_r)
  rw [h1, finSum_comm]
  have h2 : (fun l : Fin k => finSum (fun i : Fin k => r l * (V i l * matVec V r i))) =
      (fun l : Fin k => r l * r l) := by
    funext l
    rw [finSum_mul_left, vt_matVec_eq hVtV r l]
  rw [h2, hr]

/-- Left orthogonality of the Householder wire-lift:
    `V^T V = I_k` and `r^T r = 1` imply `(householderLift V r)^T (householderLift V r) = I_{k+1}`. -/
theorem householderLift_orthogonal_left (V : Mat k k R) (r : Fin k → R)
    (hVtV : matMul (transpose V) V = matId k)
    (hr : finSum (fun l : Fin k => r l * r l) = 1) :
    matMul (transpose (householderLift V r)) (householderLift V r) = matId (k + 1) := by
  have hwnorm : finSum (fun m : Fin k => matVec V r m * matVec V r m) = 1 :=
    matVec_norm_sq hVtV hr
  funext a b
  refine Fin.cases ?_ ?_ a
  · refine Fin.cases ?_ ?_ b
    · -- (0, 0)
      simp only [matMul, transpose, matId, ↓reduceIte]
      rw [finSum_succ]
      simp only [householderLift_zero_zero, householderLift_succ_zero]
      rw [hwnorm]
      poly_ring_r
    · -- (0, j.succ)
      intro j
      have hne : (0 : Fin (k + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
      simp only [matMul, transpose, matId, hne, ↓reduceIte]
      rw [finSum_succ]
      simp only [householderLift_zero_zero, householderLift_zero_succ,
        householderLift_succ_zero, householderLift_succ_succ]
      have hexp : (fun m : Fin k => matVec V r m * (V m j - matVec V r m * r j)) =
          (fun m : Fin k => V m j * matVec V r m - (matVec V r m * matVec V r m) * r j) :=
        funext (fun m => by poly_ring_r)
      rw [hexp, finSum_sub, finSum_mul_right, vt_matVec_eq hVtV r j, hwnorm]
      poly_ring_r
  · intro i
    refine Fin.cases ?_ ?_ b
    · -- (i.succ, 0)
      have hne : i.succ ≠ (0 : Fin (k + 1)) := Fin.succ_ne_zero i
      simp only [matMul, transpose, matId, hne, ↓reduceIte]
      rw [finSum_succ]
      simp only [householderLift_zero_zero, householderLift_zero_succ,
        householderLift_succ_zero, householderLift_succ_succ]
      have hexp : (fun m : Fin k => (V m i - matVec V r m * r i) * matVec V r m) =
          (fun m : Fin k => V m i * matVec V r m - (matVec V r m * matVec V r m) * r i) :=
        funext (fun m => by poly_ring_r)
      rw [hexp, finSum_sub, finSum_mul_right, vt_matVec_eq hVtV r i, hwnorm]
      poly_ring_r
    · -- (i.succ, j.succ)
      intro j
      simp only [matMul, transpose]
      rw [finSum_succ]
      simp only [householderLift_zero_succ, householderLift_succ_succ]
      have hexp : (fun m : Fin k => (V m i - matVec V r m * r i) * (V m j - matVec V r m * r j)) =
          (fun m : Fin k =>
            (V m i * V m j - (V m i * matVec V r m) * r j) +
            ((matVec V r m * matVec V r m) * (r i * r j) - (V m j * matVec V r m) * r i)) :=
        funext (fun m => by poly_ring_r)
      rw [hexp, finSum_add, finSum_sub, finSum_sub, finSum_mul_right, finSum_mul_right,
        finSum_mul_right, vt_matVec_eq hVtV r i, vt_matVec_eq hVtV r j, hwnorm]
      have hij : finSum (fun m : Fin k => V m i * V m j) = matId k i j := by
        rw [← hVtV]; rfl
      rw [hij]
      have hmatId : matId (k + 1) i.succ j.succ = (matId k i j : R) := by
        simp [matId, Fin.succ_inj]
      rw [hmatId]
      poly_ring_r

/-- Right orthogonality of the Householder wire-lift:
    `V V^T = I_k` and `r^T r = 1` imply `(householderLift V r) (householderLift V r)^T = I_{k+1}`. -/
theorem householderLift_orthogonal_right (V : Mat k k R) (r : Fin k → R)
    (hVVt : matMul V (transpose V) = matId k)
    (hr : finSum (fun l : Fin k => r l * r l) = 1) :
    matMul (householderLift V r) (transpose (householderLift V r)) = matId (k + 1) := by
  funext a b
  refine Fin.cases ?_ ?_ a
  · refine Fin.cases ?_ ?_ b
    · -- (0, 0)
      simp only [matMul, transpose, matId, ↓reduceIte]
      rw [finSum_succ]
      simp only [householderLift_zero_zero, householderLift_zero_succ]
      rw [hr]
      poly_ring_r
    · -- (0, j.succ)
      intro j
      have hne : (0 : Fin (k + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
      simp only [matMul, transpose, matId, hne, ↓reduceIte]
      rw [finSum_succ]
      simp only [householderLift_zero_zero, householderLift_zero_succ,
        householderLift_succ_zero, householderLift_succ_succ]
      have hexp : (fun l : Fin k => r l * (V j l - matVec V r j * r l)) =
          (fun l : Fin k => V j l * r l - matVec V r j * (r l * r l)) :=
        funext (fun l => by poly_ring_r)
      rw [hexp, finSum_sub, finSum_mul_left, hr]
      change 0 * matVec V r j + (matVec V r j - matVec V r j * 1) = 0
      poly_ring_r
  · intro i
    refine Fin.cases ?_ ?_ b
    · -- (i.succ, 0)
      have hne : i.succ ≠ (0 : Fin (k + 1)) := Fin.succ_ne_zero i
      simp only [matMul, transpose, matId, hne, ↓reduceIte]
      rw [finSum_succ]
      simp only [householderLift_zero_zero, householderLift_zero_succ,
        householderLift_succ_zero, householderLift_succ_succ]
      have hexp : (fun l : Fin k => (V i l - matVec V r i * r l) * r l) =
          (fun l : Fin k => V i l * r l - matVec V r i * (r l * r l)) :=
        funext (fun l => by poly_ring_r)
      rw [hexp, finSum_sub, finSum_mul_left, hr]
      change matVec V r i * 0 + (matVec V r i - matVec V r i * 1) = 0
      poly_ring_r
    · -- (i.succ, j.succ)
      intro j
      simp only [matMul, transpose]
      rw [finSum_succ]
      simp only [householderLift_succ_zero, householderLift_succ_succ]
      have hexp : (fun l : Fin k => (V i l - matVec V r i * r l) * (V j l - matVec V r j * r l)) =
          (fun l : Fin k =>
            (V i l * V j l - matVec V r j * (V i l * r l)) +
            ((matVec V r i * matVec V r j) * (r l * r l) - matVec V r i * (V j l * r l))) :=
        funext (fun l => by poly_ring_r)
      rw [hexp, finSum_add, finSum_sub, finSum_sub, finSum_mul_left, finSum_mul_left,
        finSum_mul_left, hr]
      have hij : finSum (fun l : Fin k => V i l * V j l) = matId k i j := by
        rw [← hVVt]; rfl
      rw [hij]
      have hmatId : matId (k + 1) i.succ j.succ = (matId k i j : R) := by
        simp [matId, Fin.succ_inj]
      rw [hmatId]
      change matVec V r i * matVec V r j +
        ((matId k i j - matVec V r j * matVec V r i) +
         (matVec V r i * matVec V r j * 1 - matVec V r i * matVec V r j)) = matId k i j
      poly_ring_r

/-! #### Householder Reflection Lift Factorization (`1 ⊕ H^T` Conjugation to Signed Swap) -/

/-- Householder reflection `I_k - 2 u u^T` along a vector `u : Fin k → R`. -/
def householderReflection {n : Nat} {R : Type} [CommRingOps R] (u : Fin n → R) : Mat n n R :=
  fun i j => (if i = j then 1 else 0) - intCast 2 * u i * u j

/-- Diagonal reflection `diag(-1, 1, ..., 1)` on `Fin (m + 1)`. -/
def diagFirstNeg (m : Nat) {R : Type} [CommRingOps R] : Mat (m + 1) (m + 1) R :=
  Fin.cases
    (Fin.cases (-1) (fun _ => 0))
    (fun i => Fin.cases 0 (fun j => if i = j then 1 else 0))

/-- Direct sum `1 ⊕ H` on `Fin (n + 1)`. -/
def onePlusBlock {n : Nat} {R : Type} [Zero R] [One R] (H : Mat n n R) : Mat (n + 1) (n + 1) R :=
  Fin.cases
    (Fin.cases 1 (fun _ => 0))
    (fun i => Fin.cases 0 (fun j => H i j))

/-- Elementary `2 × 2` signed swap `[[0, 1], [-1, 0]] ⊕ I_m` on `Fin (m + 2)`. -/
def signedSwapLift (m : Nat) {R : Type} [CommRingOps R] : Mat (m + 2) (m + 2) R :=
  Fin.cases
    (Fin.cases 0 (Fin.cases 1 (fun _ => 0)))
    (Fin.cases
      (Fin.cases (-1) (Fin.cases 0 (fun _ => 0)))
      (fun c => Fin.cases 0 (Fin.cases 0 (fun d => if c = d then 1 else 0))))

/-- If `H` is right-orthogonal (`H H^T = I`) with column `0` equal to `u`, then
    `H * diag(-1, 1, ..., 1) * H^T = I - 2 u u^T`. -/
theorem householderReflection_eq_conj_diag {m : Nat} (H : Mat (m + 1) (m + 1) R)
    (hHHt : matMul H (transpose H) = matId (m + 1)) :
    matMul H (matMul (diagFirstNeg m) (transpose H)) =
      householderReflection (fun i => H i 0) := by
  funext i j
  simp only [matMul, transpose, householderReflection]
  rw [finSum_succ]
  have hinner0 : finSum (fun l : Fin (m + 1) => diagFirstNeg m 0 l * H j l) = -H j 0 := by
    rw [finSum_succ]
    simp only [diagFirstNeg, Fin.cases_zero, Fin.cases_succ]
    rw [finSum_eq_zero (fun _ => zero_mul _)]
    poly_ring_r
  have hinners : ∀ p : Fin m,
      finSum (fun l : Fin (m + 1) => diagFirstNeg m p.succ l * H j l) = H j p.succ := by
    intro p
    rw [finSum_succ]
    simp only [diagFirstNeg, Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add]
    rw [finSum_congr (g := fun q : Fin m => if p = q then H j p.succ else 0)
      (fun q => by by_cases hpq : p = q <;> simp [hpq, one_mul, zero_mul])]
    exact finSum_single_right p (H j p.succ)
  rw [hinner0, finSum_congr (fun p => by rw [hinners p])]
  have hrow : H i 0 * H j 0 + finSum (fun p : Fin m => H i p.succ * H j p.succ) =
      (if i = j then (1 : R) else 0) := by
    rw [← finSum_succ (fun l : Fin (m + 1) => H i l * H j l)]
    change (matMul H (transpose H)) i j = matId (m + 1) i j
    rw [hHHt]
  have hid : (if i = j then (1 : R) else 0) - intCast 2 * H i 0 * H j 0 =
      (H i 0 * H j 0 + finSum (fun p : Fin m => H i p.succ * H j p.succ)) -
      intCast 2 * H i 0 * H j 0 := by rw [hrow]
  rw [hid]
  poly_ring_r

/-- General Householder Reflection Lift Theorem (for ALL `m : Nat` and ANY `CommRingOps R`):
    for orthogonal `H : Mat (m + 1) (m + 1) R` (`H^T H = I` and `H H^T = I`) with column `0` equal
    to `u` and `V = H * diag(-1, 1, ..., 1) * H^T = I - 2 u u^T`, conjugating `householderLift V u`
    by `1 ⊕ H^T` yields the single `2 × 2` signed swap `[[0, 1], [-1, 0]] ⊕ I_m`! -/
theorem householder_reflection_lift_factorization {m : Nat}
    (H : Mat (m + 1) (m + 1) R)
    (hHtH : matMul (transpose H) H = matId (m + 1))
    (hHHt : matMul H (transpose H) = matId (m + 1)) :
    let u : Fin (m + 1) → R := fun i => H i 0
    let V : Mat (m + 1) (m + 1) R := matMul H (matMul (diagFirstNeg m) (transpose H))
    matMul (onePlusBlock (transpose H)) (matMul (householderLift V u) (onePlusBlock H)) =
      signedSwapLift m := by
  intro u V
  have hV : V = householderReflection u := householderReflection_eq_conj_diag H hHHt
  have hu_norm : finSum (fun l : Fin (m + 1) => u l * u l) = 1 := by
    change (matMul (transpose H) H) 0 0 = 1
    rw [hHtH]; rfl
  have hVu : ∀ i : Fin (m + 1), matVec V u i = -u i := by
    intro i
    rw [hV]
    unfold matVec householderReflection
    have hexp : (fun l : Fin (m + 1) =>
        ((if i = l then (1 : R) else 0) - intCast 2 * u i * u l) * u l) =
        (fun l : Fin (m + 1) =>
          (if i = l then u i else 0) - (intCast 2 * u i) * (u l * u l)) := by
      funext l
      by_cases hil : i = l
      · subst hil; simp only [↓reduceIte]; poly_ring_r
      · simp only [hil, ↓reduceIte]; poly_ring_r
    rw [hexp, finSum_sub, finSum_single_right, finSum_mul_left, hu_norm]
    poly_ring_r
  have hHtu : ∀ b : Fin (m + 1), finSum (fun i : Fin (m + 1) => H i b * u i) =
      (if b = 0 then 1 else 0) := by
    intro b
    change (matMul (transpose H) H) b 0 = matId (m + 1) b 0
    rw [hHtH]
  -- Evaluate `UH := householderLift V u * onePlusBlock H` first:
  let UH := matMul (householderLift V u) (onePlusBlock H)
  have hUH_00 : UH 0 0 = 0 := by
    dsimp only [UH, matMul]
    rw [finSum_succ]
    simp only [householderLift_zero_zero, onePlusBlock, Fin.cases_zero, Fin.cases_succ]
    rw [zero_mul, zero_add]
    exact finSum_eq_zero (fun _ => mul_zero _)
  have hUH_0s : ∀ b : Fin (m + 1), UH 0 b.succ = (if b = 0 then 1 else 0) := by
    intro b
    dsimp only [UH, matMul]
    rw [finSum_succ]
    simp only [householderLift_zero_zero, householderLift_zero_succ, onePlusBlock,
      Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add]
    rw [finSum_congr (fun j => mul_comm (u j) (H j b))]
    exact hHtu b
  have hUH_s0 : ∀ i : Fin (m + 1), UH i.succ 0 = -u i := by
    intro i
    dsimp only [UH, matMul]
    rw [finSum_succ]
    simp only [householderLift_succ_zero, onePlusBlock, Fin.cases_zero, Fin.cases_succ, hVu i]
    rw [finSum_eq_zero (fun _ => mul_zero _)]
    poly_ring_r
  have hUH_ss : ∀ i b : Fin (m + 1),
      UH i.succ b.succ = H i b - u i * (if b = 0 then 1 else 0) := by
    intro i b
    dsimp only [UH, matMul]
    rw [finSum_succ]
    simp only [householderLift_succ_zero, householderLift_succ_succ, onePlusBlock,
      Fin.cases_zero, Fin.cases_succ, mul_zero, zero_add, hVu i]
    rw [hV]
    have hexp : (fun j : Fin (m + 1) =>
        (householderReflection u i j - -u i * u j) * H j b) =
        (fun j : Fin (m + 1) =>
          (if i = j then H i b else 0) - u i * (H j b * u j)) := by
      funext j
      unfold householderReflection
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]; poly_ring_r
      · simp only [hij, ↓reduceIte]; poly_ring_r
    rw [hexp, finSum_sub, finSum_single_right, finSum_mul_left, hHtu b]
  -- Now multiply on the left by `onePlusBlock (transpose H)`:
  change matMul (onePlusBlock (transpose H)) UH = signedSwapLift m
  funext rIdx cIdx
  refine Fin.cases ?_ ?_ rIdx
  · refine Fin.cases ?_ ?_ cIdx
    · -- (0, 0)
      simp only [matMul]
      rw [finSum_succ]
      simp only [onePlusBlock, Fin.cases_zero, Fin.cases_succ, signedSwapLift]
      rw [hUH_00, mul_zero, zero_add, finSum_eq_zero (fun _ => zero_mul _)]
    · intro b
      simp only [matMul]
      rw [finSum_succ]
      simp only [onePlusBlock, Fin.cases_zero, Fin.cases_succ, one_mul]
      rw [hUH_0s b, finSum_eq_zero (fun _ => zero_mul _), add_zero]
      refine Fin.cases ?_ ?_ b
      · rfl
      · intro b'; rfl
  · intro a
    refine Fin.cases ?_ ?_ cIdx
    · -- (a.succ, 0)
      simp only [matMul]
      rw [finSum_succ]
      simp only [onePlusBlock, transpose, Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add]
      rw [finSum_congr (fun i => by rw [hUH_s0 i])]
      have hexp : (fun i : Fin (m + 1) => H i a * -u i) =
          (fun i : Fin (m + 1) => -(H i a * u i)) := funext (fun i => mul_neg _ _)
      rw [hexp, finSum_neg, hHtu a]
      refine Fin.cases ?_ ?_ a
      · rfl
      · intro a'
        simp only [Fin.succ_ne_zero a', ↓reduceIte, signedSwapLift, Fin.cases_succ, Fin.cases_zero]
        exact neg_zero
    · -- (a.succ, b.succ)
      intro b
      simp only [matMul]
      rw [finSum_succ]
      simp only [onePlusBlock, transpose, Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add]
      rw [finSum_congr (fun i => by rw [hUH_ss i b])]
      have hexp : (fun i : Fin (m + 1) => H i a * (H i b - u i * (if b = 0 then 1 else 0))) =
          (fun i : Fin (m + 1) => H i a * H i b - (H i a * u i) * (if b = 0 then 1 else 0)) :=
        funext (fun i => by poly_ring_r)
      rw [hexp, finSum_sub, finSum_mul_right, hHtu a]
      have hab : finSum (fun i : Fin (m + 1) => H i a * H i b) = (if a = b then 1 else 0) := by
        change (matMul (transpose H) H) a b = matId (m + 1) a b
        rw [hHtH]
      rw [hab]
      refine Fin.cases ?_ ?_ a
      · refine Fin.cases ?_ ?_ b
        · simp only [↓reduceIte, signedSwapLift, Fin.cases_zero, Fin.cases_succ]; poly_ring_r
        · intro b'
          simp only [Fin.succ_ne_zero b', (Fin.succ_ne_zero b').symm, ↓reduceIte,
            signedSwapLift, Fin.cases_zero, Fin.cases_succ]
          poly_ring_r
      · intro a'
        refine Fin.cases ?_ ?_ b
        · simp only [Fin.succ_ne_zero a', ↓reduceIte,
            signedSwapLift, Fin.cases_zero, Fin.cases_succ]
          poly_ring_r
        · intro b'
          simp only [Fin.succ_ne_zero a', Fin.succ_ne_zero b', Fin.succ_inj, ↓reduceIte,
            signedSwapLift, Fin.cases_succ]
          by_cases hab' : a' = b' <;> simp [hab'] <;> poly_ring_r

/-- Exact `17 × 17` (`k = 16 = 15 + 1`) Householder reflection lift factorization:
    for ANY orthogonal `16 × 16` transform `H` (such as `H_2^{⊗ 4}`, two layers of 32 two-level
    Hadamard butterflies total), both `V_16 = H * diag(-1, 1, ..., 1) * H^T` and its `17 × 17`
    wire-lift `householderLift V_16 u` use the exact same two `H` / `H^T` layers surrounding a
    single `2 × 2` signed swap `[[0, 1], [-1, 0]] ⊕ I_{15}`! -/
theorem householder_17_32gates_factorization
    (H : Mat 16 16 R)
    (hHtH : matMul (transpose H) H = matId 16)
    (hHHt : matMul H (transpose H) = matId 16) :
    let u : Fin 16 → R := fun i => H i 0
    let V : Mat 16 16 R := matMul H (matMul (diagFirstNeg 15) (transpose H))
    matMul (onePlusBlock (transpose H)) (matMul (householderLift V u) (onePlusBlock H)) =
      signedSwapLift 15 :=
  householder_reflection_lift_factorization (m := 15) H hHtH hHHt

end HouseholderOrthogonal

/-! ### Section 2: Archimedean Polynomial Kills, Lie-Tangent Variation, & Diophantine Octagon -/

/-- Fourth-moment bipartite motif polynomial `M_4(U) = sum_{i,j} U_{i,j}^4`. -/
def motifM4 {m : Nat} {R : Type} [CommRingOps R] (U : Mat m m R) : R :=
  finSum (fun i : Fin m => finSum (fun j : Fin m => (U i j * U i j) * (U i j * U i j)))

/-- Fourth-moment participation deficit `m - M_4(U)`. -/
def deficitM4 {m : Nat} {R : Type} [CommRingOps R] (U : Mat m m R) : R :=
  natCast m - motifM4 U

/-- Direct sum `A ⊕ B` of two square matrices. -/
def matDirectSum {d e : Nat} {R : Type} [Zero R] (A : Mat d d R) (B : Mat e e R) :
    Mat (d + e) (d + e) R :=
  blockMat A (matZero d e) (matZero e d) B

/-- Signed permutation matrix in the hyperoctahedral group `B_m`:
    `(signedPermMat P s)_{i, j} = s_j` if `P(j) = i`, else `0`. -/
def signedPermMat {m : Nat} {R : Type} [CommRingOps R] (P : Perm m) (s : Fin m → R) : Mat m m R :=
  fun i j => if P.toFun j = i then s j else 0

section MotifAlgebra

variable {R : Type} [CommRingOps R]

/-- Direct-sum additivity of `motifM4`: `M_4(A ⊕ B) = M_4(A) + M_4(B)`. -/
theorem motifM4_blockDiag {d e : Nat} (A : Mat d d R) (B : Mat e e R) :
    motifM4 (matDirectSum A B) = motifM4 A + motifM4 B := by
  change finSum (fun i : Fin (d + e) => finSum (fun j : Fin (d + e) =>
      (matDirectSum A B i j * matDirectSum A B i j) * (matDirectSum A B i j * matDirectSum A B i j))) =
    motifM4 A + motifM4 B
  rw [finSum_split]
  have hleft : finSum (fun i : Fin d => finSum (fun j : Fin (d + e) =>
      (matDirectSum A B (Fin.castAdd e i) j * matDirectSum A B (Fin.castAdd e i) j) *
      (matDirectSum A B (Fin.castAdd e i) j * matDirectSum A B (Fin.castAdd e i) j))) = motifM4 A := by
    unfold motifM4
    apply finSum_congr; intro i
    rw [finSum_split]
    have h11 : ∀ j : Fin d, matDirectSum A B (Fin.castAdd e i) (Fin.castAdd e j) = A i j := by
      intro j
      simp only [matDirectSum, blockMat, Fin.val_castAdd, i.isLt, j.isLt, ↓reduceDIte]
    have h12 : ∀ j : Fin e, matDirectSum A B (Fin.castAdd e i) (Fin.natAdd d j) = 0 := by
      intro j
      have hnj : ¬ (Fin.natAdd d j).val < d := by simp [Fin.natAdd]
      simp only [matDirectSum, blockMat, Fin.val_castAdd, i.isLt, hnj, ↓reduceDIte, matZero]
    have hz : finSum (fun j : Fin e =>
        (matDirectSum A B (Fin.castAdd e i) (Fin.natAdd d j) *
         matDirectSum A B (Fin.castAdd e i) (Fin.natAdd d j)) *
        (matDirectSum A B (Fin.castAdd e i) (Fin.natAdd d j) *
         matDirectSum A B (Fin.castAdd e i) (Fin.natAdd d j))) = 0 :=
      finSum_eq_zero (fun j => by rw [h12 j]; poly_ring_r)
    rw [hz, add_zero]
    exact finSum_congr (fun j => by rw [h11 j])
  have hright : finSum (fun i : Fin e => finSum (fun j : Fin (d + e) =>
      (matDirectSum A B (Fin.natAdd d i) j * matDirectSum A B (Fin.natAdd d i) j) *
      (matDirectSum A B (Fin.natAdd d i) j * matDirectSum A B (Fin.natAdd d i) j))) = motifM4 B := by
    unfold motifM4
    apply finSum_congr; intro i
    rw [finSum_split]
    have hni : ¬ (Fin.natAdd d i).val < d := by simp [Fin.natAdd]
    have h21 : ∀ j : Fin d, matDirectSum A B (Fin.natAdd d i) (Fin.castAdd e j) = 0 := by
      intro j
      simp only [matDirectSum, blockMat, hni, Fin.val_castAdd, j.isLt, ↓reduceDIte, matZero]
    have h22 : ∀ j : Fin e, matDirectSum A B (Fin.natAdd d i) (Fin.natAdd d j) = B i j := by
      intro j
      have hnj : ¬ (Fin.natAdd d j).val < d := by simp [Fin.natAdd]
      simp only [matDirectSum, blockMat, hni, hnj, ↓reduceDIte]
      congr 1 <;> (ext; simp [Fin.natAdd])
    have hz : finSum (fun j : Fin d =>
        (matDirectSum A B (Fin.natAdd d i) (Fin.castAdd e j) *
         matDirectSum A B (Fin.natAdd d i) (Fin.castAdd e j)) *
        (matDirectSum A B (Fin.natAdd d i) (Fin.castAdd e j) *
         matDirectSum A B (Fin.natAdd d i) (Fin.castAdd e j))) = 0 :=
      finSum_eq_zero (fun j => by rw [h21 j]; poly_ring_r)
    rw [hz, zero_add]
    exact finSum_congr (fun j => by rw [h22 j])
  rw [hleft, hright]

/-- Direct-sum additivity of `deficitM4`: `deficitM4(A ⊕ B) = deficitM4(A) + deficitM4(B)`. -/
theorem deficitM4_blockDiag {d e : Nat} (A : Mat d d R) (B : Mat e e R) :
    deficitM4 (matDirectSum A B) = deficitM4 A + deficitM4 B := by
  unfold deficitM4
  rw [natCast_add, motifM4_blockDiag]
  poly_ring_r

/-- Left `B_m` invariance of `motifM4`: multiplying on the left by any signed permutation
    preserves `motifM4` identically. -/
theorem motifM4_signedPerm_left {m : Nat} (P : Perm m) (s : Fin m → R)
    (hs : ∀ k : Fin m, s k * s k = 1) (U : Mat m m R) :
    motifM4 (matMul (signedPermMat P s) U) = motifM4 U := by
  have hentry : ∀ i j : Fin m,
      matMul (signedPermMat P s) U i j = s (P.invFun i) * U (P.invFun i) j := by
    intro i j
    simp only [matMul, signedPermMat]
    have hcongr : (fun l : Fin m => (if P.toFun l = i then s l else 0) * U l j) =
        (fun l : Fin m => if l = P.invFun i then s (P.invFun i) * U (P.invFun i) j else 0) := by
      funext l
      by_cases h : P.toFun l = i
      · have h' : l = P.invFun i := (P.toFun_eq_iff l i).mp h
        subst h'
        simp only [P.right_inv, ↓reduceIte]
      · have h' : l ≠ P.invFun i := fun heq => h ((P.toFun_eq_iff l i).mpr heq)
        simp only [h, h', ↓reduceIte, zero_mul]
    rw [hcongr, finSum_single]
  unfold motifM4
  have hrow : (fun i : Fin m => finSum (fun j : Fin m =>
      let x := matMul (signedPermMat P s) U i j; (x * x) * (x * x))) =
      (fun i : Fin m => finSum (fun j : Fin m =>
        let y := U (P.invFun i) j; (y * y) * (y * y))) := by
    funext i
    apply finSum_congr; intro j
    dsimp only
    rw [hentry i j]
    have hsi : s (P.invFun i) * s (P.invFun i) = 1 := hs (P.invFun i)
    calc ((s (P.invFun i) * U (P.invFun i) j) * (s (P.invFun i) * U (P.invFun i) j)) *
           ((s (P.invFun i) * U (P.invFun i) j) * (s (P.invFun i) * U (P.invFun i) j))
        = ((s (P.invFun i) * s (P.invFun i)) * (s (P.invFun i) * s (P.invFun i))) *
           ((U (P.invFun i) j * U (P.invFun i) j) * (U (P.invFun i) j * U (P.invFun i) j)) := by
          poly_ring_r
      _ = (U (P.invFun i) j * U (P.invFun i) j) * (U (P.invFun i) j * U (P.invFun i) j) := by
          rw [hsi]; poly_ring_r
  rw [finSum_congr (fun i => congrFun hrow i)]
  exact finSum_perm P.symm (fun k => finSum (fun j => (U k j * U k j) * (U k j * U k j)))

/-- Right `B_m` invariance of `motifM4`: multiplying on the right by any signed permutation
    preserves `motifM4` identically. -/
theorem motifM4_signedPerm_right {m : Nat} (P : Perm m) (s : Fin m → R)
    (hs : ∀ k : Fin m, s k * s k = 1) (U : Mat m m R) :
    motifM4 (matMul U (signedPermMat P s)) = motifM4 U := by
  have hentry : ∀ i j : Fin m,
      matMul U (signedPermMat P s) i j = U i (P.toFun j) * s j := by
    intro i j
    simp only [matMul, signedPermMat]
    have hcongr : (fun l : Fin m => U i l * (if P.toFun j = l then s j else 0)) =
        (fun l : Fin m => if P.toFun j = l then U i (P.toFun j) * s j else 0) := by
      funext l
      by_cases h : P.toFun j = l
      · subst h; simp only [↓reduceIte]
      · simp only [h, ↓reduceIte, mul_zero]
    rw [hcongr, finSum_single_right]
  unfold motifM4
  apply finSum_congr; intro i
  have hcol : (fun j : Fin m =>
      let x := matMul U (signedPermMat P s) i j; (x * x) * (x * x)) =
      (fun j : Fin m =>
        let y := U i (P.toFun j); (y * y) * (y * y)) := by
    funext j
    dsimp only
    rw [hentry i j]
    have hsj : s j * s j = 1 := hs j
    calc ((U i (P.toFun j) * s j) * (U i (P.toFun j) * s j)) *
           ((U i (P.toFun j) * s j) * (U i (P.toFun j) * s j))
        = ((U i (P.toFun j) * U i (P.toFun j)) * (U i (P.toFun j) * U i (P.toFun j))) *
           ((s j * s j) * (s j * s j)) := by poly_ring_r
      _ = (U i (P.toFun j) * U i (P.toFun j)) * (U i (P.toFun j) * U i (P.toFun j)) := by
          rw [hsj]; poly_ring_r
  rw [finSum_congr (fun j => congrFun hcol j)]
  exact finSum_perm P (fun l => (U i l * U i l) * (U i l * U i l))

/-- Every signed permutation `M ∈ B_m` has `motifM4 M = m` and `deficitM4 M = 0`. -/
theorem deficitM4_signedPerm_eq_zero {m : Nat} (P : Perm m) (s : Fin m → R)
    (hs : ∀ k : Fin m, s k * s k = 1) :
    deficitM4 (signedPermMat P s) = 0 := by
  have hid : signedPermMat P s = matMul (signedPermMat P s) (matId m) :=
    (matMul_id_right _).symm
  unfold deficitM4
  rw [hid, motifM4_signedPerm_left P s hs (matId m)]
  have hm4_id : motifM4 (matId m : Mat m m R) = natCast m := by
    unfold motifM4 matId
    have hrow : ∀ i : Fin m, finSum (fun j : Fin m =>
        ((if i = j then (1 : R) else 0) * (if i = j then 1 else 0)) *
        ((if i = j then 1 else 0) * (if i = j then 1 else 0))) = 1 := by
      intro i
      rw [finSum_congr (g := fun j : Fin m => if i = j then (1 : R) else 0)
        (fun j => by by_cases hij : i = j <;> simp [hij] <;> poly_ring_r)]
      exact finSum_single_right i 1
    rw [finSum_congr hrow, finSum_one]
  rw [hm4_id, sub_self]

/-! #### Lie-Tangent Bulk First-Variation Identity -/

/-- Two-plane circle curve `r(c, s) = c * e_p + s * e_q` in `Fin k → R`. -/
def tangentVec {k : Nat} (p q : Fin k) (c s : R) : Fin k → R :=
  fun l => (if l = p then c else 0) + (if l = q then s else 0)

/-- Swap column `0` and column `p.succ` of a `(k + 1) × (k + 1)` matrix. -/
def swapCol0 {k : Nat} {α : Type} (p : Fin k) (M : Mat (k + 1) (k + 1) α) :
    Mat (k + 1) (k + 1) α :=
  fun a b => M a (if b = 0 then p.succ else if b = p.succ then 0 else b)

/-- Transposition permutation `0 ↔ p.succ` on `Fin (k + 1)`. -/
def swapCol0Perm {k : Nat} (p : Fin k) : Perm (k + 1) where
  toFun := fun b => if b = 0 then p.succ else if b = p.succ then 0 else b
  invFun := fun b => if b = 0 then p.succ else if b = p.succ then 0 else b
  left_inv := fun b => by
    by_cases hb0 : b = 0
    · subst hb0; simp [Fin.succ_ne_zero p]
    · by_cases hbp : b = p.succ
      · subst hbp; simp [Fin.succ_ne_zero p]
      · simp [hb0, hbp]
  right_inv := fun b => by
    by_cases hb0 : b = 0
    · subst hb0; simp [Fin.succ_ne_zero p]
    · by_cases hbp : b = p.succ
      · subst hbp; simp [Fin.succ_ne_zero p]
      · simp [hb0, hbp]

/-- Swapping column `0` and column `p.succ` preserves `motifM4` identically. -/
theorem motifM4_swapCol0 {k : Nat} (p : Fin k) (M : Mat (k + 1) (k + 1) R) :
    motifM4 (swapCol0 p M) = motifM4 M := by
  unfold motifM4 swapCol0
  apply finSum_congr; intro a
  exact finSum_perm (swapCol0Perm p)
    (fun b => (M a b * M a b) * (M a b * M a b))

private theorem matVec_tangentVec {k : Nat} (V : Mat k k R) (p q : Fin k) (c s : R) (i : Fin k) :
    matVec V (tangentVec p q c s) i = c * V i p + s * V i q := by
  unfold matVec tangentVec
  have hexp : (fun l : Fin k => V i l * ((if l = p then c else 0) + (if l = q then s else 0))) =
      (fun l : Fin k => (if l = p then c * V i p else 0) + (if l = q then s * V i q else 0)) := by
    funext l
    by_cases hlp : l = p <;> by_cases hlq : l = q
    · subst hlp; subst hlq; simp only [↓reduceIte]; poly_ring_r
    · subst hlp; simp only [hlq, ↓reduceIte]; poly_ring_r
    · subst hlq; simp only [hlp, ↓reduceIte]; poly_ring_r
    · simp only [hlp, hlq, ↓reduceIte]; poly_ring_r
  rw [hexp, finSum_add, finSum_single, finSum_single]

/-- Formal Lie-Tangent Bulk First-Variation Identity (over ANY `CommRingOps R`):
    Along the algebraic circle `r = c • e_p + s • e_q` (`p ≠ q`, `c^2 + s^2 = 1`), after swapping
    column `0` and column `p.succ` of `householderLift V r`:
    1. Corner `(0, 0)` equals `c`, with `(U' 0 0)^4 = 1 + (s * s) * (s * s - 2)`;
    2. Every top-border entry `(0, j.succ)` equals `s * (if j = q then 1 else 0)`, and every
       left-border entry `(i.succ, 0)` equals `s * (s * V i p - c * V i q)`, so EVERY border
       entry's square and fourth power is a multiple of `s * s` (ZERO linear term in `s`!);
    3. Every bulk entry `(i.succ, j.succ)` equals
       `V i j + s * c * (if j = p then V i q else if j = q then -V i p else 0)`
       `+ (c - 1) * (if j = p then V i p - s * V i q else 0)`
       `+ (s * s) * (if j = q then -V i q else 0)`,
       exhibiting the exact `so(k)` tangent generator `V * (E_{q,p} - E_{p,q})` at first order in `s`! -/
theorem lie_tangent_bulk_first_variation {k : Nat} (V : Mat k k R)
    (p q : Fin k) (hpq : p ≠ q) (c s : R) (hcs : c * c + s * s = 1) :
    let U' := swapCol0 p (householderLift V (tangentVec p q c s))
    (U' 0 0 = c ∧ (U' 0 0 * U' 0 0) * (U' 0 0 * U' 0 0) = 1 + (s * s) * (s * s - intCast 2)) ∧
    (∀ j : Fin k,
      U' 0 j.succ = s * (if j = q then 1 else 0) ∧
      ∃ t2 t4 : R,
        U' 0 j.succ * U' 0 j.succ = (s * s) * t2 ∧
        (U' 0 j.succ * U' 0 j.succ) * (U' 0 j.succ * U' 0 j.succ) = (s * s) * t4) ∧
    (∀ i : Fin k,
      U' i.succ 0 = s * (s * V i p - c * V i q) ∧
      ∃ w2 w4 : R,
        U' i.succ 0 * U' i.succ 0 = (s * s) * w2 ∧
        (U' i.succ 0 * U' i.succ 0) * (U' i.succ 0 * U' i.succ 0) = (s * s) * w4) ∧
    (∀ i j : Fin k,
      U' i.succ j.succ =
        V i j +
        s * c * (if j = p then V i q else if j = q then -V i p else 0) +
        (c - 1) * (if j = p then V i p - s * V i q else 0) +
        (s * s) * (if j = q then -V i q else 0)) := by
  intro U'
  have h1mc2 : 1 - c * c = s * s := by
    calc 1 - c * c = (c * c + s * s) - c * c := by rw [hcs]
      _ = s * s := by poly_ring_r
  have hU00 : U' 0 0 = c := by
    dsimp only [U', swapCol0]
    simp only [↓reduceIte, householderLift_zero_succ, tangentVec, hpq, add_zero]
  refine ⟨⟨hU00, ?_⟩, ?_, ?_, ?_⟩
  · rw [hU00]
    calc (c * c) * (c * c)
        = (1 - (1 - c * c)) * (1 - (1 - c * c)) := by poly_ring_r
      _ = (1 - s * s) * (1 - s * s) := by rw [h1mc2]
      _ = 1 + (s * s) * (s * s - intCast 2) := by poly_ring_r
  · intro j
    have htop : U' 0 j.succ = s * (if j = q then 1 else 0) := by
      dsimp only [U', swapCol0]
      simp only [Fin.succ_ne_zero j, Fin.succ_inj, ↓reduceIte]
      by_cases hjp : j = p
      · subst hjp
        simp only [↓reduceIte, hpq, householderLift_zero_zero, mul_zero]
      · simp only [hjp, ↓reduceIte, householderLift_zero_succ, tangentVec, zero_add]
        by_cases hjq : j = q <;> simp [hjq] <;> poly_ring_r
    refine ⟨htop, ?_⟩
    let b := if j = q then (1 : R) else 0
    exact ⟨b * b, (s * s) * (b * b * (b * b)),
      by rw [htop]; dsimp only [b]; poly_ring_r,
      by rw [htop]; dsimp only [b]; poly_ring_r⟩
  · intro i
    have hleft : U' i.succ 0 = s * (s * V i p - c * V i q) := by
      dsimp only [U', swapCol0]
      simp only [↓reduceIte, householderLift_succ_succ, matVec_tangentVec, tangentVec, hpq, add_zero]
      calc V i p - (c * V i p + s * V i q) * c
          = (1 - c * c) * V i p - s * c * V i q := by poly_ring_r
        _ = (s * s) * V i p - s * c * V i q := by rw [h1mc2]
        _ = s * (s * V i p - c * V i q) := by poly_ring_r
    refine ⟨hleft, ?_⟩
    let w := s * V i p - c * V i q
    exact ⟨w * w, (s * s) * (w * w * (w * w)),
      by rw [hleft]; dsimp only [w]; poly_ring_r,
      by rw [hleft]; dsimp only [w]; poly_ring_r⟩
  · intro i j
    dsimp only [U', swapCol0]
    simp only [Fin.succ_ne_zero j, Fin.succ_inj, ↓reduceIte]
    by_cases hjp : j = p
    · subst j
      simp only [↓reduceIte, householderLift_succ_zero, matVec_tangentVec, hpq]
      poly_ring_r
    · simp only [hjp, ↓reduceIte, householderLift_succ_succ, matVec_tangentVec, tangentVec, zero_add]
      by_cases hjq : j = q
      · subst j; simp only [↓reduceIte]; poly_ring_r
      · simp only [hjq, ↓reduceIte]; poly_ring_r

end MotifAlgebra

/-! #### Certified Explicit Archimedean Kills (`m = 3 -> 2` Rational & `17 -> 16` Dyadic Householder) -/

/-- Exact scaled `2 × 2` integer representative of `V_2 = (1/5)[[4, -3], [3, 4]]` at common scale
    `S = 3125 = 5^5` (`V_scaled = 625 * [[4, -3], [3, 4]]`). -/
def vRatKill2Scaled : Mat 2 2 Int :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => 2500
    | 0, 1 => -1875
    | 1, 0 => 1875
    | _, _ => 2500

/-- Exact scaled `3 × 3` integer representative of `U_3 = householderLift V_2 r` for
    `r = (1/25)[24, -7]` at common scale `S = 3125 = 5^5`. -/
def uRatKill3Scaled : Mat 3 3 Int :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => 0
    | 0, 1 => 3000
    | 0, 2 => -875
    | 1, 0 => 2925
    | 1, 1 => -308
    | 1, 2 => -1056
    | 2, 0 => 1100
    | 2, 1 => 819
    | _, _ => 2808

/-- Cleared-denominator fourth-moment deficit `m * S^4 - motifM4 M_scaled` over `Int`. -/
def scaledDeficitM4 {m : Nat} (S : Int) (M : Mat m m Int) : Int :=
  (m : Int) * ((S * S) * (S * S)) - motifM4 M

/-- Certified Rational `m = 3 -> 2` Kill (`V = (1/5)[[4, -3], [3, 4]]`, `r = (1/25)[24, -7]`,
    cleared at `S = 3125 = 5^5`):
    1. `V_scaled^T V_scaled = S^2 * I_2` and `U_scaled^T U_scaled = S^2 * I_3` (exact orthogonality);
    2. `S * U_{i+1, j+1} + U_{i+1, 0} * U_{0, j+1} = S * V_{i, j}` (exact wire-0 contraction);
    3. `scaledDeficitM4 S U_scaled < scaledDeficitM4 S V_scaled` strictly
       `65979766046016 < 87890625000000`), refuting monotonicity of `deficitM4`! -/
theorem motifM4_rational_kill_m3_to_2 :
    let S : Int := 3125
    matMul (transpose vRatKill2Scaled) vRatKill2Scaled = matScale (S * S) (matId 2) ∧
    matMul (transpose uRatKill3Scaled) uRatKill3Scaled = matScale (S * S) (matId 3) ∧
    (∀ i j : Fin 2,
      S * uRatKill3Scaled i.succ j.succ + uRatKill3Scaled i.succ 0 * uRatKill3Scaled 0 j.succ =
        S * vRatKill2Scaled i j) ∧
    scaledDeficitM4 S uRatKill3Scaled < scaledDeficitM4 S vRatKill2Scaled := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext i j; revert i j; decide
  · funext i j; revert i j; decide
  · decide
  · decide

/-- Polymorphic corollary over ANY `LinearOrderedCommRing R` in which `5` is invertible (such as
    `Q` or `R`): `V = (1/5)[[4, -3], [3, 4]]` and `r = (1/25)[24, -7]` satisfy
    `deficitM4 (householderLift V r) < deficitM4 V` directly via `householderLift`! -/
theorem motifM4_rational_kill_m3_to_2_ordered {R : Type} [LinearOrderedCommRing R]
    (inv5 : R) (hinv5 : intCast 5 * inv5 = 1) :
    let V : Mat 2 2 R :=
      Fin.cases
        (Fin.cases (inv5 * intCast 4) (Fin.cases (inv5 * intCast (-3)) (fun x => Fin.elim0 x)))
        (Fin.cases
          (Fin.cases (inv5 * intCast 3) (Fin.cases (inv5 * intCast 4) (fun x => Fin.elim0 x)))
          (fun x => Fin.elim0 x))
    let r : Fin 2 → R :=
      Fin.cases ((inv5 * inv5) * intCast 24)
        (Fin.cases ((inv5 * inv5) * intCast (-7)) (fun x => Fin.elim0 x))
    matMul (transpose V) V = matId 2 ∧
    finSum (fun l : Fin 2 => r l * r l) = 1 ∧
    deficitM4 (householderLift V r) < deficitM4 V := by
  intro V r
  have h25 : intCast 25 * (inv5 * inv5) = 1 := by
    calc intCast 25 * (inv5 * inv5)
        = (intCast 5 * inv5) * (intCast 5 * inv5) := by
          rw [show (25 : Int) = 5 * 5 from rfl, intCast_mul]; poly_ring_r
      _ = 1 := by rw [hinv5]; poly_ring_r
  have hlast1 : (Fin.last 1 : Fin 2) = (0 : Fin 1).succ := rfl
  have hcs0 : ((0 : Fin 1).castSucc : Fin 2) = 0 := rfl
  refine ⟨?_, ?_, ?_⟩
  · funext i j
    refine Fin.cases ?_ (fun i' => Fin.cases ?_ (fun x => Fin.elim0 x) i') i <;>
      refine Fin.cases ?_ (fun j' => Fin.cases ?_ (fun x => Fin.elim0 x) j') j <;>
      simp only [matMul, transpose, matId, finSum, Fin.last_zero, hlast1, hcs0,
        V, Fin.cases_zero, Fin.cases_succ, eq_self, ↓reduceIte]
    · calc (0 + inv5 * intCast 4 * (inv5 * intCast 4)) +
            inv5 * intCast 3 * (inv5 * intCast 3)
          = intCast 25 * (inv5 * inv5) := by poly_ring_r
        _ = 1 := h25
    · have h01 : ((0 : Fin 2) = (0 : Fin 1).succ) ↔ False := by decide
      simp only [h01, ↓reduceIte]
      poly_ring_r
    · have h10 : (((0 : Fin 1).succ : Fin 2) = 0) ↔ False := by decide
      simp only [h10, ↓reduceIte]
      poly_ring_r
    · calc (0 + inv5 * intCast (-3) * (inv5 * intCast (-3))) +
            inv5 * intCast 4 * (inv5 * intCast 4)
          = intCast 25 * (inv5 * inv5) := by poly_ring_r
        _ = 1 := h25
  · simp only [finSum, Fin.last_zero, hlast1, hcs0, r, Fin.cases_zero, Fin.cases_succ]
    calc (0 + (inv5 * inv5 * intCast 24) * (inv5 * inv5 * intCast 24)) +
          (inv5 * inv5 * intCast (-7)) * (inv5 * inv5 * intCast (-7))
        = (intCast 25 * (inv5 * inv5)) * (intCast 25 * (inv5 * inv5)) := by poly_ring_r
      _ = 1 := by rw [h25]; poly_ring_r
  · -- Clear S^4 = 3125^4 > 0 to match the exact integer difference!
    let S : R := intCast 3125
    have h2_pos : (0 : R) < intCast 2 := by
      rw [show (intCast 2 : R) = 1 + 1 by poly_ring_r]
      exact LinearOrderedCommRing.add_pos LinearOrderedCommRing.zero_lt_one
        LinearOrderedCommRing.zero_lt_one
    have h4_pos : (0 : R) < intCast 4 := by
      rw [show (intCast 4 : R) = intCast 2 * intCast 2 by poly_ring_r]
      exact LinearOrderedCommRing.mul_pos h2_pos h2_pos
    have h16_pos : (0 : R) < intCast 16 := by
      rw [show (intCast 16 : R) = intCast 4 * intCast 4 by poly_ring_r]
      exact LinearOrderedCommRing.mul_pos h4_pos h4_pos
    have hS_pos : (0 : R) < S := by
      have h55 : intCast 3125 = (intCast 55 : R) * intCast 55 +
          (intCast 6 * intCast 6 + (intCast 8 * intCast 8)) := by
        repeat rw [← intCast_mul]
        repeat rw [← intCast_add]
        rfl
      have h8_pos : (0 : R) < intCast 8 := by
        rw [show (intCast 8 : R) = intCast 2 * intCast 4 by poly_ring_r]
        exact LinearOrderedCommRing.mul_pos h2_pos h4_pos
      rw [show S = intCast 3125 from rfl, h55]
      exact LinearOrderedCommRing.add_pos_of_nonneg_of_pos
        (LinearOrderedCommRing.mul_self_nonneg _)
        (LinearOrderedCommRing.add_pos_of_nonneg_of_pos
          (LinearOrderedCommRing.mul_self_nonneg _)
          (LinearOrderedCommRing.mul_pos h8_pos h8_pos))
    have hS2_pos : (0 : R) < S * S := LinearOrderedCommRing.mul_pos hS_pos hS_pos
    have hS4_pos : (0 : R) < (S * S) * (S * S) := LinearOrderedCommRing.mul_pos hS2_pos hS2_pos
    have hscale1 : ∀ z : Int, intCast 3125 * (inv5 * intCast z) = intCast (625 * z) := by
      intro z
      calc intCast 3125 * (inv5 * intCast z)
          = (intCast 5 * inv5) * (intCast 625 * intCast z) := by poly_ring_r
        _ = 1 * (intCast 625 * intCast z) := by rw [hinv5]
        _ = intCast 625 * intCast z := one_mul _
        _ = intCast (625 * z) := (intCast_mul 625 z).symm
    have hscale2 : ∀ z : Int, intCast 3125 * ((inv5 * inv5) * intCast z) = intCast (125 * z) := by
      intro z
      calc intCast 3125 * ((inv5 * inv5) * intCast z)
          = (intCast 5 * inv5) * (intCast 5 * inv5) * (intCast 125 * intCast z) := by poly_ring_r
        _ = (1 * 1) * (intCast 125 * intCast z) := by rw [hinv5]
        _ = intCast 125 * intCast z := by poly_ring_r
        _ = intCast (125 * z) := (intCast_mul 125 z).symm
    have hscale3 : ∀ z : Int,
        intCast 3125 * ((inv5 * inv5 * inv5) * intCast z) = intCast (25 * z) := by
      intro z
      calc intCast 3125 * ((inv5 * inv5 * inv5) * intCast z)
          = (intCast 5 * inv5) * (intCast 5 * inv5) * (intCast 5 * inv5) *
            (intCast 25 * intCast z) := by poly_ring_r
        _ = (1 * 1 * 1) * (intCast 25 * intCast z) := by rw [hinv5]
        _ = intCast 25 * intCast z := by poly_ring_r
        _ = intCast (25 * z) := (intCast_mul 25 z).symm
    have hscale5 : ∀ z1 z2 z3 : Int,
        intCast 3125 * (inv5 * intCast z1 -
          ((inv5 * inv5 * inv5) * intCast z2) * ((inv5 * inv5) * intCast z3)) =
        intCast (625 * z1 - z2 * z3) := by
      intro z1 z2 z3
      calc intCast 3125 * (inv5 * intCast z1 -
            ((inv5 * inv5 * inv5) * intCast z2) * ((inv5 * inv5) * intCast z3))
          = (intCast 5 * inv5) * (intCast 625 * intCast z1) -
            ((intCast 5 * inv5) * (intCast 5 * inv5) * (intCast 5 * inv5) *
             (intCast 5 * inv5) * (intCast 5 * inv5)) * (intCast z2 * intCast z3) := by
            poly_ring_r
        _ = 1 * (intCast 625 * intCast z1) -
            (1 * 1 * 1 * 1 * 1) * (intCast z2 * intCast z3) := by rw [hinv5]
        _ = intCast 625 * intCast z1 - intCast z2 * intCast z3 := by poly_ring_r
        _ = intCast (625 * z1 - z2 * z3) := by rw [intCast_sub, intCast_mul, intCast_mul]
    have hSV : ∀ i j : Fin 2, S * V i j = intCast (vRatKill2Scaled i j) := by
      intro i j
      refine Fin.cases ?_ (fun i' => Fin.cases ?_ (fun x => Fin.elim0 x) i') i <;>
        refine Fin.cases ?_ (fun j' => Fin.cases ?_ (fun x => Fin.elim0 x) j') j <;>
        (dsimp only [S, V, Fin.cases_zero, Fin.cases_succ];
         rw [hscale1]; exact congrArg intCast (by decide))
    have hSw0 : matVec V r 0 = (inv5 * inv5 * inv5) * intCast 117 := by
      simp only [matVec, finSum, Fin.last_zero, hlast1, hcs0, V, r, Fin.cases_zero, Fin.cases_succ]
      poly_ring_r
    have hSw1 : matVec V r (0 : Fin 1).succ = (inv5 * inv5 * inv5) * intCast 44 := by
      simp only [matVec, finSum, Fin.last_zero, hlast1, hcs0, V, r, Fin.cases_zero, Fin.cases_succ]
      poly_ring_r
    have hSU : ∀ a b : Fin 3,
        S * householderLift V r a b = intCast (uRatKill3Scaled a b) := by
      intro a b
      refine Fin.cases ?_ ?_ a
      · refine Fin.cases ?_ ?_ b
        · simp only [householderLift_zero_zero, mul_zero]; rfl
        · intro j
          refine Fin.cases ?_ (fun j' => Fin.cases ?_ (fun x => Fin.elim0 x) j') j <;>
            (simp only [householderLift_zero_succ];
             dsimp only [S, r, Fin.cases_zero, Fin.cases_succ];
             rw [hscale2]; exact congrArg intCast (by decide))
      · intro i
        refine Fin.cases ?_ ?_ b
        · refine Fin.cases ?_ (fun i' => Fin.cases ?_ (fun x => Fin.elim0 x) i') i
          · simp only [householderLift_succ_zero, hSw0]
            dsimp only [S]; rw [hscale3]; rfl
          · simp only [householderLift_succ_zero, hSw1]
            dsimp only [S]; rw [hscale3]; rfl
        · intro j
          refine Fin.cases ?_ (fun i' => Fin.cases ?_ (fun x => Fin.elim0 x) i') i <;>
            refine Fin.cases ?_ (fun j' => Fin.cases ?_ (fun x => Fin.elim0 x) j') j <;>
            (simp only [householderLift_succ_succ, hSw0, hSw1];
             dsimp only [S, V, r, Fin.cases_zero, Fin.cases_succ];
             rw [hscale5]; exact congrArg intCast (by decide))
    have hS4_def : ∀ {m : Nat} (M : Mat m m R) (Ms : Mat m m Int),
        (∀ a b : Fin m, S * M a b = intCast (Ms a b)) →
        ((S * S) * (S * S)) * deficitM4 M = intCast (scaledDeficitM4 3125 Ms) := by
      intro m M Ms hM
      unfold deficitM4 motifM4 scaledDeficitM4
      rw [mul_sub, ← finSum_mul_left]
      have hterm : (fun a : Fin m =>
          ((S * S) * (S * S)) * finSum (fun b : Fin m => (M a b * M a b) * (M a b * M a b))) =
          (fun a : Fin m => finSum (fun b : Fin m =>
            intCast ((Ms a b * Ms a b) * (Ms a b * Ms a b)))) := by
        funext a
        rw [← finSum_mul_left]
        apply finSum_congr; intro b
        calc ((S * S) * (S * S)) * ((M a b * M a b) * (M a b * M a b))
            = ((S * M a b) * (S * M a b)) * ((S * M a b) * (S * M a b)) := by poly_ring_r
          _ = ((intCast (Ms a b) * intCast (Ms a b)) *
               (intCast (Ms a b) * intCast (Ms a b))) := by rw [hM a b]
          _ = intCast ((Ms a b * Ms a b) * (Ms a b * Ms a b)) := by
                repeat rw [← intCast_mul]
      rw [finSum_congr (fun a => congrFun hterm a)]
      have hcast_sum : ∀ {n : Nat} (g : Fin n → Int),
          finSum (fun x => (intCast (g x) : R)) = intCast (finSum g) := by
        intro n g
        induction n with
        | zero => rfl
        | succ n ih =>
            simp only [finSum]
            rw [ih (fun x => g x.castSucc), ← intCast_add]
      rw [finSum_congr (fun a => hcast_sum _), hcast_sum, intCast_sub]
      congr 1
      rw [intCast_mul, intCast_mul, intCast_mul, intCast_ofNat]
      dsimp only [S]
      poly_ring_r
    have hdiff : ((S * S) * (S * S)) * (deficitM4 V - deficitM4 (householderLift V r)) =
        intCast 21910858953984 := by
      rw [mul_sub, hS4_def V vRatKill2Scaled hSV, hS4_def (householderLift V r) uRatKill3Scaled hSU,
        ← intCast_sub]
      exact congrArg intCast (by decide :
        scaledDeficitM4 3125 vRatKill2Scaled - scaledDeficitM4 3125 uRatKill3Scaled =
          21910858953984)
    -- Show intCast 21910858953984 > 0 via 4-square identity 4680896^2 + 8432^2 + 640^2 + 288^2:
    have h4sq : (intCast 21910858953984 : R) =
        ((intCast 4680896 * intCast 4680896 + intCast 8432 * intCast 8432) +
         intCast 640 * intCast 640) +
        (intCast 16 * intCast 18) * (intCast 16 * intCast 18) := by
      repeat rw [← intCast_mul]
      repeat rw [← intCast_add]
      rfl
    have h18_pos : (0 : R) < intCast 18 := by
      rw [show (intCast 18 : R) = intCast 16 + intCast 2 by poly_ring_r]
      exact LinearOrderedCommRing.add_pos h16_pos h2_pos
    have h288_pos : (0 : R) < intCast 16 * intCast 18 :=
      LinearOrderedCommRing.mul_pos h16_pos h18_pos
    have hpos_rhs : (0 : R) < intCast 21910858953984 := by
      rw [h4sq]
      exact LinearOrderedCommRing.add_pos_of_nonneg_of_pos
        (LinearOrderedCommRing.add_nonneg
          (LinearOrderedCommRing.add_nonneg
            (LinearOrderedCommRing.mul_self_nonneg _)
            (LinearOrderedCommRing.mul_self_nonneg _))
          (LinearOrderedCommRing.mul_self_nonneg _))
        (LinearOrderedCommRing.mul_pos h288_pos h288_pos)
    have hprod_pos : (0 : R) < ((S * S) * (S * S)) *
        (deficitM4 V - deficitM4 (householderLift V r)) := by
      rw [hdiff]; exact hpos_rhs
    -- Cancel positive factor S^4 > 0:
    rcases LinearOrderedCommRing.lt_trichotomy (deficitM4 (householderLift V r)) (deficitM4 V)
      with hlt | heq | hgt
    · exact hlt
    · rw [heq, sub_self, mul_zero] at hprod_pos
      exact absurd hprod_pos (LinearOrderedCommRing.lt_irrefl 0)
    · have hneg : (0 : R) < deficitM4 (householderLift V r) - deficitM4 V :=
        (LinearOrderedCommRing.sub_pos_iff _ _).mpr hgt
      have hp2 := LinearOrderedCommRing.mul_pos hS4_pos hneg
      have hsum0 : ((S * S) * (S * S)) * (deficitM4 V - deficitM4 (householderLift V r)) +
          ((S * S) * (S * S)) * (deficitM4 (householderLift V r) - deficitM4 V) = 0 := by
        poly_ring_r
      have hp0 := LinearOrderedCommRing.add_pos hprod_pos hp2
      rw [hsum0] at hp0
      exact absurd hp0 (LinearOrderedCommRing.lt_irrefl 0)

/-- Uniform unit vector `u_16 = (1/4, ..., 1/4)` in `DyadicQ^{16}` (column `0` of `H_2^{⊗ 4}`). -/
def uUniform16 : Fin 16 → DyadicQ :=
  fun _ => DyadicQ.mk ⟨1, 0, 2⟩

/-- `16 × 16` dyadic Householder reflection `V_16 = I_16 - 2 u_16 u_16^T` over `DyadicQ`. -/
def vHouseholder16 : Mat 16 16 DyadicQ :=
  householderReflection uUniform16

/-- `17 × 17` dyadic Householder wire-lift `U_17 = householderLift V_16 u_16` over `DyadicQ`. -/
def uHouseholder17 : Mat 17 17 DyadicQ :=
  householderLift vHouseholder16 uUniform16

/-- Certified Dyadic `17 -> 16` Householder Doubling Trap Kill:
    Over `DyadicQ = Z[1/sqrt(2)]`, `U_17 = householderLift V_16 u_16` is orthogonal (`U_17^T U_17 = I_17`),
    contracts wire `0` to orthogonal `V_16` (`V_16^T V_16 = I_16`), and has
    `deficitM4(U_17) = 1155 / 256 < 105 / 16 = 1680 / 256 = deficitM4(V_16)` strictly! -/
theorem motifM4_dyadic_householder_kill_k16 :
    finSum (fun l : Fin 16 => uUniform16 l * uUniform16 l) = 1 ∧
    matMul (transpose vHouseholder16) vHouseholder16 = matId 16 ∧
    matMul (transpose uHouseholder17) uHouseholder17 = matId 17 ∧
    contractWire0 uHouseholder17 = vHouseholder16 ∧
    deficitM4 uHouseholder17 = DyadicQ.mk ⟨1155, 0, 8⟩ ∧
    deficitM4 vHouseholder16 = DyadicQ.mk ⟨105, 0, 4⟩ ∧
    deficitM4 uHouseholder17 < deficitM4 vHouseholder16 := by
  have hu_sq_val : DyadicQ.mk ⟨1, 0, 2⟩ * DyadicQ.mk ⟨1, 0, 2⟩ = DyadicQ.mk ⟨1, 0, 4⟩ := by
    decide
  have hu_sq : ∀ l : Fin 16, uUniform16 l * uUniform16 l = DyadicQ.mk ⟨1, 0, 4⟩ :=
    fun _ => hu_sq_val
  have hu_norm : finSum (fun l : Fin 16 => uUniform16 l * uUniform16 l) = 1 := by
    rw [finSum_congr hu_sq, finSum_const]
    decide
  have hVtV : matMul (transpose vHouseholder16) vHouseholder16 = matId 16 := by
    funext i j
    simp only [matMul, transpose, vHouseholder16, householderReflection]
    have hexp : (fun l : Fin 16 =>
        ((if l = i then (1 : DyadicQ) else 0) - intCast 2 * uUniform16 l * uUniform16 i) *
        ((if l = j then (1 : DyadicQ) else 0) - intCast 2 * uUniform16 l * uUniform16 j)) =
        (fun l : Fin 16 =>
          (if l = i then (if i = j then (1 : DyadicQ) else 0) else 0) +
          ((if l = i then -intCast 2 * uUniform16 i * uUniform16 j else 0) +
           (if l = j then -intCast 2 * uUniform16 i * uUniform16 j else 0)) +
          (intCast 4 * uUniform16 i * uUniform16 j) * (uUniform16 l * uUniform16 l)) := by
      funext l
      by_cases hli : l = i <;> by_cases hlj : l = j
      · subst hli; subst hlj; simp only [↓reduceIte]; poly_ring_r
      · subst hli; simp only [hlj, ↓reduceIte]; poly_ring_r
      · subst hlj; simp only [hli, ↓reduceIte]; poly_ring_r
      · simp only [hli, hlj, ↓reduceIte]; poly_ring_r
    rw [hexp, finSum_add, finSum_add, finSum_add, finSum_single, finSum_single, finSum_single,
        finSum_mul_left, hu_norm]
    dsimp only [uUniform16, matId]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; decide
    · simp only [hij, ↓reduceIte]; decide
  have hUtU : matMul (transpose uHouseholder17) uHouseholder17 = matId 17 :=
    householderLift_orthogonal_left vHouseholder16 uUniform16 hVtV hu_norm
  have hcontract : contractWire0 uHouseholder17 = vHouseholder16 :=
    contractWire0_householderLift vHouseholder16 uUniform16
  have hdefV : deficitM4 vHouseholder16 = DyadicQ.mk ⟨105, 0, 4⟩ := by
    unfold deficitM4 motifM4 vHouseholder16 householderReflection
    have hrow : ∀ i : Fin 16, finSum (fun j : Fin 16 =>
        let x := (if i = j then (1 : DyadicQ) else 0) - intCast 2 * uUniform16 i * uUniform16 j
        (x * x) * (x * x)) = DyadicQ.mk ⟨151, 0, 8⟩ := by
      intro i
      have hterm : ∀ j : Fin 16,
          (let x := (if i = j then (1 : DyadicQ) else 0) - intCast 2 * uUniform16 i * uUniform16 j
           (x * x) * (x * x)) =
          (if i = j then DyadicQ.mk ⟨2400, 0, 12⟩ else 0) + DyadicQ.mk ⟨1, 0, 12⟩ := by
        intro j
        dsimp only [uUniform16]
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte]; decide
        · simp only [hij, ↓reduceIte]; decide
      rw [finSum_congr hterm, finSum_add, finSum_single_right, finSum_const]
      decide
    rw [finSum_congr hrow, finSum_const]
    decide
  have hVu : ∀ i : Fin 16, matVec vHouseholder16 uUniform16 i = -uUniform16 i := by
    intro i
    unfold matVec vHouseholder16 householderReflection
    have hterm : ∀ l : Fin 16,
        ((if i = l then (1 : DyadicQ) else 0) - intCast 2 * uUniform16 i * uUniform16 l) *
          uUniform16 l =
        (if i = l then DyadicQ.mk ⟨1, 0, 2⟩ else 0) - DyadicQ.mk ⟨2, 0, 6⟩ := by
      intro l
      dsimp only [uUniform16]
      by_cases hil : i = l
      · subst hil; simp only [↓reduceIte]; decide
      · simp only [hil, ↓reduceIte]; decide
    rw [finSum_congr hterm, finSum_sub, finSum_single_right, finSum_const]
    dsimp only [uUniform16]
    decide
  have hdefU : deficitM4 uHouseholder17 = DyadicQ.mk ⟨1155, 0, 8⟩ := by
    unfold deficitM4 motifM4 uHouseholder17
    rw [finSum_succ]
    -- Row 0 of U_17:
    have hrow0 : finSum (fun b : Fin 17 =>
        (householderLift vHouseholder16 uUniform16 0 b *
         householderLift vHouseholder16 uUniform16 0 b) *
        (householderLift vHouseholder16 uUniform16 0 b *
         householderLift vHouseholder16 uUniform16 0 b)) = DyadicQ.mk ⟨16, 0, 8⟩ := by
      rw [finSum_succ]
      simp only [householderLift_zero_zero, householderLift_zero_succ]
      have h04 : ((0 : DyadicQ) * 0) * (0 * 0) = 0 := by poly_ring_r
      have hu4_val : (DyadicQ.mk ⟨1, 0, 2⟩ * DyadicQ.mk ⟨1, 0, 2⟩) *
          (DyadicQ.mk ⟨1, 0, 2⟩ * DyadicQ.mk ⟨1, 0, 2⟩) = DyadicQ.mk ⟨1, 0, 8⟩ := by decide
      have hu4 : ∀ j : Fin 16,
          (uUniform16 j * uUniform16 j) * (uUniform16 j * uUniform16 j) =
          DyadicQ.mk ⟨1, 0, 8⟩ := fun _ => hu4_val
      rw [h04, zero_add, finSum_congr hu4, finSum_const]
      decide
    -- Rows i.succ of U_17:
    have hrows : ∀ i : Fin 16, finSum (fun b : Fin 17 =>
        (householderLift vHouseholder16 uUniform16 i.succ b *
         householderLift vHouseholder16 uUniform16 i.succ b) *
        (householderLift vHouseholder16 uUniform16 i.succ b *
         householderLift vHouseholder16 uUniform16 i.succ b)) =
        DyadicQ.mk ⟨50896, 0, 16⟩ := by
      intro i
      rw [finSum_succ]
      simp only [householderLift_succ_zero, householderLift_succ_succ, hVu i]
      have hcol0 : (-uUniform16 i * -uUniform16 i) * (-uUniform16 i * -uUniform16 i) =
          DyadicQ.mk ⟨1, 0, 8⟩ := by dsimp only [uUniform16]; decide
      have hbulk : ∀ j : Fin 16,
          (let x := vHouseholder16 i j - -uUniform16 i * uUniform16 j; (x * x) * (x * x)) =
          (if i = j then DyadicQ.mk ⟨50624, 0, 16⟩ else 0) + DyadicQ.mk ⟨1, 0, 16⟩ := by
        intro j
        dsimp only [vHouseholder16, householderReflection, uUniform16]
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte]; decide
        · simp only [hij, ↓reduceIte]; decide
      rw [hcol0, finSum_congr hbulk, finSum_add, finSum_single_right, finSum_const]
      decide
    rw [hrow0, finSum_congr hrows, finSum_const]
    decide
  refine ⟨hu_norm, hVtV, hUtU, hcontract, hdefU, hdefV, ?_⟩
  rw [hdefU, hdefV]
  decide

/-! #### Exact Diophantine Octagon Theorem (`#S^1(Z[1/sqrt(2)]) = 8`) & `O(2, Z[1/sqrt(2)])` Slice -/

/-- The 8 canonical `Dyadic` unit vectors on `S^1(Z[1/sqrt(2)])`:
    `(±1, 0)`, `(0, ±1)`, and `(±1/sqrt(2), ±1/sqrt(2))`. -/
def octagonDyadics : List (Dyadic × Dyadic) :=
  [(⟨1, 0, 0⟩, ⟨0, 0, 0⟩),
   (⟨-1, 0, 0⟩, ⟨0, 0, 0⟩),
   (⟨0, 0, 0⟩, ⟨1, 0, 0⟩),
   (⟨0, 0, 0⟩, ⟨-1, 0, 0⟩),
   (⟨0, 1, 1⟩, ⟨0, 1, 1⟩),
   (⟨0, 1, 1⟩, ⟨0, -1, 1⟩),
   (⟨0, -1, 1⟩, ⟨0, 1, 1⟩),
   (⟨0, -1, 1⟩, ⟨0, -1, 1⟩)]

/-- The 8 octagonal unit vectors in `DyadicQ × DyadicQ`. -/
def octagonUnitVecs : List (DyadicQ × DyadicQ) :=
  octagonDyadics.map (fun p => (DyadicQ.mk p.1, DyadicQ.mk p.2))

/-- Key 2-adic parity obstruction mod 8:
    if `u^2 + v^2 + 2(x^2 + y^2) ≡ 0 (mod 8)`, then `u` and `v` MUST both be even! -/
theorem even_of_sq_sum_mod8 {u v x y : Int}
    (h : (u * u + v * v + 2 * (x * x + y * y)) % 8 = 0) :
    u % 2 = 0 ∧ v % 2 = 0 := by
  have hmod : (u * u + v * v + 2 * (x * x + y * y)) % 8 =
      (((u * u) % 8 + (v * v) % 8) % 8 + (2 % 8 * (((x * x) % 8 + (y * y) % 8) % 8)) % 8) % 8 := by
    rw [Int.add_emod, Int.add_emod (u * u) (v * v), Int.mul_emod 2 (x * x + y * y),
      Int.add_emod (x * x) (y * y)]
  have sq8 : ∀ z : Int, (z * z) % 8 = 0 ∨ (z * z) % 8 = 1 ∨ (z * z) % 8 = 4 := fun z => by
    rcases int_sq_mod8_cases z with ⟨_, _, h0 | h4⟩ | ⟨_, h1⟩
    · exact Or.inl h0
    · exact Or.inr (Or.inr h4)
    · exact Or.inr (Or.inl h1)
  rcases int_sq_mod8_cases u with ⟨hue, _, _⟩ | ⟨_, hu1⟩
  · rcases int_sq_mod8_cases v with ⟨hve, _, _⟩ | ⟨_, hv1⟩
    · exact ⟨hue, hve⟩
    · exfalso
      rcases sq8 u with hu | hu | hu <;> rcases sq8 x with hx | hx | hx <;>
        rcases sq8 y with hy | hy | hy <;>
        (rw [hmod, hu, hv1, hx, hy] at h; exact absurd h (by decide))
  · exfalso
    rcases sq8 v with hv | hv | hv <;> rcases sq8 x with hx | hx | hx <;>
      rcases sq8 y with hy | hy | hy <;>
      (rw [hmod, hu1, hv, hx, hy] at h; exact absurd h (by decide))

private theorem int_abs_le_of_sq_lt {z B : Int} (hB : 0 ≤ B)
    (h : z * z < (B + 1) * (B + 1)) : -B ≤ z ∧ z ≤ B := by
  constructor
  · by_cases hle : -B ≤ z
    · exact hle
    · have h1 : B + 1 ≤ -z := by omega
      have h2 : (B + 1) * (B + 1) ≤ (B + 1) * (-z) :=
        Int.mul_le_mul_of_nonneg_left h1 (by omega)
      have h3 : (B + 1) * (-z) ≤ (-z) * (-z) :=
        Int.mul_le_mul_of_nonneg_right h1 (by omega)
      rw [Int.neg_mul_neg] at h3
      omega
  · by_cases hle : z ≤ B
    · exact hle
    · have h1 : B + 1 ≤ z := by omega
      have h2 : (B + 1) * (B + 1) ≤ (B + 1) * z :=
        Int.mul_le_mul_of_nonneg_left h1 (by omega)
      have h3 : (B + 1) * z ≤ z * z :=
        Int.mul_le_mul_of_nonneg_right h1 (by omega)
      omega

/-- Complete 2-adic infinite descent for `a^2 + c^2 + 2(b^2 + d^2) = 2^{2k}` and `a b + c d = 0`. -/
theorem diophantine_octagon_descent : ∀ (k : Nat) (a b c d : Int),
    a * a + c * c + 2 * (b * b + d * d) = Dyadic.pow2Int (2 * k) →
    a * b + c * d = 0 →
    ∃ p ∈ octagonDyadics, (⟨a, b, k⟩ : Dyadic) ≈ p.1 ∧ (⟨c, d, k⟩ : Dyadic) ≈ p.2
  | 0, a, b, c, d, h1, _ => by
      change a * a + c * c + 2 * (b * b + d * d) = 1 at h1
      have sq_nonneg : ∀ x : Int, 0 ≤ x * x := fun x => by
        by_cases hx : 0 ≤ x
        · exact Int.mul_nonneg hx hx
        · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      have ha2 := sq_nonneg a; have hc2 := sq_nonneg c
      have hb2 := sq_nonneg b; have hd2 := sq_nonneg d
      have hb_bd := int_abs_le_of_sq_lt (B := 0) (by decide) (z := b) (by omega)
      have hd_bd := int_abs_le_of_sq_lt (B := 0) (by decide) (z := d) (by omega)
      have hb0 : b = 0 := by omega
      have hd0 : d = 0 := by omega
      subst hb0; subst hd0
      have ha_bd := int_abs_le_of_sq_lt (B := 1) (by decide) (z := a) (by omega)
      have hc_bd := int_abs_le_of_sq_lt (B := 1) (by decide) (z := c) (by omega)
      rcases (show a = -1 ∨ a = 0 ∨ a = 1 by omega) with rfl | rfl | rfl <;>
        rcases (show c = -1 ∨ c = 0 ∨ c = 1 by omega) with rfl | rfl | rfl <;>
        (try omega)
      · exact ⟨(⟨-1, 0, 0⟩, ⟨0, 0, 0⟩), by decide, by decide, by decide⟩
      · exact ⟨(⟨0, 0, 0⟩, ⟨-1, 0, 0⟩), by decide, by decide, by decide⟩
      · exact ⟨(⟨0, 0, 0⟩, ⟨1, 0, 0⟩), by decide, by decide, by decide⟩
      · exact ⟨(⟨1, 0, 0⟩, ⟨0, 0, 0⟩), by decide, by decide, by decide⟩
  | 1, a, b, c, d, h1, h2 => by
      change a * a + c * c + 2 * (b * b + d * d) = 4 at h1
      have sq_nonneg : ∀ x : Int, 0 ≤ x * x := fun x => by
        by_cases hx : 0 ≤ x
        · exact Int.mul_nonneg hx hx
        · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      have ha2 := sq_nonneg a; have hc2 := sq_nonneg c
      have hb2 := sq_nonneg b; have hd2 := sq_nonneg d
      have hb_bound := int_abs_le_of_sq_lt (B := 1) (by decide) (z := b) (by omega)
      have hd_bound := int_abs_le_of_sq_lt (B := 1) (by decide) (z := d) (by omega)
      have ha_bound := int_abs_le_of_sq_lt (B := 2) (by decide) (z := a) (by omega)
      have hc_bound := int_abs_le_of_sq_lt (B := 2) (by decide) (z := c) (by omega)
      rcases (show b = -1 ∨ b = 0 ∨ b = 1 by omega) with rfl | rfl | rfl <;>
        rcases (show d = -1 ∨ d = 0 ∨ d = 1 by omega) with rfl | rfl | rfl <;>
        rcases (show a = -2 ∨ a = -1 ∨ a = 0 ∨ a = 1 ∨ a = 2 by omega) with
          rfl | rfl | rfl | rfl | rfl <;>
        rcases (show c = -2 ∨ c = -1 ∨ c = 0 ∨ c = 1 ∨ c = 2 by omega) with
          rfl | rfl | rfl | rfl | rfl <;>
        (try omega)
      · exact ⟨(⟨0, -1, 1⟩, ⟨0, -1, 1⟩), by decide, by decide, by decide⟩
      · exact ⟨(⟨0, -1, 1⟩, ⟨0, 1, 1⟩), by decide, by decide, by decide⟩
      · exact ⟨(⟨-1, 0, 0⟩, ⟨0, 0, 0⟩), by decide, by decide, by decide⟩
      · exact ⟨(⟨0, 0, 0⟩, ⟨-1, 0, 0⟩), by decide, by decide, by decide⟩
      · exact ⟨(⟨0, 0, 0⟩, ⟨1, 0, 0⟩), by decide, by decide, by decide⟩
      · exact ⟨(⟨1, 0, 0⟩, ⟨0, 0, 0⟩), by decide, by decide, by decide⟩
      · exact ⟨(⟨0, 1, 1⟩, ⟨0, -1, 1⟩), by decide, by decide, by decide⟩
      · exact ⟨(⟨0, 1, 1⟩, ⟨0, 1, 1⟩), by decide, by decide, by decide⟩
  | k + 2, a, b, c, d, h1, h2 => by
      have hpow4 : Dyadic.pow2Int (2 * (k + 2)) = Dyadic.pow2Int (2 * k) * 16 := by
        rw [show 2 * (k + 2) = 2 * k + 4 by omega, Dyadic.pow2Int_add]
        rfl
      have hmod8_1 : (a * a + c * c + 2 * (b * b + d * d)) % 8 = 0 := by
        rw [h1, hpow4, show Dyadic.pow2Int (2 * k) * 16 = (Dyadic.pow2Int (2 * k) * 2) * 8 by poly_ring_r]
        exact Int.mul_emod_left _ 8
      obtain ⟨ha_ev, hc_ev⟩ := even_of_sq_sum_mod8 hmod8_1
      have ha2 : a = 2 * (a / 2) := (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero ha_ev)).symm
      have hc2 : c = 2 * (c / 2) := (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hc_ev)).symm
      let a' := a / 2
      let c' := c / 2
      have hhalf : b * b + d * d + 2 * (a' * a' + c' * c') = Dyadic.pow2Int (2 * k) * 8 := by
        have hsub : 2 * (b * b + d * d + 2 * (a' * a' + c' * c')) =
            Dyadic.pow2Int (2 * k) * 16 := by
          calc 2 * (b * b + d * d + 2 * (a' * a' + c' * c'))
              = (2 * a') * (2 * a') + (2 * c') * (2 * c') + 2 * (b * b + d * d) := by poly_ring_r
            _ = a * a + c * c + 2 * (b * b + d * d) := by rw [← ha2, ← hc2]
            _ = Dyadic.pow2Int (2 * k) * 16 := by rw [h1, hpow4]
        omega
      have hmod8_2 : (b * b + d * d + 2 * (a' * a' + c' * c')) % 8 = 0 := by
        rw [hhalf]
        exact Int.mul_emod_left _ 8
      obtain ⟨hb_ev, hd_ev⟩ := even_of_sq_sum_mod8 hmod8_2
      have hb2 : b = 2 * (b / 2) := (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hb_ev)).symm
      have hd2 : d = 2 * (d / 2) := (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hd_ev)).symm
      let b' := b / 2
      let d' := d / 2
      have h1' : a' * a' + c' * c' + 2 * (b' * b' + d' * d') = Dyadic.pow2Int (2 * (k + 1)) := by
        have hpow2 : Dyadic.pow2Int (2 * (k + 1)) = Dyadic.pow2Int (2 * k) * 4 := by
          rw [show 2 * (k + 1) = 2 * k + 2 by omega, Dyadic.pow2Int_add]
          rfl
        rw [hpow2]
        have hsub : 2 * (a' * a' + c' * c' + 2 * (b' * b' + d' * d')) =
            Dyadic.pow2Int (2 * k) * 8 := by
          calc 2 * (a' * a' + c' * c' + 2 * (b' * b' + d' * d'))
              = (2 * b') * (2 * b') + (2 * d') * (2 * d') + 2 * (a' * a' + c' * c') := by
                poly_ring_r
            _ = b * b + d * d + 2 * (a' * a' + c' * c') := by rw [← hb2, ← hd2]
            _ = Dyadic.pow2Int (2 * k) * 8 := hhalf
        omega
      have h2' : a' * b' + c' * d' = 0 := by
        have hsub : 4 * (a' * b' + c' * d') = 0 := by
          calc 4 * (a' * b' + c' * d')
              = (2 * a') * (2 * b') + (2 * c') * (2 * d') := by poly_ring_r
            _ = a * b + c * d := by rw [← ha2, ← hb2, ← hc2, ← hd2]
            _ = 0 := h2
        omega
      obtain ⟨p, hp_mem, hp1, hp2⟩ := diophantine_octagon_descent (k + 1) a' b' c' d' h1' h2'
      have heq1 : (⟨a, b, k + 2⟩ : Dyadic) ≈ ⟨a', b', k + 1⟩ := by
        have hpow_step : Dyadic.pow2Int (k + 2) = Dyadic.pow2Int (k + 1) * 2 :=
          Dyadic.pow2Int_succ (k + 1)
        constructor <;> dsimp only <;> rw [hpow_step]
        · conv => lhs; rw [ha2]
          poly_ring_r
        · conv => lhs; rw [hb2]
          poly_ring_r
      have heq2 : (⟨c, d, k + 2⟩ : Dyadic) ≈ ⟨c', d', k + 1⟩ := by
        have hpow_step : Dyadic.pow2Int (k + 2) = Dyadic.pow2Int (k + 1) * 2 :=
          Dyadic.pow2Int_succ (k + 1)
        constructor <;> dsimp only <;> rw [hpow_step]
        · conv => lhs; rw [hc2]
          poly_ring_r
        · conv => lhs; rw [hd2]
          poly_ring_r
      exact ⟨p, hp_mem, Dyadic.equiv_trans heq1 hp1, Dyadic.equiv_trans heq2 hp2⟩

/-- Exact Diophantine Octagon Theorem (`#S^1(Z[1/sqrt(2)]) = 8`):
    `x^2 + y^2 = 1` in `DyadicQ = Z[1/sqrt(2)]` has ONLY the 8 octagonal solutions
    `(±1, 0), (0, ±1), (±1/sqrt(2), ±1/sqrt(2))`! -/
theorem dyadic_unit_circle_finite_octagon (x y : DyadicQ) :
    x * x + y * y = 1 ↔ (x, y) ∈ octagonUnitVecs := by
  constructor
  · induction x using DyadicQ.ind with
    | h rx =>
      induction y using DyadicQ.ind with
      | h ry =>
          intro hxy
          let k := rx.k + ry.k
          let a := rx.a * Dyadic.pow2Int ry.k
          let b := rx.b * Dyadic.pow2Int ry.k
          let c := ry.a * Dyadic.pow2Int rx.k
          let d := ry.b * Dyadic.pow2Int rx.k
          have hrx : rx ≈ ⟨a, b, k⟩ := by
            constructor <;> dsimp only [a, b, k] <;> rw [Dyadic.pow2Int_add] <;> poly_ring_r
          have hry : ry ≈ ⟨c, d, k⟩ := by
            constructor <;> dsimp only [c, d, k] <;> rw [Dyadic.pow2Int_add] <;> poly_ring_r
          have hmkx : DyadicQ.mk rx = DyadicQ.mk ⟨a, b, k⟩ := (DyadicQ.mk_eq_mk_iff _ _).mpr hrx
          have hmky : DyadicQ.mk ry = DyadicQ.mk ⟨c, d, k⟩ := (DyadicQ.mk_eq_mk_iff _ _).mpr hry
          rw [hmkx, hmky] at hxy ⊢
          have heq_dy : Dyadic.add (Dyadic.mul ⟨a, b, k⟩ ⟨a, b, k⟩)
              (Dyadic.mul ⟨c, d, k⟩ ⟨c, d, k⟩) ≈ Dyadic.one :=
            (DyadicQ.mk_eq_mk_iff _ _).mp hxy
          have hsum_dy : Dyadic.add (Dyadic.mul ⟨a, b, k⟩ ⟨a, b, k⟩)
              (Dyadic.mul ⟨c, d, k⟩ ⟨c, d, k⟩) =
              ⟨(a * a + 2 * b * b) * 1 + (c * c + 2 * d * d),
               (a * b + b * a) * 1 + (c * d + d * c), 2 * k⟩ := by
            dsimp only [Dyadic.add, Dyadic.mul]
            have hle : k + k ≤ k + k := Nat.le_refl _
            simp only [hle, ↓reduceIte, Nat.sub_self, Dyadic.pow2Int_zero]
            congr 1; omega
          rw [hsum_dy] at heq_dy
          obtain ⟨heq1, heq2⟩ := heq_dy
          dsimp only [Dyadic.one, Dyadic.pow2Int_zero] at heq1 heq2
          have h1 : a * a + c * c + 2 * (b * b + d * d) = Dyadic.pow2Int (2 * k) := by
            calc a * a + c * c + 2 * (b * b + d * d)
                = ((a * a + 2 * b * b) * 1 + (c * c + 2 * d * d)) * 1 := by poly_ring_r
              _ = 1 * Dyadic.pow2Int (2 * k) := heq1
              _ = Dyadic.pow2Int (2 * k) := by poly_ring_r
          have h2 : a * b + c * d = 0 := by
            have h2_dbl : 2 * (a * b + c * d) = 0 := by
              calc 2 * (a * b + c * d)
                  = ((a * b + b * a) * 1 + (c * d + d * c)) * 1 := by poly_ring_r
                _ = 0 * Dyadic.pow2Int (2 * k) := heq2
                _ = 0 := by poly_ring_r
            omega
          obtain ⟨p, hp_mem, hp1, hp2⟩ := diophantine_octagon_descent k a b c d h1 h2
          unfold octagonUnitVecs
          rw [List.mem_map]
          exact ⟨p, hp_mem, Prod.ext
            ((DyadicQ.mk_eq_mk_iff _ _).mpr (Dyadic.equiv_symm hp1))
            ((DyadicQ.mk_eq_mk_iff _ _).mpr (Dyadic.equiv_symm hp2))⟩
  · intro hmem
    unfold octagonUnitVecs at hmem
    rw [List.mem_map] at hmem
    obtain ⟨p, hp_mem, hp_eq⟩ := hmem
    cases hp_eq
    revert p hp_mem
    decide

/-- Contrast on `S^2(Z[1/sqrt(2)])` (`O(3, Z[1/sqrt(2)])` is infinite):
    `(1/2)^2 + (1/2)^2 + (1/sqrt(2))^2 = 1` already escapes the `S^1` octagonal obstruction! -/
theorem dyadic_unit_sphere_S2_nontrivial :
    let x := DyadicQ.mk Dyadic.half
    let z := DyadicQ.mk Dyadic.invSqrt2
    x * x + x * x + z * z = 1 ∧ (x, x) ∉ octagonUnitVecs := by
  decide

/-- Pure `Dyadic` representative helper for `deficitM4` on `m × m` `Dyadic` matrices. -/
private def deficitM4Dyadic {m : Nat} (U : Mat m m Dyadic) : Dyadic :=
  Dyadic.sub (Dyadic.ofNat m)
    (finSum (fun i : Fin m => finSum (fun j : Fin m =>
      Dyadic.mul (Dyadic.mul (U i j) (U i j)) (Dyadic.mul (U i j) (U i j)))))

private theorem mk_deficitM4Dyadic {m : Nat} (U : Mat m m Dyadic) :
    DyadicQ.mk (deficitM4Dyadic U) = deficitM4 (DyadicQ.matMk U) := by
  have hofNat : ∀ k : Nat, DyadicQ.mk (Dyadic.ofNat k) = natCast k := by
    intro k
    induction k with
    | zero => rfl
    | succ n ih =>
        rw [natCast_succ, ← ih, ← DyadicQ.mk_one, ← DyadicQ.mk_add,
          ← Dyadic.ofNat_one, Dyadic.ofNat_add n 1]
  unfold deficitM4Dyadic deficitM4 motifM4
  rw [DyadicQ.mk_sub, hofNat m]
  congr 1
  rw [DyadicQ.finSum_mk]
  apply finSum_congr; intro i
  rw [DyadicQ.finSum_mk]
  rfl

private def mat2FromColsDyadic (c0 c1 : Dyadic × Dyadic) : Mat 2 2 Dyadic :=
  Fin.cases (Fin.cases c0.1 (Fin.cases c1.1 Fin.elim0))
    (Fin.cases (Fin.cases c0.2 (Fin.cases c1.2 Fin.elim0)) Fin.elim0)

private def vec2FromPairDyadic (rv : Dyadic × Dyadic) : Fin 2 → Dyadic :=
  Fin.cases rv.1 (Fin.cases rv.2 Fin.elim0)

private def householderLiftDyadic {k : Nat} (V : Mat k k Dyadic) (r : Fin k → Dyadic) :
    Mat (k + 1) (k + 1) Dyadic :=
  let w : Fin k → Dyadic := fun i => finSum (fun l : Fin k => Dyadic.mul (V i l) (r l))
  Fin.cases
    (Fin.cases Dyadic.zero r)
    (fun i => Fin.cases (w i) (fun j => Dyadic.sub (V i j) (Dyadic.mul (w i) (r j))))

private theorem matMk_householderLiftDyadic {k : Nat} (V : Mat k k Dyadic) (r : Fin k → Dyadic) :
    DyadicQ.matMk (householderLiftDyadic V r) =
      householderLift (DyadicQ.matMk V) (fun l => DyadicQ.mk (r l)) := by
  funext a b
  refine Fin.cases ?_ ?_ a
  · refine Fin.cases ?_ ?_ b
    · rfl
    · intro j; rfl
  · intro i
    have hw : DyadicQ.mk (finSum (fun l : Fin k => Dyadic.mul (V i l) (r l))) =
        matVec (DyadicQ.matMk V) (fun l => DyadicQ.mk (r l)) i := by
      unfold matVec
      rw [DyadicQ.finSum_mk]
      rfl
    refine Fin.cases ?_ ?_ b
    · exact hw
    · intro j
      dsimp only [DyadicQ.matMk, householderLiftDyadic, Fin.cases_succ]
      rw [DyadicQ.mk_sub, DyadicQ.mk_mul, hw]
      rfl

private theorem o2_octagon_slice_decide :
    ∀ c0 ∈ octagonDyadics, ∀ c1 ∈ octagonDyadics, ∀ rv ∈ octagonDyadics,
      Dyadic.add (Dyadic.mul c0.1 c1.1) (Dyadic.mul c0.2 c1.2) ≈ Dyadic.zero →
      let Vd := mat2FromColsDyadic c0 c1
      let rd := vec2FromPairDyadic rv
      let Ud := householderLiftDyadic Vd rd
      Dyadic.isPos (Dyadic.sub (deficitM4Dyadic Ud) (deficitM4Dyadic Vd)) ∨
        deficitM4Dyadic Vd ≈ deficitM4Dyadic Ud := by
  decide

/-- Positive Finite-Slice Theorem on `O(2, Z[1/sqrt(2)])` (ALL orthogonal `V` & unit `r`):
    By `dyadic_unit_circle_finite_octagon`, `O(2, DyadicQ)` has ONLY 16 matrices (`B_2` and
    `B_2 · H_2`) and `S^1(DyadicQ)` has ONLY 8 unit vectors; across all `16 × 8 = 128` pairs,
    `deficitM4 V ≤ deficitM4 (householderLift V r)` holds universally! -/
theorem deficitM4_monotone_on_dyadic_O2
    (V : Mat 2 2 DyadicQ) (r : Fin 2 → DyadicQ)
    (hVtV : matMul (transpose V) V = matId 2)
    (hr : finSum (fun l : Fin 2 => r l * r l) = 1) :
    LinearOrderedCommRing.le (deficitM4 V) (deficitM4 (householderLift V r)) := by
  have hcol0_sq : V 0 0 * V 0 0 + V 1 0 * V 1 0 = 1 := by
    have h := congrFun (congrFun hVtV 0) 0
    simp only [matMul, transpose, matId, finSum, Fin.isValue,
      Fin.last, eq_self, ↓reduceIte, zero_add] at h
    exact h
  have hcol1_sq : V 0 1 * V 0 1 + V 1 1 * V 1 1 = 1 := by
    have h := congrFun (congrFun hVtV 1) 1
    simp only [matMul, transpose, matId, finSum, Fin.isValue,
      Fin.last, eq_self, ↓reduceIte, zero_add] at h
    exact h
  have hcol01_orth : V 0 0 * V 0 1 + V 1 0 * V 1 1 = 0 := by
    have h := congrFun (congrFun hVtV 0) 1
    have h01 : ((0 : Fin 2) = 1) ↔ False := by decide
    simp only [matMul, transpose, matId, finSum, Fin.isValue,
      Fin.last, h01, ↓reduceIte, zero_add] at h
    exact h
  have hr_sq : r 0 * r 0 + r 1 * r 1 = 1 := by
    have h := hr
    simp only [finSum, Fin.last, zero_add] at h
    exact h
  have hc0_mem := (dyadic_unit_circle_finite_octagon (V 0 0) (V 1 0)).mp hcol0_sq
  have hc1_mem := (dyadic_unit_circle_finite_octagon (V 0 1) (V 1 1)).mp hcol1_sq
  have hrv_mem := (dyadic_unit_circle_finite_octagon (r 0) (r 1)).mp hr_sq
  unfold octagonUnitVecs at hc0_mem hc1_mem hrv_mem
  rw [List.mem_map] at hc0_mem hc1_mem hrv_mem
  obtain ⟨c0, hc0_in, hc0_eq⟩ := hc0_mem
  obtain ⟨c1, hc1_in, hc1_eq⟩ := hc1_mem
  obtain ⟨rv, hrv_in, hrv_eq⟩ := hrv_mem
  have hV00 : V 0 0 = DyadicQ.mk c0.1 := (Prod.mk.inj hc0_eq).1.symm
  have hV10 : V 1 0 = DyadicQ.mk c0.2 := (Prod.mk.inj hc0_eq).2.symm
  have hV01 : V 0 1 = DyadicQ.mk c1.1 := (Prod.mk.inj hc1_eq).1.symm
  have hV11 : V 1 1 = DyadicQ.mk c1.2 := (Prod.mk.inj hc1_eq).2.symm
  have hr0 : r 0 = DyadicQ.mk rv.1 := (Prod.mk.inj hrv_eq).1.symm
  have hr1 : r 1 = DyadicQ.mk rv.2 := (Prod.mk.inj hrv_eq).2.symm
  have horth_dy : Dyadic.add (Dyadic.mul c0.1 c1.1) (Dyadic.mul c0.2 c1.2) ≈ Dyadic.zero := by
    rw [hV00, hV01, hV10, hV11] at hcol01_orth
    exact (DyadicQ.mk_eq_mk_iff _ _).mp hcol01_orth
  have hV_eq : V = DyadicQ.matMk (mat2FromColsDyadic c0 c1) := by
    funext i j
    refine Fin.cases ?_ ?_ i
    · refine Fin.cases ?_ ?_ j
      · exact hV00
      · intro j'; refine Fin.cases ?_ ?_ j'
        · exact hV01
        · intro j''; exact Fin.elim0 j''
    · intro i'; refine Fin.cases ?_ ?_ i'
      · refine Fin.cases ?_ ?_ j
        · exact hV10
        · intro j'; refine Fin.cases ?_ ?_ j'
          · exact hV11
          · intro j''; exact Fin.elim0 j''
      · intro i''; exact Fin.elim0 i''
  have hr_eq : r = (fun l => DyadicQ.mk (vec2FromPairDyadic rv l)) := by
    funext l
    refine Fin.cases ?_ ?_ l
    · exact hr0
    · intro l'; refine Fin.cases ?_ ?_ l'
      · exact hr1
      · intro l''; exact Fin.elim0 l''
  rw [hV_eq, hr_eq, ← matMk_householderLiftDyadic, ← mk_deficitM4Dyadic, ← mk_deficitM4Dyadic]
  rcases o2_octagon_slice_decide c0 hc0_in c1 hc1_in rv hrv_in horth_dy with hlt | heq
  · exact Or.inl hlt
  · exact Or.inr ((DyadicQ.mk_eq_mk_iff _ _).mpr heq)

/-! #### Multi-Vertex Degree-8 Crown `Δ_{8,(3,1)}` Positivstellensatz SOS on Continuous `S^1` -/

section CrownSOS

/-- Entrywise (Hadamard) cube `U^{(3)}_{i,j} = U_{i,j}^3`. -/
def hadamardCube {m : Nat} {R : Type} [CommRingOps R] (U : Mat m m R) : Mat m m R :=
  fun i j => U i j * U i j * U i j

/-- Multi-vertex degree-8 bipartite crown deficit `Δ_{8,(3,1)}(U) = m - Tr((U^{(3)} U^T)^2)`. -/
def deficitCrown8 {m : Nat} {R : Type} [CommRingOps R] (U : Mat m m R) : R :=
  let M := matMul (hadamardCube U) (transpose U)
  natCast m - matTrace (matMul M M)

/-- Continuous `S^1` curve `r(c, s) = (c, s)` on `Fin 2`. -/
def circleVec2 {R : Type} (c s : R) : Fin 2 → R :=
  Fin.cases c (Fin.cases s (fun x => Fin.elim0 x))

/-- Symbolic `2 × 2` Hadamard matrix `[[h, h], [h, -h]]` where `2 * h^2 = 1`. -/
def symHadamard2 {R : Type} [CommRingOps R] (h : R) : Mat 2 2 R :=
  Fin.cases
    (Fin.cases h (Fin.cases h (fun x => Fin.elim0 x)))
    (Fin.cases (Fin.cases h (Fin.cases (-h) (fun x => Fin.elim0 x))) (fun x => Fin.elim0 x))

private def mkMat3 {R : Type}
    (a00 a01 a02 a10 a11 a12 a20 a21 a22 : R) : Mat 3 3 R :=
  Fin.cases
    (Fin.cases a00 (Fin.cases a01 (Fin.cases a02 (fun x => Fin.elim0 x))))
    (Fin.cases
      (Fin.cases a10 (Fin.cases a11 (Fin.cases a12 (fun x => Fin.elim0 x))))
      (Fin.cases
        (Fin.cases a20 (Fin.cases a21 (Fin.cases a22 (fun x => Fin.elim0 x))))
        (fun x => Fin.elim0 x)))

private theorem finSum2 {R : Type} [CommRingOps R] (f : Fin 2 → R) :
    finSum f = f 0 + f (0 : Fin 1).succ := by
  rw [finSum_succ, finSum_succ]
  have h0 : finSum (fun i : Fin 0 => f i.succ.succ) = 0 := rfl
  rw [h0, add_zero]

private theorem finSum3 {R : Type} [CommRingOps R] (f : Fin 3 → R) :
    finSum f = f 0 + f (0 : Fin 2).succ + f (0 : Fin 1).succ.succ := by
  rw [finSum_succ, finSum_succ, finSum_succ]
  have h0 : finSum (fun i : Fin 0 => f i.succ.succ.succ) = 0 := rfl
  rw [h0, add_zero, add_assoc]

private theorem householderLift_id2_eq_mkMat3 {R : Type} [CommRingOps R]
    (c s : R) (hcs : c * c + s * s = 1) :
    householderLift (matId 2) (circleVec2 c s) =
      mkMat3 0 c s c (s * s) (-c * s) s (-c * s) (c * c) := by
  have h1mc2 : 1 - c * c = s * s := by
    calc 1 - c * c = (c * c + s * s) - c * c := by rw [hcs]
      _ = s * s := by poly_ring_r
  have h1ms2 : 1 - s * s = c * c := by
    calc 1 - s * s = (c * c + s * s) - s * s := by rw [hcs]
      _ = c * c := by poly_ring_r
  have h01 : ((0 : Fin 2) = (0 : Fin 1).succ) ↔ False := by decide
  have h10 : (((0 : Fin 1).succ : Fin 2) = 0) ↔ False := by decide
  funext a b
  refine Fin.cases ?_ (fun a1 => Fin.cases ?_ (fun a2 => Fin.cases ?_ (fun x => Fin.elim0 x) a2) a1) a <;>
    refine Fin.cases ?_ (fun b1 => Fin.cases ?_ (fun b2 => Fin.cases ?_ (fun x => Fin.elim0 x) b2) b1) b <;>
    simp only [householderLift_zero_zero, householderLift_zero_succ, householderLift_succ_zero,
      householderLift_succ_succ, matVec, matId, circleVec2, mkMat3, finSum2,
      Fin.cases_zero, Fin.cases_succ, h01, h10, ↓reduceIte] <;>
    (try poly_ring_r)
  · calc (1 : R) - (1 * c + 0 * s) * c = 1 - c * c := by poly_ring_r
      _ = s * s := h1mc2
  · calc (1 : R) - (0 * c + 1 * s) * s = 1 - s * s := by poly_ring_r
      _ = c * c := h1ms2

private theorem householderLift_hadamard2_eq_mkMat3 {R : Type} [CommRingOps R]
    (c s h : R) (hcs : c * c + s * s = 1) :
    householderLift (symHadamard2 h) (circleVec2 c s) =
      mkMat3 0 c s
        (h * (c + s)) (h * s * (s - c)) (h * c * (c - s))
        (h * (c - s)) (h * s * (s + c)) (-h * c * (c + s)) := by
  have h1mc2 : 1 - c * c = s * s := by
    calc 1 - c * c = (c * c + s * s) - c * c := by rw [hcs]
      _ = s * s := by poly_ring_r
  have h1ms2 : 1 - s * s = c * c := by
    calc 1 - s * s = (c * c + s * s) - s * s := by rw [hcs]
      _ = c * c := by poly_ring_r
  funext a b
  refine Fin.cases ?_ (fun a1 => Fin.cases ?_ (fun a2 => Fin.cases ?_ (fun x => Fin.elim0 x) a2) a1) a <;>
    refine Fin.cases ?_ (fun b1 => Fin.cases ?_ (fun b2 => Fin.cases ?_ (fun x => Fin.elim0 x) b2) b1) b <;>
    simp only [householderLift_zero_zero, householderLift_zero_succ, householderLift_succ_zero,
      householderLift_succ_succ, matVec, symHadamard2, circleVec2, mkMat3, finSum2,
      Fin.cases_zero, Fin.cases_succ] <;>
    (try poly_ring_r)
  · calc h - (h * c + h * s) * c = h * (1 - c * c) - h * c * s := by poly_ring_r
      _ = h * (s * s) - h * c * s := by rw [h1mc2]
      _ = h * s * (s - c) := by poly_ring_r
  · calc h - (h * c + h * s) * s = h * (1 - s * s) - h * c * s := by poly_ring_r
      _ = h * (c * c) - h * c * s := by rw [h1ms2]
      _ = h * c * (c - s) := by poly_ring_r
  · calc h - (h * c + -h * s) * c = h * (1 - c * c) + h * c * s := by poly_ring_r
      _ = h * (s * s) + h * c * s := by rw [h1mc2]
      _ = h * s * (s + c) := by poly_ring_r
  · calc -h - (h * c + -h * s) * s = -h * (1 - s * s) - h * c * s := by poly_ring_r
      _ = -h * (c * c) - h * c * s := by rw [h1ms2]
      _ = -h * c * (c + s) := by poly_ring_r

set_option maxRecDepth 16384 in
/-- Even on `V = H_2`, single-entry `deficitM4` FAILS along continuous `S^1` (`0 < z^2 < 1`
    with `z = 2 c s`): `4 * (deficitM4 (householderLift H_2 (c, s)) - deficitM4 H_2) = -z^2 (1 - z^2)`! -/
theorem deficitM4_hadamard2_continuous_circle_fails {R : Type} [CommRingOps R]
    (c s h : R) (hcs : c * c + s * s = 1) (hh : intCast 2 * (h * h) = 1) :
    let H2 := symHadamard2 h
    let r := circleVec2 c s
    let z := intCast 2 * c * s
    intCast 4 * (deficitM4 (householderLift H2 r) - deficitM4 H2) =
      -(z * z) * (1 - z * z) := by
  intro H2 r z
  rw [householderLift_hadamard2_eq_mkMat3 c s h hcs]
  have hu0 : (c * c) + (s * s) - 1 = 0 := by rw [hcs, sub_self]
  have hw0 : intCast 2 * (h * h) - 1 = 0 := by rw [hh, sub_self]
  let u := c * c
  let v := s * s
  let w := h * h
  let Qu : R :=
    intCast (-8) + intCast (-8) * v + intCast (-2) * npow v 2 + intCast (-2) * npow v 3 +
    intCast (-8) * u + intCast (-8) * u * v + intCast (-10) * u * npow v 2 +
    intCast (-2) * npow u 2 + intCast (-10) * npow u 2 * v + intCast (-2) * npow u 3
  let Qw : R :=
    intCast 4 + intCast 8 * w + intCast (-2) * npow v 2 + intCast (-4) * npow v 2 * w +
    intCast (-2) * npow v 4 + intCast (-4) * npow v 4 * w + intCast (-12) * u * v +
    intCast (-24) * u * v * w + intCast (-12) * u * npow v 3 +
    intCast (-24) * u * npow v 3 * w + intCast (-2) * npow u 2 + intCast (-4) * npow u 2 * w +
    intCast (-4) * npow u 2 * npow v 2 + intCast (-8) * npow u 2 * npow v 2 * w +
    intCast (-12) * npow u 3 * v + intCast (-24) * npow u 3 * v * w +
    intCast (-2) * npow u 4 + intCast (-4) * npow u 4 * w
  have hexp_lhs : intCast 4 * (deficitM4
      (mkMat3 0 c s (h * (c + s)) (h * s * (s - c)) (h * c * (c - s))
        (h * (c - s)) (h * s * (s + c)) (-h * c * (c + s))) - deficitM4 H2) =
      -(z * z) * (1 - z * z) + (u + v - 1) * Qu + (intCast 2 * w - 1) * Qw := by
    unfold deficitM4 motifM4 mkMat3 H2 symHadamard2
    simp only [finSum3, finSum2, Fin.cases_zero, Fin.cases_succ]
    dsimp only [z, u, v, w, Qu, Qw]
    poly_ring_r
  rw [hexp_lhs]
  have hu0' : u + v - 1 = 0 := hu0
  have hw0' : intCast 2 * w - 1 = 0 := hw0
  rw [hu0', hw0']
  poly_ring_r

set_option maxRecDepth 16384 in
/-- Exact Positivstellensatz Sum-of-Squares for `Δ_{8,(3,1)}` on `I_2` along ALL continuous
    `(c, s)` with `c^2 + s^2 = 1` (`z = 2 c s`):
    `64 * (Δ_{8,(3,1)}(U(I_2, r)) - Δ_{8,(3,1)}(I_2))`
    `= z^2 * (64 + (16 - 7 z^2)^2 + 11 z^4 + 4 z^4 (1 - z^2))`! -/
theorem deficitCrown8_id2_sos {R : Type} [CommRingOps R]
    (c s : R) (hcs : c * c + s * s = 1) :
    let I2 : Mat 2 2 R := matId 2
    let r := circleVec2 c s
    let z := intCast 2 * c * s
    let z2 := z * z
    let z4 := z2 * z2
    intCast 64 * (deficitCrown8 (householderLift I2 r) - deficitCrown8 I2) =
      z2 * (intCast 64 + (intCast 16 - intCast 7 * z2) * (intCast 16 - intCast 7 * z2) +
        intCast 11 * z4 + intCast 4 * z4 * (1 - z2)) := by
  intro I2 r z z2 z4
  rw [householderLift_id2_eq_mkMat3 c s hcs]
  have hu0 : (c * c) + (s * s) - 1 = 0 := by rw [hcs, sub_self]
  let u := c * c
  let v := s * s
  let Qu : R :=
    intCast (-192) + intCast (-192) * v + intCast (-192) * npow v 2 +
    intCast (-192) * npow v 3 + intCast (-64) * npow v 4 + intCast (-64) * npow v 5 +
    intCast (-64) * npow v 6 + intCast (-64) * npow v 7 + intCast (-192) * u +
    intCast 896 * u * v + intCast 704 * u * npow v 2 + intCast 512 * u * npow v 3 +
    intCast 448 * u * npow v 4 + intCast 128 * u * npow v 5 + intCast 64 * u * npow v 6 +
    intCast (-192) * npow u 2 + intCast 704 * npow u 2 * v +
    intCast (-1920) * npow u 2 * npow v 2 + intCast (-1408) * npow u 2 * npow v 3 +
    intCast (-448) * npow u 2 * npow v 4 + intCast (-320) * npow u 2 * npow v 5 +
    intCast (-192) * npow u 3 + intCast 512 * npow u 3 * v +
    intCast (-1408) * npow u 3 * npow v 2 + intCast 768 * npow u 3 * npow v 3 +
    intCast 320 * npow u 3 * npow v 4 + intCast (-64) * npow u 4 +
    intCast 448 * npow u 4 * v + intCast (-448) * npow u 4 * npow v 2 +
    intCast 320 * npow u 4 * npow v 3 + intCast (-64) * npow u 5 +
    intCast 128 * npow u 5 * v + intCast (-320) * npow u 5 * npow v 2 +
    intCast (-64) * npow u 6 + intCast 64 * npow u 6 * v + intCast (-64) * npow u 7
  have h01 : ((0 : Fin 2) = (0 : Fin 1).succ) ↔ False := by decide
  have h10 : (((0 : Fin 1).succ : Fin 2) = 0) ↔ False := by decide
  have hexp_lhs : intCast 64 * (deficitCrown8
      (mkMat3 0 c s c (s * s) (-c * s) s (-c * s) (c * c)) - deficitCrown8 I2) =
      z2 * (intCast 64 + (intCast 16 - intCast 7 * z2) * (intCast 16 - intCast 7 * z2) +
        intCast 11 * z4 + intCast 4 * z4 * (1 - z2)) + (u + v - 1) * Qu := by
    unfold deficitCrown8 matTrace matMul transpose hadamardCube mkMat3 I2 matId
    simp only [finSum3, finSum2, Fin.cases_zero, Fin.cases_succ, h01, h10, ↓reduceIte]
    dsimp only [z, z2, z4, u, v, Qu]
    poly_ring_r
  rw [hexp_lhs]
  have hu0' : u + v - 1 = 0 := hu0
  rw [hu0']
  poly_ring_r

set_option maxRecDepth 16384 in
/-- Exact Positivstellensatz Sum-of-Squares for `Δ_{8,(3,1)}` on `H_2` along ALL continuous
    `(c, s)` with `c^2 + s^2 = 1` and `2 * h^2 = 1` (`z = 2 c s`):
    `64 * (Δ_{8,(3,1)}(U(H_2, r)) - Δ_{8,(3,1)}(H_2))`
    `= z^2 * (1 - z^2) * ((2 z^2 - 1)^2 + 63)`! -/
theorem deficitCrown8_hadamard2_sos {R : Type} [CommRingOps R]
    (c s h : R) (hcs : c * c + s * s = 1) (hh : intCast 2 * (h * h) = 1) :
    let H2 := symHadamard2 h
    let r := circleVec2 c s
    let z := intCast 2 * c * s
    let z2 := z * z
    intCast 64 * (deficitCrown8 (householderLift H2 r) - deficitCrown8 H2) =
      z2 * (1 - z2) * ((intCast 2 * z2 - 1) * (intCast 2 * z2 - 1) + intCast 63) := by
  intro H2 r z z2
  rw [householderLift_hadamard2_eq_mkMat3 c s h hcs]
  let UH := mkMat3 0 c s
    (h * (c + s)) (h * s * (s - c)) (h * c * (c - s))
    (h * (c - s)) (h * s * (s + c)) (-h * c * (c + s))
  let M := matMul (hadamardCube UH) (transpose UH)
  have hh4 : intCast 4 * ((h * h) * (h * h)) = 1 := by
    calc intCast 4 * ((h * h) * (h * h))
        = (intCast 2 * (h * h)) * (intCast 2 * (h * h)) := by poly_ring_r
      _ = 1 := by rw [hh]; poly_ring_r
  let m00 : R := intCast 4 * npow s 4 + intCast 4 * npow c 4
  let m01 : R := intCast (-4) * c * npow s 4 * h + intCast 4 * npow c 2 * npow s 3 * h +
    intCast 4 * npow c 3 * npow s 2 * h + intCast (-4) * npow c 4 * s * h
  let m02 : R := intCast (-4) * c * npow s 4 * h + intCast (-4) * npow c 2 * npow s 3 * h +
    intCast 4 * npow c 3 * npow s 2 * h + intCast 4 * npow c 4 * s * h
  let m10 : R := intCast 2 * c * npow s 6 * h + intCast (-6) * npow c 2 * npow s 5 * h +
    intCast 4 * npow c 3 * npow s 4 * h + intCast 4 * npow c 4 * npow s 3 * h +
    intCast (-6) * npow c 5 * npow s 2 * h + intCast 2 * npow c 6 * s * h
  let m20 : R := intCast 2 * c * npow s 6 * h + intCast 6 * npow c 2 * npow s 5 * h +
    intCast 4 * npow c 3 * npow s 4 * h + intCast (-4) * npow c 4 * npow s 3 * h +
    intCast (-6) * npow c 5 * npow s 2 * h + intCast (-2) * npow c 6 * s * h
  let m11 : R := npow s 4 + npow s 8 + intCast 4 * c * npow s 3 + intCast (-4) * c * npow s 7 +
    intCast 6 * npow c 2 * npow s 2 + intCast 6 * npow c 2 * npow s 6 +
    intCast 4 * npow c 3 * s + intCast (-4) * npow c 3 * npow s 5 + npow c 4 +
    intCast 2 * npow c 4 * npow s 4 + intCast (-4) * npow c 5 * npow s 3 +
    intCast 6 * npow c 6 * npow s 2 + intCast (-4) * npow c 7 * s + npow c 8
  let m12 : R := -npow s 4 + npow s 8 + intCast (-2) * c * npow s 3 +
    intCast (-2) * c * npow s 7 + intCast 2 * npow c 3 * s + intCast 2 * npow c 3 * npow s 5 +
    npow c 4 + intCast (-2) * npow c 5 * npow s 3 + intCast 2 * npow c 7 * s - npow c 8
  let m21 : R := -npow s 4 + npow s 8 + intCast 2 * c * npow s 3 +
    intCast 2 * c * npow s 7 + intCast (-2) * npow c 3 * s + intCast (-2) * npow c 3 * npow s 5 +
    npow c 4 + intCast 2 * npow c 5 * npow s 3 + intCast (-2) * npow c 7 * s - npow c 8
  let m22 : R := npow s 4 + npow s 8 + intCast (-4) * c * npow s 3 + intCast 4 * c * npow s 7 +
    intCast 6 * npow c 2 * npow s 2 + intCast 6 * npow c 2 * npow s 6 +
    intCast (-4) * npow c 3 * s + intCast 4 * npow c 3 * npow s 5 + npow c 4 +
    intCast 2 * npow c 4 * npow s 4 + intCast 4 * npow c 5 * npow s 3 +
    intCast 6 * npow c 6 * npow s 2 + intCast 4 * npow c 7 * s + npow c 8
  have hm00 : intCast 4 * M 0 0 = m00 := by
    dsimp only [M, matMul, transpose, hadamardCube, UH, mkMat3, m00]
    simp only [finSum3, Fin.cases_zero, Fin.cases_succ]; poly_ring_r
  have hm01 : intCast 4 * M 0 (0 : Fin 2).succ = m01 := by
    dsimp only [M, matMul, transpose, hadamardCube, UH, mkMat3, m01]
    simp only [finSum3, Fin.cases_zero, Fin.cases_succ]; poly_ring_r
  have hm02 : intCast 4 * M 0 (0 : Fin 1).succ.succ = m02 := by
    dsimp only [M, matMul, transpose, hadamardCube, UH, mkMat3, m02]
    simp only [finSum3, Fin.cases_zero, Fin.cases_succ]; poly_ring_r
  have hm10 : intCast 4 * M (0 : Fin 2).succ 0 = m10 := by
    dsimp only [M, matMul, transpose, hadamardCube, UH, mkMat3]
    simp only [finSum3, Fin.cases_zero, Fin.cases_succ]
    calc intCast 4 * _ = (intCast 2 * (h * h)) * m10 := by dsimp only [m10]; poly_ring_r
      _ = m10 := by rw [hh, one_mul]
  have hm20 : intCast 4 * M (0 : Fin 1).succ.succ 0 = m20 := by
    dsimp only [M, matMul, transpose, hadamardCube, UH, mkMat3]
    simp only [finSum3, Fin.cases_zero, Fin.cases_succ]
    calc intCast 4 * _ = (intCast 2 * (h * h)) * m20 := by dsimp only [m20]; poly_ring_r
      _ = m20 := by rw [hh, one_mul]
  have hm11 : intCast 4 * M (0 : Fin 2).succ (0 : Fin 2).succ = m11 := by
    dsimp only [M, matMul, transpose, hadamardCube, UH, mkMat3]
    simp only [finSum3, Fin.cases_zero, Fin.cases_succ]
    calc intCast 4 * _ = (intCast 4 * ((h * h) * (h * h))) * m11 := by dsimp only [m11]; poly_ring_r
      _ = m11 := by rw [hh4, one_mul]
  have hm12 : intCast 4 * M (0 : Fin 2).succ (0 : Fin 1).succ.succ = m12 := by
    dsimp only [M, matMul, transpose, hadamardCube, UH, mkMat3]
    simp only [finSum3, Fin.cases_zero, Fin.cases_succ]
    calc intCast 4 * _ = (intCast 4 * ((h * h) * (h * h))) * m12 := by dsimp only [m12]; poly_ring_r
      _ = m12 := by rw [hh4, one_mul]
  have hm21 : intCast 4 * M (0 : Fin 1).succ.succ (0 : Fin 2).succ = m21 := by
    dsimp only [M, matMul, transpose, hadamardCube, UH, mkMat3]
    simp only [finSum3, Fin.cases_zero, Fin.cases_succ]
    calc intCast 4 * _ = (intCast 4 * ((h * h) * (h * h))) * m21 := by dsimp only [m21]; poly_ring_r
      _ = m21 := by rw [hh4, one_mul]
  have hm22 : intCast 4 * M (0 : Fin 1).succ.succ (0 : Fin 1).succ.succ = m22 := by
    dsimp only [M, matMul, transpose, hadamardCube, UH, mkMat3]
    simp only [finSum3, Fin.cases_zero, Fin.cases_succ]
    calc intCast 4 * _ = (intCast 4 * ((h * h) * (h * h))) * m22 := by dsimp only [m22]; poly_ring_r
      _ = m22 := by rw [hh4, one_mul]
  have hdH2 : intCast 64 * deficitCrown8 H2 = intCast 96 := by
    unfold deficitCrown8 matTrace matMul transpose hadamardCube H2 symHadamard2
    simp only [finSum2, Fin.cases_zero, Fin.cases_succ]
    calc intCast 64 * _
        = intCast 128 - intCast 32 * (intCast 4 * ((h * h) * (h * h))) *
            (intCast 4 * ((h * h) * (h * h))) := by poly_ring_r
      _ = intCast 96 := by rw [hh4]; poly_ring_r
  have hdUH : intCast 64 * deficitCrown8 UH =
      intCast 192 - intCast 4 * (m00 * m00 + m01 * m10 + m02 * m20 +
        m10 * m01 + m11 * m11 + m12 * m21 + m20 * m02 + m21 * m12 + m22 * m22) := by
    change intCast 64 * (natCast 3 - matTrace (matMul M M)) = _
    unfold matTrace matMul
    simp only [finSum3]
    have hprod : ∀ x y : R, intCast 64 * (x * y) = intCast 4 * ((intCast 4 * x) * (intCast 4 * y)) :=
      fun x y => by poly_ring_r
    calc intCast 64 * _
        = intCast 192 - (intCast 64 * (M 0 0 * M 0 0) +
            intCast 64 * (M 0 (0 : Fin 2).succ * M (0 : Fin 2).succ 0) +
            intCast 64 * (M 0 (0 : Fin 1).succ.succ * M (0 : Fin 1).succ.succ 0) +
            intCast 64 * (M (0 : Fin 2).succ 0 * M 0 (0 : Fin 2).succ) +
            intCast 64 * (M (0 : Fin 2).succ (0 : Fin 2).succ * M (0 : Fin 2).succ (0 : Fin 2).succ) +
            intCast 64 * (M (0 : Fin 2).succ (0 : Fin 1).succ.succ * M (0 : Fin 1).succ.succ (0 : Fin 2).succ) +
            intCast 64 * (M (0 : Fin 1).succ.succ 0 * M 0 (0 : Fin 1).succ.succ) +
            intCast 64 * (M (0 : Fin 1).succ.succ (0 : Fin 2).succ * M (0 : Fin 2).succ (0 : Fin 1).succ.succ) +
            intCast 64 * (M (0 : Fin 1).succ.succ (0 : Fin 1).succ.succ * M (0 : Fin 1).succ.succ (0 : Fin 1).succ.succ)) := by
          poly_ring_r
      _ = _ := by
          simp only [hprod, hm00, hm01, hm02, hm10, hm20, hm11, hm12, hm21, hm22]
          poly_ring_r
  have hu0 : (c * c) + (s * s) - 1 = 0 := by rw [hcs, sub_self]
  have hw0 : intCast 2 * (h * h) - 1 = 0 := by rw [hh, sub_self]
  let u := c * c
  let v := s * s
  let w := h * h
  let Qu : R :=
    intCast (-96) + intCast (-96) * v + intCast (-96) * npow v 2 +
    intCast (-96) * npow v 3 + intCast (-16) * npow v 4 + intCast (-16) * npow v 5 +
    intCast (-16) * npow v 6 + intCast (-16) * npow v 7 + intCast (-96) * u +
    intCast 64 * u * v + intCast (-32) * u * npow v 2 + intCast 64 * u * npow v 3 +
    intCast 48 * u * npow v 4 + intCast (-160) * u * npow v 5 + intCast (-176) * u * npow v 6 +
    intCast (-96) * npow u 2 + intCast (-32) * npow u 2 * v +
    intCast (-416) * npow u 2 * npow v 2 + intCast (-352) * npow u 2 * npow v 3 +
    intCast (-304) * npow u 2 * npow v 4 + intCast (-464) * npow u 2 * npow v 5 +
    intCast (-96) * npow u 3 + intCast 64 * npow u 3 * v +
    intCast (-352) * npow u 3 * npow v 2 + intCast 192 * npow u 3 * npow v 3 +
    intCast (-112) * npow u 3 * npow v 4 + intCast (-16) * npow u 4 +
    intCast 48 * npow u 4 * v + intCast (-304) * npow u 4 * npow v 2 +
    intCast (-112) * npow u 4 * npow v 3 + intCast (-16) * npow u 5 +
    intCast (-160) * npow u 5 * v + intCast (-464) * npow u 5 * npow v 2 +
    intCast (-16) * npow u 6 + intCast (-176) * npow u 6 * v + intCast (-16) * npow u 7
  let Qw : R :=
    intCast 64 * u * npow v 5 + intCast 256 * npow u 2 * npow v 4 +
    intCast (-640) * npow u 3 * npow v 3 + intCast 256 * npow u 4 * npow v 2 +
    intCast 64 * npow u 5 * v
  change intCast 64 * (deficitCrown8 UH - deficitCrown8 H2) = _
  rw [mul_sub, hdUH, hdH2]
  have hexp_final : (intCast 192 - intCast 4 * (m00 * m00 + m01 * m10 + m02 * m20 +
        m10 * m01 + m11 * m11 + m12 * m21 + m20 * m02 + m21 * m12 + m22 * m22)) - intCast 96 =
      z2 * (1 - z2) * ((intCast 2 * z2 - 1) * (intCast 2 * z2 - 1) + intCast 63) +
        (u + v - 1) * Qu + (intCast 2 * w - 1) * Qw := by
    dsimp only [m00, m01, m02, m10, m20, m11, m12, m21, m22, z, z2, u, v, w, Qu, Qw]
    poly_ring_r
  rw [hexp_final]
  have hu0' : u + v - 1 = 0 := hu0
  have hw0' : intCast 2 * w - 1 = 0 := hw0
  rw [hu0', hw0']
  poly_ring_r

end CrownSOS

/-! ### Section 3: Non-Archimedean (`sqrt(2)`-Adic) Minor Valuation Monotone `V_{sqrt(2)}(U)` -/

/-! #### Ultrametric Subadditivity and Submultiplicativity of `Dyadic.sde` -/

namespace Dyadic

theorem IsIntegral.zero_mem : IsIntegral zero :=
  ⟨0, 0, equiv_refl _⟩

theorem IsIntegral.neg_mem {x : Dyadic} (hx : IsIntegral x) : IsIntegral (neg x) := by
  obtain ⟨a, b, hab⟩ := hx
  exact ⟨-a, -b, neg_congr hab⟩

theorem IsIntegral.add_mem {x y : Dyadic} (hx : IsIntegral x) (hy : IsIntegral y) :
    IsIntegral (add x y) := by
  obtain ⟨a1, b1, h1⟩ := hx
  obtain ⟨a2, b2, h2⟩ := hy
  refine ⟨a1 + a2, b1 + b2, equiv_trans (add_congr h1 h2) ?_⟩
  constructor <;> simp only [add, Nat.le_refl, ↓reduceIte, Nat.sub_self, pow2Int_zero] <;>
    poly_ring_r

theorem IsIntegral.sub_mem {x y : Dyadic} (hx : IsIntegral x) (hy : IsIntegral y) :
    IsIntegral (sub x y) :=
  hx.add_mem hy.neg_mem

theorem IsIntegral.mul_mem {x y : Dyadic} (hx : IsIntegral x) (hy : IsIntegral y) :
    IsIntegral (mul x y) := by
  obtain ⟨a1, b1, h1⟩ := hx
  obtain ⟨a2, b2, h2⟩ := hy
  exact ⟨a1 * a2 + 2 * b1 * b2, a1 * b2 + b1 * a2, mul_congr h1 h2⟩

theorem sqrt2Pow_add (m n : Nat) : sqrt2Pow (m + n) ≈ mul (sqrt2Pow m) (sqrt2Pow n) := by
  induction m with
  | zero =>
      rw [Nat.zero_add, sqrt2Pow_zero]
      exact equiv_symm (one_mul (sqrt2Pow n))
  | succ m ih =>
      rw [Nat.succ_add]
      calc sqrt2Pow (m + n + 1)
          ≈ mul sqrt2 (sqrt2Pow (m + n)) := sqrt2Pow_succ (m + n)
        _ ≈ mul sqrt2 (mul (sqrt2Pow m) (sqrt2Pow n)) := mul_congr (equiv_refl _) ih
        _ ≈ mul (mul sqrt2 (sqrt2Pow m)) (sqrt2Pow n) := equiv_symm (mul_assoc _ _ _)
        _ ≈ mul (sqrt2Pow (m + 1)) (sqrt2Pow n) :=
            mul_congr (equiv_symm (sqrt2Pow_succ m)) (equiv_refl _)

/-- Ultrametric inequality for `sde` under addition:
    `sde (x + y) ≤ max (sde x) (sde y)`. -/
theorem sde_add_le_max (x y : Dyadic) : sde (add x y) ≤ max (sde x) (sde y) := by
  rw [← sde_spec]
  have hx : IsIntegral (mul (sqrt2Pow (max (sde x) (sde y))) x) :=
    (sde_spec x _).mpr (Nat.le_max_left _ _)
  have hy : IsIntegral (mul (sqrt2Pow (max (sde x) (sde y))) y) :=
    (sde_spec y _).mpr (Nat.le_max_right _ _)
  exact IsIntegral.congr (equiv_symm (left_distrib _ _ _)) (hx.add_mem hy)

theorem sde_neg (x : Dyadic) : sde (neg x) = sde x := by
  have hle : ∀ z : Dyadic, sde (neg z) ≤ sde z := by
    intro z
    rw [← sde_spec]
    have hz := isIntegral_sqrt2Pow_sde_mul z
    have heq : neg (mul (sqrt2Pow (sde z)) z) ≈ mul (sqrt2Pow (sde z)) (neg z) := by
      dyadic_ring
    exact IsIntegral.congr heq hz.neg_mem
  have hnn : neg (neg x) = x := by
    cases x; simp [neg, Int.neg_neg]
  have hle2 := hle (neg x)
  rw [hnn] at hle2
  exact Nat.le_antisymm (hle x) hle2

/-- Ultrametric inequality for `sde` under subtraction:
    `sde (x - y) ≤ max (sde x) (sde y)`. -/
theorem sde_sub_le_max (x y : Dyadic) : sde (sub x y) ≤ max (sde x) (sde y) := by
  unfold sub
  rw [← sde_neg y]
  exact sde_add_le_max x (neg y)

/-- Subadditivity of `sde` under multiplication:
    `sde (x * y) ≤ sde x + sde y`. -/
theorem sde_mul_le_add (x y : Dyadic) : sde (mul x y) ≤ sde x + sde y := by
  rw [← sde_spec]
  have hx := isIntegral_sqrt2Pow_sde_mul x
  have hy := isIntegral_sqrt2Pow_sde_mul y
  have heq : mul (mul (sqrt2Pow (sde x)) x) (mul (sqrt2Pow (sde y)) y) ≈
      mul (sqrt2Pow (sde x + sde y)) (mul x y) := by
    refine equiv_trans ?_ (mul_congr (equiv_symm (sqrt2Pow_add (sde x) (sde y))) (equiv_refl _))
    dyadic_ring
  exact IsIntegral.congr heq (hx.mul_mem hy)

end Dyadic

/-! #### Laplace Determinant `matDet`, Submatrices `subMat`, & Rank-1 Border Identity -/

/-- Order-preserving injection `Fin n → Fin (n + 1)` skipping index `c`. -/
def skipIdx {n : Nat} (c : Fin (n + 1)) (i : Fin n) : Fin (n + 1) :=
  if i.val < c.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩

/-- Alternating sign `(-1)^k` in any ring with `One` and `Neg`. -/
def altSign {R : Type} [One R] [Neg R] (k : Nat) : R :=
  if k % 2 = 0 then 1 else -1

/-- Delete row `r0` and column `c0` from an `(n + 1) × (n + 1)` matrix. -/
def eraseRowCol {n : Nat} {R : Type} (M : Mat (n + 1) (n + 1) R) (r0 c0 : Fin (n + 1)) :
    Mat n n R :=
  fun i j => M (skipIdx r0 i) (skipIdx c0 j)

/-- Laplace determinant along row `0` (defined with minimal operations so it applies directly to
    both `CommRingOps R` and `Dyadic`). -/
def matDet {R : Type} [Zero R] [One R] [Add R] [Neg R] [Mul R] : {n : Nat} → Mat n n R → R
  | 0, _ => 1
  | n + 1, M => finSum (fun j : Fin (n + 1) => altSign j.val * M 0 j * matDet (eraseRowCol M 0 j))

/-- Extract the `d × d` submatrix indexed by `rowMap, colMap : Fin d → Fin m`. -/
def subMat {d m : Nat} {R : Type} (U : Mat m m R) (rowMap colMap : Fin d → Fin m) : Mat d d R :=
  fun i j => U (rowMap i) (colMap j)

/-- Rank-1 bordered `(d + 1) × (d + 1)` matrix `[[0, r^T], [c, W]]`. -/
def borderRank1 {d : Nat} {R : Type} [Zero R] (r c : Fin d → R) (W : Mat d d R) :
    Mat (d + 1) (d + 1) R :=
  Fin.cases (Fin.cases 0 r) (fun i => Fin.cases (c i) (fun j => W i j))

section DetIdentities

variable {R : Type} [CommRingOps R]

@[simp] theorem skipIdx_zero {n : Nat} (i : Fin n) : skipIdx 0 i = i.succ := by
  unfold skipIdx
  simp
  rfl

@[simp] theorem skipIdx_succ_zero {n : Nat} (c : Fin (n + 1)) : skipIdx c.succ 0 = 0 := by
  unfold skipIdx
  simp

@[simp] theorem skipIdx_succ_succ {n : Nat} (c : Fin (n + 1)) (i : Fin n) :
    skipIdx c.succ i.succ = (skipIdx c i).succ := by
  unfold skipIdx
  have hiff : (i.succ.val < c.succ.val) ↔ (i.val < c.val) := by simp
  by_cases h : i.val < c.val
  · have hs : i.succ.val < c.succ.val := hiff.mpr h
    simp only [h, hs, ↓reduceIte]; rfl
  · have hs : ¬ i.succ.val < c.succ.val := fun hc => h (hiff.mp hc)
    simp only [h, hs, ↓reduceIte]; rfl

@[simp] theorem matDet_zero (M : Mat 0 0 R) : matDet M = 1 := rfl

theorem matDet_one (M : Mat 1 1 R) : matDet M = M 0 0 := by
  simp only [matDet, finSum, Fin.last_zero]
  change 0 + (1 * M 0 0 * 1) = M 0 0
  poly_ring_r

theorem matDet_two (M : Mat 2 2 R) : matDet M = M 0 0 * M 1 1 - M 0 1 * M 1 0 := by
  conv => lhs; unfold matDet
  rw [finSum_succ, finSum_succ]
  have hf0 : finSum (fun i : Fin 0 =>
      altSign (i.succ.succ).val * M 0 i.succ.succ * matDet (eraseRowCol M 0 i.succ.succ)) = 0 := rfl
  rw [hf0, add_zero, matDet_one, matDet_one]
  have he0 : eraseRowCol M 0 0 0 0 = M 1 1 := rfl
  have he1 : eraseRowCol M 0 1 0 0 = M 1 0 := rfl
  have hs01 : ((0 : Fin 1).succ : Fin 2) = 1 := rfl
  simp only [hs01, he0, he1]
  change 1 * M 0 0 * M 1 1 + -1 * M 0 1 * M 1 0 = M 0 0 * M 1 1 - M 0 1 * M 1 0
  poly_ring_r

/-- Dual second-index map pairing `(j, q)` with `(k = skipIdx j q, p = dualIdx j q)`
    so `{j, skipIdx j q} = {k, skipIdx k p}` as unordered 2-element subsets of `Fin (m + 1)`. -/
def dualIdx {m : Nat} (j : Fin (m + 1)) (q : Fin m) : Fin m :=
  if h : q.val < j.val then ⟨j.val - 1, by have := j.isLt; omega⟩
  else ⟨j.val, by have := q.isLt; omega⟩

private theorem skipIdx_dualIdx_left {m : Nat} (j : Fin (m + 1)) (q : Fin m) :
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

private theorem dualIdx_dualIdx {m : Nat} (j : Fin (m + 1)) (q : Fin m) :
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

private theorem dualIdx_lt_iff {m : Nat} (j : Fin (m + 1)) (q : Fin m) :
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

private theorem skipIdx_skipIdx_comm {m' : Nat} (j : Fin (m' + 2)) (q : Fin (m' + 1))
    (b : Fin m') :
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

private theorem altSign_succ (n : Nat) : (altSign (n + 1) : R) = -altSign n := by
  unfold altSign
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · have h1 : (n + 1) % 2 ≠ 0 := by omega
    simp only [h, h1, ↓reduceIte]
  · have h0 : n % 2 ≠ 0 := by omega
    have h1 : (n + 1) % 2 = 0 := by omega
    simp only [h0, h1, ↓reduceIte, neg_neg]

private theorem altSign_dual_pos {m : Nat} (j : Fin (m + 1)) (q : Fin m) :
    (altSign ((skipIdx j q).val + 1) * altSign ((dualIdx j q).val + 1) : R) =
      altSign j.val * altSign (q.val + 1) := by
  unfold skipIdx dualIdx
  by_cases h : q.val < j.val
  · simp only [h, ↓reduceIte, ↓reduceDIte]
    have hj : j.val - 1 + 1 = j.val := by omega
    rw [hj, mul_comm]
  · simp only [h, ↓reduceIte, ↓reduceDIte]
    rw [altSign_succ (q.val + 1), altSign_succ j.val]
    poly_ring_r

private theorem altSign_dual_anti {m : Nat} (j : Fin (m + 1)) (q : Fin m) :
    (altSign (skipIdx j q).val * altSign ((dualIdx j q).val + 1) : R) =
      -(altSign j.val * altSign (q.val + 1)) := by
  have h := altSign_dual_pos (R := R) j q
  rw [altSign_succ] at h
  calc (altSign (skipIdx j q).val : R) * altSign ((dualIdx j q).val + 1)
      = -(-(altSign (skipIdx j q).val : R) * altSign ((dualIdx j q).val + 1)) := by poly_ring_r
    _ = -(altSign j.val * altSign (q.val + 1)) := by rw [h]

/-- Reindexing a double sum over `Fin (m + 1) × Fin m` by the involution `(skipIdx j q, dualIdx j q)`. -/
private theorem finSum_double_dualInv {m : Nat} (G : Fin (m + 1) → Fin m → R) :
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

/-- Antisymmetric vanishing over any `CommRingOps R`: if `M (skipIdx j q) (dualIdx j q) = M j q`,
    then `sum_{j, q} (-1)^j (-1)^{q+1} r_j r_{skipIdx j q} M_{j,q} = 0`! -/
private theorem finSum_double_alt_vanish {m : Nat} (r : Fin (m + 1) → R)
    (M : Fin (m + 1) → Fin m → R)
    (hM : ∀ (j : Fin (m + 1)) (q : Fin m), M (skipIdx j q) (dualIdx j q) = M j q) :
    finSum (fun j : Fin (m + 1) => finSum (fun q : Fin m =>
      altSign j.val * altSign (q.val + 1) * r j * r (skipIdx j q) * M j q)) = 0 := by
  let term := fun (j : Fin (m + 1)) (q : Fin m) =>
    altSign j.val * altSign (q.val + 1) * r j * r (skipIdx j q) * M j q
  have hsplit : finSum (fun j => finSum (fun q => term j q)) =
      finSum (fun j => finSum (fun q => if q.val < j.val then term j q else 0)) +
      finSum (fun j => finSum (fun q => if ¬ (q.val < j.val) then term j q else 0)) := by
    rw [← finSum_add]
    apply finSum_congr; intro j
    rw [← finSum_add]
    apply finSum_congr; intro q
    by_cases hlt : q.val < j.val <;> simp [hlt, add_zero, zero_add]
  change finSum (fun j => finSum (fun q => term j q)) = 0
  rw [hsplit]
  rw [← finSum_double_dualInv (fun k p => if ¬ (p.val < k.val) then term k p else 0)]
  have hneg : ∀ (j : Fin (m + 1)) (q : Fin m),
      (if ¬ ((dualIdx j q).val < (skipIdx j q).val) then
         term (skipIdx j q) (dualIdx j q) else 0) =
      -(if q.val < j.val then term j q else 0) := by
    intro j q
    by_cases hlt : q.val < j.val
    · have hd : ¬ ((dualIdx j q).val < (skipIdx j q).val) :=
        fun hc => ((dualIdx_lt_iff j q).mp hc) hlt
      simp only [hlt, hd, ↓reduceIte]
      dsimp only [term]
      rw [skipIdx_dualIdx_left, hM j q]
      have hsgn := altSign_dual_anti (R := R) j q
      calc altSign (skipIdx j q).val * altSign ((dualIdx j q).val + 1) *
             r (skipIdx j q) * r j * M j q
          = (altSign (skipIdx j q).val * altSign ((dualIdx j q).val + 1)) *
            (r j * r (skipIdx j q) * M j q) := by poly_ring_r
        _ = -(altSign j.val * altSign (q.val + 1)) * (r j * r (skipIdx j q) * M j q) := by
              rw [hsgn]
        _ = -(altSign j.val * altSign (q.val + 1) * r j * r (skipIdx j q) * M j q) := by
              poly_ring_r
    · have hd : (dualIdx j q).val < (skipIdx j q).val := (dualIdx_lt_iff j q).mpr hlt
      have hnd : ¬ ¬ ((dualIdx j q).val < (skipIdx j q).val) := fun hc => hc hd
      simp only [hlt, hd, not_true_eq_false, ↓reduceIte, neg_zero]
  have hsum_neg : finSum (fun j => finSum (fun q =>
      if ¬ ((dualIdx j q).val < (skipIdx j q).val) then
        term (skipIdx j q) (dualIdx j q) else 0)) =
      -finSum (fun j => finSum (fun q => if q.val < j.val then term j q else 0)) := by
    rw [finSum_congr (fun j => finSum_congr (fun q => hneg j q))]
    rw [finSum_congr (fun j => finSum_neg _), finSum_neg]
  rw [hsum_neg, add_neg]

/-- Exact Rank-1 Bordered Determinant Identity (over ANY `CommRingOps R`, for ALL `d : Nat`):
    For any `W : Mat d d R` and `c, r : Fin d → R`,
    `matDet (W + c r^T) = matDet W - matDet [[0, r^T], [c, W]]`! -/
theorem det_rank1_border_identity :
    ∀ {d : Nat} (W : Mat d d R) (c r : Fin d → R),
      matDet (fun i j => W i j + c i * r j) = matDet W - matDet (borderRank1 r c W)
  | 0, W, c, r => by
      simp only [matDet, finSum, Fin.last_zero]
      change (1 : R) = 1 - (0 + 1 * 0 * 1)
      poly_ring_r
  | m + 1, W, c, r => by
      let V_sub : Mat (m + 1) (m + 1) R := fun i j => W i j + c i * r j
      let B : Mat (m + 2) (m + 2) R := borderRank1 r c W
      let c' : Fin m → R := fun i' => c i'.succ
      let r' : Fin (m + 1) → Fin m → R := fun j q => r (skipIdx j q)
      let W' : Fin (m + 1) → Mat m m R := fun j => eraseRowCol W 0 j
      -- Apply IH to every `m × m` minor `eraseRowCol V_sub 0 j`:
      have hminor_ih : ∀ j : Fin (m + 1),
          matDet (eraseRowCol V_sub 0 j) =
            matDet (W' j) - matDet (borderRank1 (r' j) c' (W' j)) := by
        intro j
        have heq : eraseRowCol V_sub 0 j = (fun i' q => W' j i' q + c' i' * r' j q) := by
          funext i' q
          dsimp only [eraseRowCol, V_sub, W', c', r']
          rw [skipIdx_zero]
        rw [heq]
        exact det_rank1_border_identity (W' j) c' (r' j)
      -- Expand `matDet V_sub` along row `0`:
      change matDet V_sub = matDet W - matDet B
      have hV_exp : matDet V_sub =
          matDet W -
          finSum (fun j : Fin (m + 1) =>
            altSign j.val * W 0 j * matDet (borderRank1 (r' j) c' (W' j))) +
          c 0 * finSum (fun j : Fin (m + 1) =>
            altSign j.val * r j * matDet (W' j)) -
          c 0 * finSum (fun j : Fin (m + 1) =>
            altSign j.val * r j * matDet (borderRank1 (r' j) c' (W' j))) := by
        conv => lhs; unfold matDet
        have hdetW : matDet W = finSum (fun j : Fin (m + 1) => altSign j.val * W 0 j * matDet (W' j)) := rfl
        rw [hdetW, finSum_congr (fun j => by rw [hminor_ih j])]
        have hterm : (fun j : Fin (m + 1) =>
            altSign j.val * V_sub 0 j *
              (matDet (W' j) - matDet (borderRank1 (r' j) c' (W' j)))) =
            (fun j : Fin (m + 1) =>
              (altSign j.val * W 0 j * matDet (W' j) -
               altSign j.val * W 0 j * matDet (borderRank1 (r' j) c' (W' j))) +
              (c 0 * (altSign j.val * r j * matDet (W' j)) -
               c 0 * (altSign j.val * r j * matDet (borderRank1 (r' j) c' (W' j))))) := by
          funext j
          dsimp only [V_sub]
          poly_ring_r
        rw [finSum_congr (fun j => congrFun hterm j), finSum_add, finSum_sub, finSum_sub,
          finSum_mul_left, finSum_mul_left]
        poly_ring_r
      rw [hV_exp]
      -- Expand each `matDet (borderRank1 (r' j) c' (W' j))` along its row `0`:
      let M2 : Fin (m + 1) → Fin m → R := fun j q =>
        matDet (eraseRowCol (borderRank1 (r' j) c' (W' j)) 0 q.succ)
      have hborder_j : ∀ j : Fin (m + 1),
          matDet (borderRank1 (r' j) c' (W' j)) =
            finSum (fun q : Fin m => altSign (q.val + 1) * r (skipIdx j q) * M2 j q) := by
        intro j
        conv => lhs; unfold matDet
        rw [finSum_succ]
        have h0 : altSign (0 : Fin (m + 1)).val * borderRank1 (r' j) c' (W' j) 0 0 *
            matDet (eraseRowCol (borderRank1 (r' j) c' (W' j)) 0 0) = 0 := by
          change altSign 0 * 0 * _ = 0
          poly_ring_r
        rw [h0, zero_add]
        rfl
      -- Symmetry of `M2` under the dual involution `(j, q) ↦ (skipIdx j q, dualIdx j q)`:
      have hM2_symm : ∀ (j : Fin (m + 1)) (q : Fin m),
          M2 (skipIdx j q) (dualIdx j q) = M2 j q := by
        intro j q
        cases m with
        | zero => exact Fin.elim0 q
        | succ m' =>
            dsimp only [M2]
            congr 1
            funext a b
            dsimp only [eraseRowCol]
            rw [skipIdx_zero]
            refine Fin.cases ?_ ?_ b
            · simp only [skipIdx_succ_zero, borderRank1, Fin.cases_succ, Fin.cases_zero]
            · intro b'
              simp only [skipIdx_succ_succ, borderRank1, Fin.cases_succ, W', eraseRowCol,
                skipIdx_zero]
              rw [skipIdx_skipIdx_comm j q b']
      -- Fact 1: the `r_j * r_{skipIdx j q}` double sum vanishes identically!
      have hvanish : finSum (fun j : Fin (m + 1) =>
          altSign j.val * r j * matDet (borderRank1 (r' j) c' (W' j))) = 0 := by
        rw [finSum_congr (fun j => by rw [hborder_j j, ← finSum_mul_left])]
        have hassoc : (fun j : Fin (m + 1) => finSum (fun q : Fin m =>
            (altSign j.val * r j) * (altSign (q.val + 1) * r (skipIdx j q) * M2 j q))) =
            (fun j : Fin (m + 1) => finSum (fun q : Fin m =>
              altSign j.val * altSign (q.val + 1) * r j * r (skipIdx j q) * M2 j q)) :=
          funext (fun j => finSum_congr (fun q => by poly_ring_r))
        rw [hassoc]
        exact finSum_double_alt_vanish r M2 hM2_symm
      -- Expand `matDet B` along row `0` and row `1` and match with Fact 2:
      have hB_exp : matDet B =
          finSum (fun j : Fin (m + 1) =>
            altSign j.val * W 0 j * matDet (borderRank1 (r' j) c' (W' j))) -
          c 0 * finSum (fun k : Fin (m + 1) =>
            altSign k.val * r k * matDet (W' k)) := by
        change matDet (borderRank1 r c W) = _
        conv => lhs; unfold matDet
        rw [finSum_succ]
        have hB0 : altSign (0 : Fin (m + 2)).val * borderRank1 r c W 0 0 *
            matDet (eraseRowCol (borderRank1 r c W) 0 0) = 0 := by
          change altSign 0 * 0 * _ = 0
          poly_ring_r
        rw [hB0, zero_add]
        -- Expand each `eraseRowCol (borderRank1 r c W) 0 k.succ` along its row `0`:
        have hNk : ∀ k : Fin (m + 1),
            matDet (eraseRowCol (borderRank1 r c W) 0 k.succ) =
              c 0 * matDet (W' k) +
              finSum (fun p : Fin m => altSign (p.val + 1) * W 0 (skipIdx k p) * M2 k p) := by
          intro k
          conv => lhs; unfold matDet
          rw [finSum_succ]
          have hcol0 : altSign (0 : Fin (m + 1)).val *
              eraseRowCol (borderRank1 r c W) 0 k.succ 0 0 *
              matDet (eraseRowCol (eraseRowCol (borderRank1 r c W) 0 k.succ) 0 0) =
              c 0 * matDet (W' k) := by
            have hent0 : eraseRowCol (borderRank1 r c W) 0 k.succ 0 0 = c 0 := by
              dsimp only [eraseRowCol]
              rw [skipIdx_zero (0 : Fin (m + 1)), skipIdx_succ_zero]
              rfl
            have hsub0 : eraseRowCol (eraseRowCol (borderRank1 r c W) 0 k.succ) 0 0 = W' k := by
              funext a b
              dsimp only [eraseRowCol, W']
              rw [skipIdx_zero a, skipIdx_zero b, skipIdx_zero a.succ, skipIdx_succ_succ]
              rfl
            have hsgn0 : (altSign (0 : Fin (m + 1)).val : R) = 1 := rfl
            rw [hsgn0, hent0, hsub0, one_mul]
          have hcols : ∀ p : Fin m,
              altSign p.succ.val *
                eraseRowCol (borderRank1 r c W) 0 k.succ 0 p.succ *
                matDet (eraseRowCol (eraseRowCol (borderRank1 r c W) 0 k.succ) 0 p.succ) =
              altSign (p.val + 1) * W 0 (skipIdx k p) * M2 k p := by
            intro p
            cases m with
            | zero => exact Fin.elim0 p
            | succ m' =>
                have hentp : eraseRowCol (borderRank1 r c W) 0 k.succ 0 p.succ =
                    W 0 (skipIdx k p) := by
                  dsimp only [eraseRowCol]
                  rw [skipIdx_zero (0 : Fin (m' + 2)), skipIdx_succ_succ]
                  rfl
                have hsubp : eraseRowCol (eraseRowCol (borderRank1 r c W) 0 k.succ) 0 p.succ =
                    eraseRowCol (borderRank1 (r' k) c' (W' k)) 0 p.succ := by
                  funext a b
                  dsimp only [eraseRowCol]
                  rw [skipIdx_zero a, skipIdx_zero a.succ]
                  refine Fin.cases ?_ ?_ b
                  · rw [skipIdx_succ_zero, skipIdx_succ_zero]; rfl
                  · intro b'
                    rw [skipIdx_succ_succ, skipIdx_succ_succ]; rfl
                rw [hentp, hsubp]
                rfl
          rw [hcol0, finSum_congr hcols]
        rw [finSum_congr (fun k => by
          change altSign (k.val + 1) * r k * matDet (eraseRowCol (borderRank1 r c W) 0 k.succ) = _
          rw [hNk k])]
        have hsplitB : (fun k : Fin (m + 1) =>
            altSign (k.val + 1) * r k *
              (c 0 * matDet (W' k) +
               finSum (fun p : Fin m => altSign (p.val + 1) * W 0 (skipIdx k p) * M2 k p))) =
            (fun k : Fin (m + 1) =>
              finSum (fun p : Fin m =>
                altSign (k.val + 1) * altSign (p.val + 1) * r k * W 0 (skipIdx k p) * M2 k p) -
              c 0 * (altSign k.val * r k * matDet (W' k))) := by
          funext k
          rw [left_distrib, ← finSum_mul_left]
          have hassocB : finSum (fun p : Fin m =>
              (altSign (k.val + 1) * r k) * (altSign (p.val + 1) * W 0 (skipIdx k p) * M2 k p)) =
              finSum (fun p : Fin m =>
                altSign (k.val + 1) * altSign (p.val + 1) * r k * W 0 (skipIdx k p) * M2 k p) :=
            finSum_congr (fun p => by poly_ring_r)
          rw [hassocB, altSign_succ k.val]
          poly_ring_r
        rw [finSum_congr (fun k => congrFun hsplitB k), finSum_sub, finSum_mul_left]
        congr 1
        -- Reindex by `finSum_double_dualInv` to match `j, q`:
        rw [← finSum_double_dualInv (fun k p =>
          altSign (k.val + 1) * altSign (p.val + 1) * r k * W 0 (skipIdx k p) * M2 k p)]
        conv => rhs; rw [finSum_congr (fun j => by rw [hborder_j j, ← finSum_mul_left])]
        apply finSum_congr; intro j
        apply finSum_congr; intro q
        rw [skipIdx_dualIdx_left, hM2_symm j q]
        have hsgn := altSign_dual_pos (R := R) j q
        calc altSign ((skipIdx j q).val + 1) * altSign ((dualIdx j q).val + 1) *
               r (skipIdx j q) * W 0 j * M2 j q
            = (altSign ((skipIdx j q).val + 1) * altSign ((dualIdx j q).val + 1)) *
              (W 0 j * r (skipIdx j q) * M2 j q) := by poly_ring_r
          _ = (altSign j.val * altSign (q.val + 1)) * (W 0 j * r (skipIdx j q) * M2 j q) := by
                rw [hsgn]
          _ = (altSign j.val * W 0 j) * (altSign (q.val + 1) * r (skipIdx j q) * M2 j q) := by
                poly_ring_r
      rw [hvanish, hB_exp]
      poly_ring_r

end DetIdentities

/-! #### Main Theorem: Minor `sde` Monotonicity Under Single-Wire Contraction -/

/-- Quotient homomorphism for `matDet`: `DyadicQ.mk (matDet M) = matDet (DyadicQ.matMk M)`. -/
theorem DyadicQ.mk_matDet : ∀ {n : Nat} (M : Mat n n Dyadic),
    DyadicQ.mk (matDet M) = matDet (DyadicQ.matMk M)
  | 0, _ => rfl
  | n + 1, M => by
      simp only [matDet]
      rw [DyadicQ.finSum_mk]
      apply finSum_congr; intro j
      rw [DyadicQ.mk_mul', DyadicQ.mk_mul']
      have hsgn : DyadicQ.mk (altSign j.val) = altSign j.val := by
        unfold altSign
        split
        · rfl
        · rfl
      have herase : DyadicQ.matMk (eraseRowCol M 0 j) = eraseRowCol (DyadicQ.matMk M) 0 j := rfl
      rw [hsgn, DyadicQ.mk_matDet (eraseRowCol M 0 j), herase]
      rfl

/-- Main Non-Archimedean Monotonicity Theorem (`minor_sde_monotone_contractWire0`):
    For ANY `U : Mat (k + 1) (k + 1) Dyadic` with `U 0 0 ≈ 0`, ANY minor size `d : Nat`,
    ANY `rowMap, colMap : Fin d → Fin k`, and ANY valuation cap `B : Nat`:
    if every `d × d` minor and `(d + 1) × (d + 1)` minor of `U` has `sde ≤ B`, then the
    contracted `d × d` minor `subMat (contractWire0 U) rowMap colMap` ALSO has `sde ≤ B`! -/
theorem minor_sde_monotone_contractWire0 {k d : Nat}
    (U : Mat (k + 1) (k + 1) Dyadic) (hU00 : U 0 0 ≈ Dyadic.zero)
    (rowMap colMap : Fin d → Fin k) (B : Nat)
    (hd : ∀ rMap cMap : Fin d → Fin (k + 1), Dyadic.sde (matDet (subMat U rMap cMap)) ≤ B)
    (hd1 : ∀ rMap cMap : Fin (d + 1) → Fin (k + 1),
      Dyadic.sde (matDet (subMat U rMap cMap)) ≤ B) :
    Dyadic.sde (matDet (subMat (contractWire0 U) rowMap colMap)) ≤ B := by
  let rMap0 : Fin d → Fin (k + 1) := fun i => (rowMap i).succ
  let cMap0 : Fin d → Fin (k + 1) := fun j => (colMap j).succ
  let rMapB : Fin (d + 1) → Fin (k + 1) := Fin.cases 0 rMap0
  let cMapB : Fin (d + 1) → Fin (k + 1) := Fin.cases 0 cMap0
  let W_Q : Mat d d DyadicQ := DyadicQ.matMk (subMat U rMap0 cMap0)
  let c_Q : Fin d → DyadicQ := fun i => DyadicQ.mk (U (rowMap i).succ 0)
  let r_Q : Fin d → DyadicQ := fun j => DyadicQ.mk (U 0 (colMap j).succ)
  have hV_eq : DyadicQ.matMk (subMat (contractWire0 U) rowMap colMap) =
      (fun i j => W_Q i j + c_Q i * r_Q j) := by
    funext i j
    dsimp only [DyadicQ.matMk, subMat, contractWire0, W_Q, c_Q, r_Q, rMap0, cMap0]
    rw [DyadicQ.mk_add', DyadicQ.mk_mul']
  have hB_eq : DyadicQ.matMk (subMat U rMapB cMapB) = borderRank1 r_Q c_Q W_Q := by
    funext a b
    refine Fin.cases ?_ ?_ a
    · refine Fin.cases ?_ ?_ b
      · dsimp only [DyadicQ.matMk, subMat, rMapB, cMapB, Fin.cases_zero, borderRank1]
        exact (DyadicQ.mk_eq_mk_iff _ _).mpr hU00
      · intro j; rfl
    · intro i
      refine Fin.cases ?_ ?_ b
      · rfl
      · intro j; rfl
  have hdet_Q : DyadicQ.mk (matDet (subMat (contractWire0 U) rowMap colMap)) =
      DyadicQ.mk (Dyadic.sub (matDet (subMat U rMap0 cMap0)) (matDet (subMat U rMapB cMapB))) := by
    rw [DyadicQ.mk_sub, DyadicQ.mk_matDet, DyadicQ.mk_matDet, DyadicQ.mk_matDet,
      hV_eq, hB_eq]
    exact det_rank1_border_identity W_Q c_Q r_Q
  have hequiv : matDet (subMat (contractWire0 U) rowMap colMap) ≈
      Dyadic.sub (matDet (subMat U rMap0 cMap0)) (matDet (subMat U rMapB cMapB)) :=
    (DyadicQ.mk_eq_mk_iff _ _).mp hdet_Q
  rw [Dyadic.sde_congr hequiv]
  exact Nat.le_trans (Dyadic.sde_sub_le_max _ _)
    (Nat.max_le.mpr ⟨hd rMap0 cMap0, hd1 rMapB cMapB⟩)

/-! #### Faithfulness at `V_{sqrt(2)}(U) = 0`: Integral Orthogonal Rows & `B_m` Rigidity -/

private theorem finSum_int_nonneg {m : Nat} {f : Fin m → Int} (hf : ∀ j, 0 ≤ f j) :
    0 ≤ finSum f := by
  induction m with
  | zero => exact Int.le_refl 0
  | succ n ih =>
      simp only [finSum]
      have h1 := ih (fun j => hf j.castSucc)
      have h2 := hf (Fin.last n)
      omega

private theorem finSum_int_elem_le {m : Nat} (f : Fin m → Int) (hf : ∀ j, 0 ≤ f j) (j0 : Fin m) :
    f j0 ≤ finSum f := by
  induction m with
  | zero => exact Fin.elim0 j0
  | succ n ih =>
      simp only [finSum]
      refine Fin.lastCases ?_ ?_ j0
      · have h1 := finSum_int_nonneg (fun j : Fin n => hf j.castSucc)
        omega
      · intro j'
        have h1 := ih (fun j => f j.castSucc) (fun j => hf j.castSucc) j'
        have h2 := hf (Fin.last n)
        omega

/-- Faithfulness Theorem (`integral_dyadic_ortho_row_is_signed_basis`):
    If `u : Fin m → Int × Int` represents integral `Z[sqrt(2)]` entries `a_j + b_j sqrt(2)`
    (`sde = 0`) whose squared row-norm sum in `Z[sqrt(2)]` equals `1`
    (`sum_j (a_j^2 + 2 b_j^2) = 1` and `sum_j 2 a_j b_j = 0`), then EVERY `b_j = 0` and
    `sum_j a_j^2 = 1` (forcing a single `±1` signed basis entry and `0` elsewhere)! -/
theorem integral_dyadic_ortho_row_is_signed_basis {m : Nat} (u : Fin m → Int × Int)
    (hnorm :
      finSum (fun j : Fin m => (u j).1 * (u j).1 + 2 * ((u j).2 * (u j).2)) = 1 ∧
      finSum (fun j : Fin m => 2 * (u j).1 * (u j).2) = 0) :
    (∀ j : Fin m, (u j).2 = 0) ∧
    finSum (fun j : Fin m => (u j).1 * (u j).1) = 1 ∧
    (∀ j : Fin m, (u j).1 = -1 ∨ (u j).1 = 0 ∨ (u j).1 = 1) := by
  have sq_nn : ∀ z : Int, 0 ≤ z * z := fun z => by
    by_cases hz : 0 ≤ z
    · exact Int.mul_nonneg hz hz
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have hterm_nn : ∀ j : Fin m, 0 ≤ (u j).1 * (u j).1 + 2 * ((u j).2 * (u j).2) := fun j => by
    have h1 := sq_nn (u j).1
    have h2 := sq_nn (u j).2
    omega
  have hb_zero : ∀ j : Fin m, (u j).2 = 0 := by
    intro j
    have hle := finSum_int_elem_le
      (fun l : Fin m => (u l).1 * (u l).1 + 2 * ((u l).2 * (u l).2)) hterm_nn j
    rw [hnorm.1] at hle
    have ha2 := sq_nn (u j).1
    have hb_bd := int_abs_le_of_sq_lt (B := 0) (by decide) (z := (u j).2) (by omega)
    omega
  have ha_sum : finSum (fun j : Fin m => (u j).1 * (u j).1) = 1 := by
    have hcongr : (fun j : Fin m => (u j).1 * (u j).1) =
        (fun j : Fin m => (u j).1 * (u j).1 + 2 * ((u j).2 * (u j).2)) := by
      funext j
      rw [hb_zero j]
      poly_ring_r
    rw [finSum_congr (fun j => congrFun hcongr j), hnorm.1]
  have ha_cases : ∀ j : Fin m, (u j).1 = -1 ∨ (u j).1 = 0 ∨ (u j).1 = 1 := by
    intro j
    have hle := finSum_int_elem_le (fun l : Fin m => (u l).1 * (u l).1)
      (fun l => sq_nn (u l).1) j
    rw [ha_sum] at hle
    have ha_bd := int_abs_le_of_sq_lt (B := 1) (by decide) (z := (u j).1) (by omega)
    rcases Decidable.em ((u j).1 = -1) with h1 | h1
    · exact Or.inl h1
    · rcases Decidable.em ((u j).1 = 0) with h0 | h0
      · exact Or.inr (Or.inl h0)
      · exact Or.inr (Or.inr (by omega))
  exact ⟨hb_zero, ha_sum, ha_cases⟩

/-- Matrix-level faithfulness corollary: if `U : Mat m m Dyadic` is orthogonal (`U U^T ≈ I_m`)
    and every `1 × 1` entry has `sde = 0`, then every entry of `U` is a signed integer in
    `{-1, 0, 1}` with row-square sum `1`! -/
theorem integral_dyadic_ortho_entries_pm1 {m : Nat} (U : Mat m m Dyadic)
    (hUUt : MatEquiv (matMul U (transpose U)) (matId m))
    (hsde0 : ∀ i j : Fin m, Dyadic.sde (U i j) = 0) :
    ∀ i : Fin m,
      (∀ j : Fin m,
        let a := (Dyadic.reduce (U i j)).a
        U i j ≈ Dyadic.ofInt a ∧ (a = -1 ∨ a = 0 ∨ a = 1)) ∧
      finSum (fun j : Fin m => (Dyadic.reduce (U i j)).a * (Dyadic.reduce (U i j)).a) = 1 := by
  have hk0 : ∀ i j : Fin m, (Dyadic.reduce (U i j)).k = 0 := by
    intro i j
    have hs := hsde0 i j
    unfold Dyadic.sde at hs
    generalize Dyadic.reduce (U i j) = r at hs
    by_cases hk : r.k = 0
    · exact hk
    · simp only [hk, ↓reduceIte] at hs
      split at hs <;> omega
  have hred_eq : ∀ i j : Fin m,
      U i j ≈ ⟨(Dyadic.reduce (U i j)).a, (Dyadic.reduce (U i j)).b, 0⟩ := by
    intro i j
    have heq : U i j ≈ Dyadic.reduce (U i j) := Dyadic.equiv_symm (Dyadic.reduce_equiv (U i j))
    cases hr : Dyadic.reduce (U i j) with
    | mk a b k =>
        have hk : k = 0 := by rw [← hk0 i j, hr]
        subst hk
        rw [hr] at heq
        exact heq
  intro i
  let u : Fin m → Int × Int := fun j => ((Dyadic.reduce (U i j)).a, (Dyadic.reduce (U i j)).b)
  have hsum_dy : ∀ n : Nat, ∀ v : Fin n → Int × Int,
      finSum (fun j : Fin n => Dyadic.mul ⟨(v j).1, (v j).2, 0⟩ ⟨(v j).1, (v j).2, 0⟩) =
      ⟨finSum (fun j : Fin n => (v j).1 * (v j).1 + 2 * ((v j).2 * (v j).2)),
       finSum (fun j : Fin n => 2 * (v j).1 * (v j).2), 0⟩ := by
    intro n v
    induction n with
    | zero => rfl
    | succ n ih =>
        simp only [finSum]
        rw [ih (fun j => v j.castSucc)]
        change Dyadic.add _ _ = _
        simp only [Dyadic.add, Dyadic.mul, Nat.le_refl, ↓reduceIte, Nat.sub_self,
          Dyadic.pow2Int_zero, Dyadic.mk.injEq]
        exact ⟨by poly_ring_r, by poly_ring_r, trivial⟩
  have hdiag : (matMul U (transpose U)) i i ≈ Dyadic.one := by
    have h := hUUt i i
    simp only [matId, ↓reduceIte] at h
    exact h
  have hcongr_sum : finSum (fun j : Fin m => Dyadic.mul (U i j) (U i j)) ≈
      finSum (fun j : Fin m => Dyadic.mul ⟨(u j).1, (u j).2, 0⟩ ⟨(u j).1, (u j).2, 0⟩) :=
    finSum_dyadic_congr (fun j => Dyadic.mul_congr (hred_eq i j) (hred_eq i j))
  have hone : ⟨finSum (fun j : Fin m => (u j).1 * (u j).1 + 2 * ((u j).2 * (u j).2)),
               finSum (fun j : Fin m => 2 * (u j).1 * (u j).2), 0⟩ ≈ Dyadic.one := by
    rw [← hsum_dy m u]
    exact Dyadic.equiv_trans (Dyadic.equiv_symm hcongr_sum) hdiag
  obtain ⟨h1, h2⟩ := hone
  dsimp only [Dyadic.one, Dyadic.pow2Int_zero] at h1 h2
  have hbasis := integral_dyadic_ortho_row_is_signed_basis u
    ⟨by omega, by omega⟩
  refine ⟨fun j => ⟨?_, hbasis.2.2 j⟩, hbasis.2.1⟩
  have hb0 : (Dyadic.reduce (U i j)).b = 0 := hbasis.1 j
  have hr := hred_eq i j
  rw [hb0] at hr
  exact hr

/-! ### Section 6: Odd-Prime Blind Spot & General Nonzero Self-Loop Redheffer Minor Identity -/

/-- Cleared Pythagorean rotation `5 * R_{3,4,5} = [[3, -4], [4, 3]]` over `Int`. -/
def pythagorean345Cleared : Mat 2 2 Int :=
  fun i j => match i.val, j.val with
    | 0, 0 => 3
    | 0, 1 => -4
    | 1, 0 => 4
    | 1, 1 => 3
    | _, _ => 0

/-- **Odd-Prime `ℤ[1/5]` Blind-Spot Theorem (`pythagorean_345_sde_zero_yet_non_perm`)**:
    `5 * R_{3,4,5} = [[3, -4], [4, 3]]` satisfies `(5 R)^T (5 R) = 25 I_2` and `det(5 R) = 25`
    with odd denominator prime `5` (`gcd(5, 2) = 1`); lifted to `Dyadic`, every entry has
    `sde = 0` (`2`-adically integral) even though `R_{3,4,5} ∈ SO(2, ℤ[1/5])` has non-monomial
    numerators `3, ±4 ∉ {-1, 0, 1}`, motivating multi-prime Bruhat-Tits / common-denominator height. -/
theorem pythagorean_345_sde_zero_yet_non_perm :
    matMul (transpose pythagorean345Cleared) pythagorean345Cleared = matScale (25 : Int) (matId 2) ∧
      matMul pythagorean345Cleared (transpose pythagorean345Cleared) = matScale (25 : Int) (matId 2) ∧
      matDet pythagorean345Cleared = 25 ∧
      Nat.gcd 5 2 = 1 ∧
      (∀ i j : Fin 2, Dyadic.sde (Dyadic.ofInt (pythagorean345Cleared i j)) = 0) ∧
      (pythagorean345Cleared 0 0 ≠ -1 ∧ pythagorean345Cleared 0 0 ≠ 0 ∧ pythagorean345Cleared 0 0 ≠ 1) := by
  refine ⟨?_, ?_, by decide, by decide, by decide, by decide⟩
  · funext i j; revert i j; decide
  · funext i j; revert i j; decide

/-- General `(d + 1) × (d + 1)` bordered matrix `[[u00, r^T], [c, W]]` with arbitrary top-left
    entry `u00` (reducing to `borderRank1 r c W` when `u00 = 0`). -/
def borderedMat {d : Nat} {R : Type} (u00 : R) (r c : Fin d → R) (W : Mat d d R) :
    Mat (d + 1) (d + 1) R :=
  Fin.cases (Fin.cases u00 r) (fun i => Fin.cases (c i) (fun j => W i j))

/-- Single-wire Redheffer / Schur-complement contraction with nonzero self-loop `U 0 0 = u00`
    and inverse `u_inv` satisfying `(1 - U 0 0) * u_inv = 1`:
    `(contractWire0Loop u_inv U)_{i, j} = U_{i+1, j+1} + u_inv * U_{i+1, 0} * U_{0, j+1}`. -/
def contractWire0Loop {k : Nat} {R : Type} [Add R] [Mul R]
    (u_inv : R) (U : Mat (k + 1) (k + 1) R) : Mat k k R :=
  fun i j => U i.succ j.succ + u_inv * U i.succ 0 * U 0 j.succ

section RedhefferNonzeroLoop

variable {R : Type} [CommRingOps R]

/-- Scaling column `0` of an `(n + 1) × (n + 1)` matrix by `α` scales `matDet` by `α`. -/
private theorem matDet_scale_col0 :
    ∀ {n : Nat} (α : R) (M : Mat (n + 1) (n + 1) R),
      matDet (fun a b => Fin.cases (α * M a 0) (fun j => M a j.succ) b) = α * matDet M
  | 0, α, M => by
      rw [matDet_one, matDet_one]
      rfl
  | m + 1, α, M => by
      let M' : Mat (m + 2) (m + 2) R := fun a b => Fin.cases (α * M a 0) (fun j => M a j.succ) b
      change matDet M' = α * matDet M
      conv => lhs; unfold matDet; rw [finSum_succ]
      conv => rhs; arg 2; unfold matDet; rw [finSum_succ]
      have h0 : eraseRowCol M' 0 0 = eraseRowCol M 0 0 := by
        funext a b
        dsimp only [eraseRowCol, M']
        rw [skipIdx_zero a, skipIdx_zero b]
        rfl
      have hM'00 : M' 0 0 = α * M 0 0 := rfl
      have hterm0 : altSign (0 : Fin (m + 2)).val * M' 0 0 * matDet (eraseRowCol M' 0 0) =
          α * (altSign (0 : Fin (m + 2)).val * M 0 0 * matDet (eraseRowCol M 0 0)) := by
        rw [h0, hM'00]
        poly_ring_r
      have hsucc : ∀ k : Fin (m + 1),
          altSign k.succ.val * M' 0 k.succ * matDet (eraseRowCol M' 0 k.succ) =
          α * (altSign k.succ.val * M 0 k.succ * matDet (eraseRowCol M 0 k.succ)) := by
        intro k
        have herase : eraseRowCol M' 0 k.succ =
            (fun a b => Fin.cases (α * eraseRowCol M 0 k.succ a 0)
              (fun j => eraseRowCol M 0 k.succ a j.succ) b) := by
          funext a b
          dsimp only [eraseRowCol, M']
          rw [skipIdx_zero a]
          refine Fin.cases ?_ ?_ b
          · rw [skipIdx_succ_zero]; rfl
          · intro j
            simp only [Fin.cases_succ, skipIdx_succ_succ]
        have hent : M' 0 k.succ = M 0 k.succ := rfl
        rw [hent, herase, matDet_scale_col0 α (eraseRowCol M 0 k.succ)]
        poly_ring_r
      rw [hterm0, finSum_congr hsucc, finSum_mul_left, ← left_distrib]

/-- Scaling the column vector `c` in `borderRank1 r c W` scales `matDet` linearly. -/
theorem matDet_borderRank1_scale_col {d : Nat} (α : R) (r c : Fin d → R) (W : Mat d d R) :
    matDet (borderRank1 r (fun i => α * c i) W) = α * matDet (borderRank1 r c W) := by
  have heq : borderRank1 r (fun i => α * c i) W =
      (fun a b => Fin.cases (α * borderRank1 r c W a 0)
        (fun j => borderRank1 r c W a j.succ) b) := by
    funext a b
    refine Fin.cases ?_ ?_ a
    · refine Fin.cases ?_ ?_ b
      · change (0 : R) = α * 0
        exact (mul_zero α).symm
      · intro j; rfl
    · intro i
      refine Fin.cases ?_ ?_ b
      · rfl
      · intro j; rfl
  rw [heq]
  exact matDet_scale_col0 α (borderRank1 r c W)

/-- Laplace decomposition of `borderedMat u00 r c W` along `(0, 0)`:
    `det [[u00, r^T], [c, W]] = u00 * det W + det [[0, r^T], [c, W]]`. -/
theorem matDet_borderedMat {d : Nat} (u00 : R) (r c : Fin d → R) (W : Mat d d R) :
    matDet (borderedMat u00 r c W) = u00 * matDet W + matDet (borderRank1 r c W) := by
  conv => lhs; unfold matDet
  conv => rhs; arg 2; unfold matDet
  rw [finSum_succ, finSum_succ]
  have he0 : eraseRowCol (borderedMat u00 r c W) 0 0 = W := by
    funext i j
    dsimp only [eraseRowCol, borderedMat]
    rw [skipIdx_zero i, skipIdx_zero j]
    rfl
  have hb0 : altSign (0 : Fin (d + 1)).val * borderRank1 r c W 0 0 *
      matDet (eraseRowCol (borderRank1 r c W) 0 0) = 0 := by
    change altSign 0 * 0 * _ = 0
    poly_ring_r
  have h0 : altSign (0 : Fin (d + 1)).val * borderedMat u00 r c W 0 0 *
      matDet (eraseRowCol (borderedMat u00 r c W) 0 0) = u00 * matDet W := by
    rw [he0]
    change 1 * u00 * matDet W = u00 * matDet W
    poly_ring_r
  have hrest : ∀ k : Fin d,
      altSign k.succ.val * borderedMat u00 r c W 0 k.succ *
        matDet (eraseRowCol (borderedMat u00 r c W) 0 k.succ) =
      altSign k.succ.val * borderRank1 r c W 0 k.succ *
        matDet (eraseRowCol (borderRank1 r c W) 0 k.succ) := by
    intro k
    have herase : eraseRowCol (borderedMat u00 r c W) 0 k.succ =
        eraseRowCol (borderRank1 r c W) 0 k.succ := by
      funext i j
      dsimp only [eraseRowCol]
      rw [skipIdx_zero i]
      rfl
    rw [herase]
    rfl
  rw [h0, hb0, zero_add, finSum_congr hrest]

/-- **Universal Nonzero Self-Loop Redheffer Minor Identity (`det_redheffer_nonzero_loop_identity`)**:
    Over **any** `CommRingOps R` and for **all** `d : Nat`, if `(1 - u00) * u_inv = 1` and
    `V_{i,j} = W_{i,j} + u_inv * c_i * r_j`, then `(1 - u00)^1` (first power for **all** `d`!)
    clears the determinant denominator:
    `(1 - u00) * det V = (1 - u00) * det W - det [[0, r^T], [c, W]] = det W - det [[u00, r^T], [c, W]]`. -/
theorem det_redheffer_nonzero_loop_identity {d : Nat}
    (u00 u_inv : R) (hu : (1 - u00) * u_inv = 1)
    (W : Mat d d R) (c r : Fin d → R) :
    let V : Mat d d R := fun i j => W i j + u_inv * c i * r j
    (1 - u00) * matDet V = (1 - u00) * matDet W - matDet (borderRank1 r c W) ∧
      (1 - u00) * matDet V = matDet W - matDet (borderedMat u00 r c W) := by
  dsimp only
  have hV : (fun i j : Fin d => W i j + u_inv * c i * r j) =
      (fun i j : Fin d => W i j + (u_inv * c i) * r j) := rfl
  have h1 : (1 - u00) * matDet (fun i j => W i j + (u_inv * c i) * r j) =
      (1 - u00) * matDet W - matDet (borderRank1 r c W) := by
    rw [det_rank1_border_identity W (fun i => u_inv * c i) r,
      matDet_borderRank1_scale_col u_inv r c W]
    calc (1 - u00) * (matDet W - u_inv * matDet (borderRank1 r c W))
        = (1 - u00) * matDet W - ((1 - u00) * u_inv) * matDet (borderRank1 r c W) := by poly_ring_r
      _ = (1 - u00) * matDet W - 1 * matDet (borderRank1 r c W) := by rw [hu]
      _ = (1 - u00) * matDet W - matDet (borderRank1 r c W) := by poly_ring_r
  refine ⟨h1, ?_⟩
  rw [h1, matDet_borderedMat]
  poly_ring_r

/-- Submatrix minor form of `det_redheffer_nonzero_loop_identity` for `contractWire0Loop`:
    every `d × d` minor `subMat (contractWire0Loop u_inv U) rowMap colMap` satisfies
    `(1 - U 0 0) * det(V_{I,J}) = det(U_{I',J'}) - det(U_{{0}∪I', {0}∪J'})`. -/
theorem det_redheffer_minor_identity {k d : Nat}
    (U : Mat (k + 1) (k + 1) R) (u_inv : R) (hu : (1 - U 0 0) * u_inv = 1)
    (rowMap colMap : Fin d → Fin k) :
    let rMap0 : Fin d → Fin (k + 1) := fun i => (rowMap i).succ
    let cMap0 : Fin d → Fin (k + 1) := fun j => (colMap j).succ
    let rMapB : Fin (d + 1) → Fin (k + 1) := Fin.cases 0 rMap0
    let cMapB : Fin (d + 1) → Fin (k + 1) := Fin.cases 0 cMap0
    (1 - U 0 0) * matDet (subMat (contractWire0Loop u_inv U) rowMap colMap) =
      matDet (subMat U rMap0 cMap0) - matDet (subMat U rMapB cMapB) := by
  intro rMap0 cMap0 rMapB cMapB
  let W : Mat d d R := subMat U rMap0 cMap0
  let c : Fin d → R := fun i => U (rowMap i).succ 0
  let r : Fin d → R := fun j => U 0 (colMap j).succ
  have hV : subMat (contractWire0Loop u_inv U) rowMap colMap =
      (fun i j => W i j + u_inv * c i * r j) := rfl
  have hB : subMat U rMapB cMapB = borderedMat (U 0 0) r c W := by
    funext a b
    refine Fin.cases ?_ ?_ a <;> refine Fin.cases ?_ ?_ b <;> intros <;> rfl
  rw [hV, hB]
  exact (det_redheffer_nonzero_loop_identity (U 0 0) u_inv hu W c r).2

/-- **Global Common-Denominator Clearing Bound (`redheffer_common_denom_bound`)**:
    If `D` clears `u00` (`D * u00 = D_u00`), `det W` (`D * det W = N_W`), and
    `det [[u00, r^T], [c, W]]` (`D * det U_border = N_B`), then `D' = D - D_u00` clears
    `det V` with exact numerator `N_W - N_B`: `(D - D_u00) * det V = N_W - N_B`. -/
theorem redheffer_common_denom_bound {d : Nat}
    (u00 u_inv D D_u00 N_W N_B : R)
    (hu : (1 - u00) * u_inv = 1)
    (W : Mat d d R) (c r : Fin d → R)
    (hDu : D * u00 = D_u00)
    (hDW : D * matDet W = N_W)
    (hDB : D * matDet (borderedMat u00 r c W) = N_B) :
    (D - D_u00) * matDet (fun i j => W i j + u_inv * c i * r j) = N_W - N_B := by
  have hid := (det_redheffer_nonzero_loop_identity u00 u_inv hu W c r).2
  calc (D - D_u00) * matDet (fun i j => W i j + u_inv * c i * r j)
      = (D - D * u00) * matDet (fun i j => W i j + u_inv * c i * r j) := by rw [hDu]
    _ = D * ((1 - u00) * matDet (fun i j => W i j + u_inv * c i * r j)) := by poly_ring_r
    _ = D * (matDet W - matDet (borderedMat u00 r c W)) := by rw [hid]
    _ = D * matDet W - D * matDet (borderedMat u00 r c W) := by poly_ring_r
    _ = N_W - N_B := by rw [hDW, hDB]

end RedhefferNonzeroLoop

/-- Euler-Rodrigues orthogonal matrix cleared by `7` (`U = (1/7) eulerRodrigues7 ∈ SO(3, ℤ[1/7])`):
    `[[-6, 3, 2], [3, 2, 6], [2, 6, -3]]`. -/
def eulerRodrigues7 : Mat 3 3 Int :=
  fun i j => match i.val, j.val with
    | 0, 0 => -6 | 0, 1 => 3  | 0, 2 => 2
    | 1, 0 => 3  | 1, 1 => 2  | 1, 2 => 6
    | 2, 0 => 2  | 2, 1 => 6  | 2, 2 => -3
    | _, _ => 0

/-- Redheffer contraction of `(1/7) eulerRodrigues7` across wire `0` (`u00 = -6/7`, `1 - u00 = 13/7`),
    cleared by the newly born prime `13 = 7 - (-6)`: `13 * V = [[5, 12], [12, -5]]`. -/
def redhefferCleared13 : Mat 2 2 Int :=
  fun i j => match i.val, j.val with
    | 0, 0 => 5  | 0, 1 => 12
    | 1, 0 => 12 | 1, 1 => -5
    | _, _ => 0

/-- **Prime-Birth Theorem (`redheffer_prime_birth_7_to_13`)**:
    Contracting wire `0` of `U = (1/7) eulerRodrigues7 ∈ SO(3, ℤ[1/7])` (where `u00 = -6/7 ≠ 0`
    and every `1 × 1`, `2 × 2`, and `3 × 3` minor of `U` is cleared by `D = 7`) yields
    `V = (1/13) [[5, 12], [12, -5]] ∈ O(2, ℤ[1/13])` with `(13 V)^T (13 V) = 169 I_2`,
    `det(13 V) = -169`, `D' = 7 - (-6) = 13 ≤ 2 * 7`, and `gcd(13, 7) = 1` — proving that
    nonzero self-loops birth fresh odd primes `p | (D - D_u00)` outside the input support while
    obeying the global `D' = D - D_u00` common-denominator bound. -/
theorem redheffer_prime_birth_7_to_13 :
    matMul (transpose eulerRodrigues7) eulerRodrigues7 = matScale (49 : Int) (matId 3) ∧
      matDet eulerRodrigues7 = 343 ∧
      (∀ i j : Fin 2,
        7 * redhefferCleared13 i j =
          13 * eulerRodrigues7 i.succ j.succ + eulerRodrigues7 i.succ 0 * eulerRodrigues7 0 j.succ) ∧
      matMul (transpose redhefferCleared13) redhefferCleared13 = matScale (169 : Int) (matId 2) ∧
      matDet redhefferCleared13 = -169 ∧
      (7 : Int) - (-6) = 13 ∧
      Nat.gcd 13 7 = 1 ∧
      Nat.gcd 5 13 = 1 ∧
      Nat.gcd 12 13 = 1 := by
  refine ⟨?_, by decide, by decide, ?_, by decide, by decide, by decide, by decide, by decide⟩
  · funext i j; revert i j; decide
  · funext i j; revert i j; decide

end PvPCore
