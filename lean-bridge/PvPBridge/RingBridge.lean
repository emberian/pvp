/-
  PvPBridge/RingBridge.lean
  Shared algebraic bridges between `PvPCore.CommRingOps` / `PvPCore.finSum` and Mathlib's
  `CommRing`, `Finset.univ.sum`, `Nat.cast`, and `CharP _ 2` hierarchies.
-/

import PvPCore.Algebra
import PvPBridge.MathlibExports

namespace PvPBridge

/-- Construct a Mathlib `CommRing R` from `PvPCore.CommRingOps R`, reusing `PvPCore`'s existing
`Zero`, `One`, `Add`, `Neg`, `Sub`, `Mul`, `natCast`, and `intCast` operations. -/
@[instance_reducible]
def commRingOfCommRingOps (R : Type) [PvPCore.CommRingOps R] : CommRing R where
  add_assoc := PvPCore.CommRingOps.add_assoc
  zero_add := PvPCore.CommRingOps.zero_add
  add_zero := PvPCore.CommRingOps.add_zero
  nsmul := nsmulRec
  add_comm := PvPCore.CommRingOps.add_comm
  sub_eq_add_neg := PvPCore.CommRingOps.sub_eq_add_neg
  zsmul := zsmulRec
  neg_add_cancel := PvPCore.CommRingOps.neg_add
  left_distrib := PvPCore.CommRingOps.left_distrib
  right_distrib := PvPCore.CommRingOps.right_distrib
  zero_mul := PvPCore.CommRingOps.zero_mul
  mul_zero := PvPCore.CommRingOps.mul_zero
  mul_assoc := PvPCore.CommRingOps.mul_assoc
  one_mul := PvPCore.CommRingOps.one_mul
  mul_one := PvPCore.CommRingOps.mul_one
  npow := npowRec
  natCast := PvPCore.CommRingOps.natCast
  natCast_zero := PvPCore.CommRingOps.natCast_zero
  natCast_succ := PvPCore.CommRingOps.natCast_succ
  intCast := PvPCore.CommRingOps.intCast
  intCast_ofNat := PvPCore.CommRingOps.intCast_ofNat
  intCast_negSucc _ := rfl
  mul_comm := PvPCore.CommRingOps.mul_comm

/-- Lift any Mathlib `CommRing R` to `PvPCore.CommRingOps R`. -/
@[instance_reducible]
def commRingOpsOfCommRing (R : Type) [CommRing R] : PvPCore.CommRingOps R where
  add_comm := add_comm
  add_assoc := add_assoc
  zero_add := zero_add
  add_neg := add_neg_cancel
  sub_eq_add_neg := sub_eq_add_neg
  mul_comm := mul_comm
  mul_assoc := mul_assoc
  one_mul := one_mul
  left_distrib := left_distrib

/-- Polymorphic bridge between `PvPCore.finSum` and Mathlib's `Finset.univ.sum` (`∑ i : Fin M, _`). -/
theorem pvp_finSum_eq_univ_sum {R : Type} [AddCommMonoid R] :
    ∀ {M : ℕ} (g : Fin M → R), PvPCore.finSum g = ∑ i : Fin M, g i
  | 0, _ => rfl
  | M + 1, g => by
      rw [PvPCore.finSum, Fin.sum_univ_castSucc, pvp_finSum_eq_univ_sum]

/-- Polymorphic bridge identifying `PvPCore.CommRingOps.natCast n` with Mathlib's `(n : R)`
whenever the `0`, `1`, and `+` operations agree. -/
theorem pvp_natCast_eq_natCast {R : Type} [instM : AddMonoidWithOne R] {inst : PvPCore.CommRingOps R}
    (n : ℕ)
    (h0 : @OfNat.ofNat R 0 (@Zero.toOfNat0 R inst.toZero) =
          @OfNat.ofNat R 0 (@Zero.toOfNat0 R instM.toZero) := by rfl)
    (h1 : @OfNat.ofNat R 1 (@One.toOfNat1 R inst.toOne) =
          @OfNat.ofNat R 1 (@One.toOfNat1 R instM.toOne) := by rfl)
    (hadd : ∀ a b : R,
          @HAdd.hAdd R R R (@instHAdd R inst.toAdd) a b =
          @HAdd.hAdd R R R (@instHAdd R instM.toAdd) a b := by intros; rfl) :
    @PvPCore.CommRingOps.natCast R inst n = (n : R) := by
  induction n with
  | zero =>
      rw [PvPCore.CommRingOps.natCast_zero, Nat.cast_zero]
      exact h0
  | succ n ih =>
      rw [PvPCore.CommRingOps.natCast_succ, Nat.cast_succ, hadd, ih, h1]

/-- Generic `CharP α 2` constructor for any nontrivial `AddMonoidWithOne α` satisfying
`x + x = 0` for all `x : α`. -/
theorem instCharP2OfAddSelfZero {α : Type*} [AddMonoidWithOne α]
    (h01 : (1 : α) ≠ 0) (h2 : ∀ x : α, x + x = 0) : CharP α 2 where
  cast_eq_zero_iff n := by
    have heven : ∀ k : ℕ, ((2 * k : ℕ) : α) = 0 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
          rw [Nat.mul_succ, Nat.cast_add, ih, zero_add,
            show ((2 : ℕ) : α) = 1 + 1 by rw [Nat.cast_succ, Nat.cast_one], h2]
    have hdiv : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
    conv_lhs => rw [hdiv]
    rw [Nat.cast_add, heven, zero_add]
    rcases Nat.mod_two_eq_zero_or_one n with hm | hm
    · rw [hm, Nat.cast_zero]
      exact ⟨fun _ => Nat.dvd_of_mod_eq_zero hm, fun _ => rfl⟩
    · rw [hm, Nat.cast_one]
      exact ⟨fun h10 => absurd h10 h01,
        fun hdvd => absurd (Nat.mod_eq_zero_of_dvd hdvd) (by omega)⟩

end PvPBridge
