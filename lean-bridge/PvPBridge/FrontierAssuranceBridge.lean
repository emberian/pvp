/-
  PvPBridge/FrontierAssuranceBridge.lean
  Semantic-assurance welds connecting `PvPCore`'s custom `Classical.choice`-free algebraic and
  quantum carriers directly to `Mathlib` on Lean v4.36.0:

  1. Exact Rational Carrier Validation (`robpk_Rat ↪+*o ℚ`):
     - `PvPCore.instCommRingRobpkRat`: genuine Mathlib `CommRing` instance on `PvPCore.robpk_Rat`.
     - `robpkRatToRatRingHom : PvPCore.robpk_Rat →+* ℚ`: faithful ring homomorphism lifted from
       `PvPCore.robpk_RatRep`, preserving `0, 1, +, *, -, sub` and multiplicative inversion
       `robpk_ratInv` (`robpkRatToRat_inv`), with injectivity (`robpkRatToRat_injective`),
       surjectivity (`robpkRatToRat_surjective`), and strict / non-strict order equivalence
       (`robpkRatToRat_lt_iff`, `robpkRatToRat_le_iff`).
     - Transports `PvPCore.robpk_sequential_sampler_chain_rule` (`robpk_sequential_sampler_chain_rule_rat`)
       and `PvPCore.crk4_three_perm_4forr_chebyshev_bound` (`crk4_three_perm_4forr_chebyshev_bound_rat`)
       into native `ℚ` identities and concentration bounds.

  2. Exact Dyadic & Complex Hilbert-Space Validation (`DyadicQ ↪+* ℝ`, `ComplexPair DyadicQ ↪+* ℂ`):
     - `dyadicQToReal : PvPCore.DyadicQ →+* ℝ`: faithful order-preserving ring embedding
       (`dyadicQToReal_injective`, `dyadicQToReal_lt_iff`, `dyadicQToReal_le_iff`).
     - `PvPCore.instCommRingComplexPairDyadicQ` and
       `complexPairDyadicToComplex : PvPCore.ComplexPair PvPCore.DyadicQ →+* ℂ`: faithful complex
       embedding preserving conjugation (`complexPairDyadicToComplex_conj`) and vector squared
       norms (`complexPairDyadicToComplex_cNormSq`).
     - `isUnitaryMat_iff_complex_unitary` and `tci_isGramPSD_implies_complex_posSemidef`: exact
       semantic equivalence between `PvPCore.IsUnitaryMat` and complex `Uᴴ * U = 1 ∧ U * Uᴴ = 1`,
       and transport from `PvPCore.tci_IsGramPSD` to Mathlib `Matrix.PosSemidef`.

  3. Bit-Sliced Finite-Field Validation (`BridgeGF16` & `BridgeGF32`):
     - Wrapper carriers `BridgeGF16` (`Fin 16` with `sek_xor16`, `sek_gf16_mul`, `sek_gf16_inv`)
       and `BridgeGF32` (`Fin 32` with `pks_xor32`, `pks_gf32_mul`, `pks_gf32_inv`) equipped with
       genuine Mathlib `Field`, `Fintype` (`card = 16` and `32`), and `CharP _ 2` instances,
       certifying `frobenius BridgeGF16 2` and `frobenius BridgeGF32 2` as `RingHom`s.

  4. `PvPCore.matDet` & `Syntax.bql_circuit_cramer_minor` <-> Mathlib `Matrix.det` Weld:
     - `pvPCoreMatDet_eq_mathlibDet`: exact agreement `PvPCore.matDet A = (Matrix.of A).det` on
       `PvPCore.Mat N N ℤ` for all `N : ℕ`.
     - `bql_circuit_cramer_minor_mathlibDet`: transports `PvPCore.bql_circuit_cramer_minor` into a
       native Mathlib `Matrix.det` cofactor minor identity.
-/

import PvPCore.Syntax
import PvPCore.Dyadic
import PvPCore.MetaCAPP
import PvPCore.ThermodynamicCatalyticInversion
import PvPCore.ROBPForrelationBPPCollapse
import PvPCore.CrossedROBPk4Cliff
import PvPCore.ScrambledExtremalAndKloosterman
import PvPCore.PrimeKloostermanScrambling
import PvPCore.KasamiFrobeniusJets
import PvPBridge.DyadicCrtBQL
import PvPBridge.NaturalProofsBridge
import PvPBridge.KolmogorovEFIBridge
import PaperLib.Analysis.Matrix.SpectralFunction

open scoped Matrix BigOperators Finset ComplexOrder

namespace PvPCore

/-- Register `PvPCore.robpk_Rat` as a genuine Mathlib `CommRing`, reusing its constructive
`CommRingOps` quotient operations. -/
instance instCommRingRobpkRat : CommRing robpk_Rat where
  add_assoc := CommRingOps.add_assoc
  zero_add := CommRingOps.zero_add
  add_zero := CommRingOps.add_zero
  nsmul := nsmulRec
  add_comm := CommRingOps.add_comm
  sub_eq_add_neg := CommRingOps.sub_eq_add_neg
  zsmul := zsmulRec
  neg_add_cancel := CommRingOps.neg_add
  left_distrib := CommRingOps.left_distrib
  right_distrib := CommRingOps.right_distrib
  zero_mul := CommRingOps.zero_mul
  mul_zero := CommRingOps.mul_zero
  mul_assoc := CommRingOps.mul_assoc
  one_mul := CommRingOps.one_mul
  mul_one := CommRingOps.mul_one
  npow := npowRec
  natCast n := robpk_ratOfInt (n : ℤ)
  natCast_zero := rfl
  natCast_succ n := by
    change robpk_ratOfInt ((n : ℤ) + 1) = robpk_ratOfInt (n : ℤ) + robpk_ratOfInt 1
    exact robpk_ratOfInt_add (n : ℤ) 1
  intCast z := robpk_ratOfInt z
  intCast_ofNat _ := rfl
  intCast_negSucc n := by
    change robpk_ratOfInt (Int.negSucc n) = -(robpk_ratOfInt ((n + 1 : ℕ) : ℤ))
    rw [robpk_ratOfInt_eq_intCast, robpk_ratOfInt_eq_intCast]
    rfl
  mul_comm := CommRingOps.mul_comm

/-- Register `PvPCore.ComplexPair PvPCore.DyadicQ` (`ℤ[1/√2, i]`) as a genuine Mathlib `CommRing`. -/
instance instCommRingComplexPairDyadicQ : CommRing (ComplexPair DyadicQ) where
  add_assoc := CommRingOps.add_assoc
  zero_add := CommRingOps.zero_add
  add_zero := CommRingOps.add_zero
  nsmul := nsmulRec
  add_comm := CommRingOps.add_comm
  sub_eq_add_neg := CommRingOps.sub_eq_add_neg
  zsmul := zsmulRec
  neg_add_cancel := CommRingOps.neg_add
  left_distrib := CommRingOps.left_distrib
  right_distrib := CommRingOps.right_distrib
  zero_mul := CommRingOps.zero_mul
  mul_zero := CommRingOps.mul_zero
  mul_assoc := CommRingOps.mul_assoc
  one_mul := CommRingOps.one_mul
  mul_one := CommRingOps.mul_one
  npow := npowRec
  natCast n := ComplexPair.ofReal (n : DyadicQ)
  natCast_zero := by
    apply ComplexPair.ext <;> rfl
  natCast_succ n := by
    apply ComplexPair.ext
    · change (((n + 1 : ℕ) : DyadicQ)) = (n : DyadicQ) + 1
      exact Nat.cast_succ n
    · change (0 : DyadicQ) = 0 + 0
      simp
  intCast z := ComplexPair.ofReal (z : DyadicQ)
  intCast_ofNat _ := by
    apply ComplexPair.ext <;> rfl
  intCast_negSucc n := by
    apply ComplexPair.ext
    · change ((Int.negSucc n : ℤ) : DyadicQ) = -(((n + 1 : ℕ) : DyadicQ))
      exact Int.cast_negSucc n
    · change (0 : DyadicQ) = -(0 : DyadicQ)
      simp
  mul_comm := CommRingOps.mul_comm

end PvPCore

namespace PvPBridge

/-! ### Part 1: Exact Rational Carrier Validation (`robpk_Rat ↪+*o ℚ`) -/

section RationalCarrierWeld

/-- Raw fraction evaluation `num / den ∈ ℚ` on `PvPCore.robpk_RatRep`. -/
def robpkRatRepToRat (x : PvPCore.robpk_RatRep) : ℚ :=
  (x.num : ℚ) / (x.den : ℚ)

theorem robpkRatRepToRat_congr {x y : PvPCore.robpk_RatRep} (h : x ≈ y) :
    robpkRatRepToRat x = robpkRatRepToRat y := by
  have hx : (x.den : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (Int.ne_of_gt x.denPos)
  have hy : (y.den : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (Int.ne_of_gt y.denPos)
  unfold robpkRatRepToRat
  rw [div_eq_div_iff hx hy]
  exact_mod_cast h

/-- Exact quotient lift `PvPCore.robpk_Rat → ℚ`. -/
def robpkRatToRat : PvPCore.robpk_Rat → ℚ :=
  Quotient.lift robpkRatRepToRat (fun _ _ h => robpkRatRepToRat_congr h)

@[simp]
theorem robpkRatToRat_mk (x : PvPCore.robpk_RatRep) :
    robpkRatToRat (PvPCore.robpk_ratMk x) = (x.num : ℚ) / (x.den : ℚ) := rfl

private theorem robpk_ratMk_eq_ratDiv (x : PvPCore.robpk_RatRep) :
    PvPCore.robpk_ratMk x = PvPCore.robpk_ratDiv x.num x.den (Int.ne_of_gt x.denPos) := by
  unfold PvPCore.robpk_ratDiv PvPCore.exactRatDiv PvPCore.robpk_ratMk
  simp [x.denPos]

private theorem robpk_ratOfInt_mul_mk (x : PvPCore.robpk_RatRep) :
    PvPCore.robpk_ratOfInt x.den * PvPCore.robpk_ratMk x = PvPCore.robpk_ratOfInt x.num := by
  rw [robpk_ratMk_eq_ratDiv x]
  exact PvPCore.robpk_ratDiv_mul_cancel x.num x.den (Int.ne_of_gt x.denPos)

private theorem robpk_ratOfInt_ne_zero_of_pos {d : ℤ} (hd : 0 < d) :
    PvPCore.robpk_ratOfInt d ≠ 0 :=
  (PvPCore.LinearOrderedCommRing.ne_of_lt (PvPCore.robpk_ratOfInt_pos hd)).symm

private theorem robpk_eq_mk_of_den_mul {q : PvPCore.robpk_Rat} {n d : ℤ}
    (hd : 0 < d) (h : PvPCore.robpk_ratOfInt d * q = PvPCore.robpk_ratOfInt n) :
    q = PvPCore.robpk_ratMk ⟨n, d, hd⟩ := by
  let r : PvPCore.robpk_Rat := PvPCore.robpk_ratMk ⟨n, d, hd⟩
  have hr : PvPCore.robpk_ratOfInt d * r = PvPCore.robpk_ratOfInt n :=
    robpk_ratOfInt_mul_mk ⟨n, d, hd⟩
  have hd_ne : PvPCore.robpk_ratOfInt d ≠ 0 := robpk_ratOfInt_ne_zero_of_pos hd
  have hinv := PvPCore.robpk_rat_mul_inv_cancel hd_ne
  calc
    q = 1 * q := (one_mul q).symm
    _ = (PvPCore.robpk_ratInv (PvPCore.robpk_ratOfInt d) * PvPCore.robpk_ratOfInt d) * q := by
          rw [mul_comm (PvPCore.robpk_ratInv _), hinv]
    _ = PvPCore.robpk_ratInv (PvPCore.robpk_ratOfInt d) * (PvPCore.robpk_ratOfInt d * q) :=
          mul_assoc _ _ _
    _ = PvPCore.robpk_ratInv (PvPCore.robpk_ratOfInt d) * (PvPCore.robpk_ratOfInt d * r) := by
          rw [h, hr]
    _ = (PvPCore.robpk_ratInv (PvPCore.robpk_ratOfInt d) * PvPCore.robpk_ratOfInt d) * r :=
          (mul_assoc _ _ _).symm
    _ = 1 * r := by rw [mul_comm (PvPCore.robpk_ratInv _), hinv]
    _ = r := one_mul r

@[simp]
theorem robpkRatToRat_ofInt (n : ℤ) :
    robpkRatToRat (PvPCore.robpk_ratOfInt n) = (n : ℚ) := by
  change (n : ℚ) / ((1 : ℤ) : ℚ) = (n : ℚ)
  simp

@[simp]
theorem robpkRatToRat_zero : robpkRatToRat 0 = 0 := by
  change robpkRatToRat (PvPCore.robpk_ratOfInt 0) = 0
  simp

@[simp]
theorem robpkRatToRat_one : robpkRatToRat 1 = 1 := by
  change robpkRatToRat (PvPCore.robpk_ratOfInt 1) = 1
  simp

theorem robpkRatToRat_add (a b : PvPCore.robpk_Rat) :
    robpkRatToRat (a + b) = robpkRatToRat a + robpkRatToRat b := by
  refine Quotient.inductionOn₂ a b fun x y => ?_
  change robpkRatToRat (PvPCore.robpk_ratMk x + PvPCore.robpk_ratMk y) =
    robpkRatToRat (PvPCore.robpk_ratMk x) + robpkRatToRat (PvPCore.robpk_ratMk y)
  have hx := robpk_ratOfInt_mul_mk x
  have hy := robpk_ratOfInt_mul_mk y
  have hden : 0 < x.den * y.den := Int.mul_pos x.denPos y.denPos
  have hmul :
      PvPCore.robpk_ratOfInt (x.den * y.den) * (PvPCore.robpk_ratMk x + PvPCore.robpk_ratMk y) =
        PvPCore.robpk_ratOfInt (x.num * y.den + y.num * x.den) := by
    calc
      PvPCore.robpk_ratOfInt (x.den * y.den) * (PvPCore.robpk_ratMk x + PvPCore.robpk_ratMk y)
        = PvPCore.robpk_ratOfInt y.den * (PvPCore.robpk_ratOfInt x.den * PvPCore.robpk_ratMk x) +
            PvPCore.robpk_ratOfInt x.den * (PvPCore.robpk_ratOfInt y.den * PvPCore.robpk_ratMk y) := by
          rw [PvPCore.robpk_ratOfInt_mul]
          ring
      _ = PvPCore.robpk_ratOfInt y.den * PvPCore.robpk_ratOfInt x.num +
            PvPCore.robpk_ratOfInt x.den * PvPCore.robpk_ratOfInt y.num := by rw [hx, hy]
      _ = PvPCore.robpk_ratOfInt (x.num * y.den + y.num * x.den) := by
          rw [PvPCore.robpk_ratOfInt_add, PvPCore.robpk_ratOfInt_mul, PvPCore.robpk_ratOfInt_mul]
          ring
  rw [robpk_eq_mk_of_den_mul hden hmul, robpkRatToRat_mk, robpkRatToRat_mk, robpkRatToRat_mk]
  have hxd : (x.den : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (Int.ne_of_gt x.denPos)
  have hyd : (y.den : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (Int.ne_of_gt y.denPos)
  rw [div_add_div _ _ hxd hyd]
  push_cast
  ring

theorem robpkRatToRat_mul (a b : PvPCore.robpk_Rat) :
    robpkRatToRat (a * b) = robpkRatToRat a * robpkRatToRat b := by
  refine Quotient.inductionOn₂ a b fun x y => ?_
  change robpkRatToRat (PvPCore.robpk_ratMk x * PvPCore.robpk_ratMk y) =
    robpkRatToRat (PvPCore.robpk_ratMk x) * robpkRatToRat (PvPCore.robpk_ratMk y)
  have hx := robpk_ratOfInt_mul_mk x
  have hy := robpk_ratOfInt_mul_mk y
  have hden : 0 < x.den * y.den := Int.mul_pos x.denPos y.denPos
  have hmul :
      PvPCore.robpk_ratOfInt (x.den * y.den) * (PvPCore.robpk_ratMk x * PvPCore.robpk_ratMk y) =
        PvPCore.robpk_ratOfInt (x.num * y.num) := by
    calc
      PvPCore.robpk_ratOfInt (x.den * y.den) * (PvPCore.robpk_ratMk x * PvPCore.robpk_ratMk y)
        = (PvPCore.robpk_ratOfInt x.den * PvPCore.robpk_ratMk x) *
            (PvPCore.robpk_ratOfInt y.den * PvPCore.robpk_ratMk y) := by
          rw [PvPCore.robpk_ratOfInt_mul]
          ring
      _ = PvPCore.robpk_ratOfInt x.num * PvPCore.robpk_ratOfInt y.num := by rw [hx, hy]
      _ = PvPCore.robpk_ratOfInt (x.num * y.num) := (PvPCore.robpk_ratOfInt_mul _ _).symm
  rw [robpk_eq_mk_of_den_mul hden hmul, robpkRatToRat_mk, robpkRatToRat_mk, robpkRatToRat_mk]
  push_cast
  exact (div_mul_div_comm (x.num : ℚ) (x.den : ℚ) (y.num : ℚ) (y.den : ℚ)).symm

/-- Bundled Mathlib ring homomorphism `PvPCore.robpk_Rat →+* ℚ`. -/
def robpkRatToRatRingHom : PvPCore.robpk_Rat →+* ℚ where
  toFun := robpkRatToRat
  map_one' := robpkRatToRat_one
  map_mul' := robpkRatToRat_mul
  map_zero' := robpkRatToRat_zero
  map_add' := robpkRatToRat_add

@[simp]
theorem robpkRatToRatRingHom_apply (q : PvPCore.robpk_Rat) :
    robpkRatToRatRingHom q = robpkRatToRat q := rfl

theorem robpkRatToRat_neg (a : PvPCore.robpk_Rat) :
    robpkRatToRat (-a) = -robpkRatToRat a :=
  map_neg robpkRatToRatRingHom a

theorem robpkRatToRat_sub (a b : PvPCore.robpk_Rat) :
    robpkRatToRat (a - b) = robpkRatToRat a - robpkRatToRat b :=
  map_sub robpkRatToRatRingHom a b

/-- Injectivity of `robpkRatToRatRingHom : PvPCore.robpk_Rat →+* ℚ`. -/
theorem robpkRatToRat_injective : Function.Injective robpkRatToRatRingHom := by
  intro a b h
  refine Quotient.inductionOn₂ a b (fun x y hxy => ?_) h
  change (x.num : ℚ) / (x.den : ℚ) = (y.num : ℚ) / (y.den : ℚ) at hxy
  have hxd : (x.den : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (Int.ne_of_gt x.denPos)
  have hyd : (y.den : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (Int.ne_of_gt y.denPos)
  have hcross_q : (x.num : ℚ) * (y.den : ℚ) = (y.num : ℚ) * (x.den : ℚ) :=
    (div_eq_div_iff hxd hyd).mp hxy
  have hcross : x.num * y.den = y.num * x.den := by exact_mod_cast hcross_q
  exact Quotient.sound hcross

/-- Surjectivity of `robpkRatToRatRingHom : PvPCore.robpk_Rat →+* ℚ`, showing that
`PvPCore.robpk_Rat` is canonically isomorphic as a ring to Mathlib's `ℚ`. -/
theorem robpkRatToRat_surjective : Function.Surjective robpkRatToRatRingHom := by
  intro q
  refine ⟨PvPCore.robpk_ratMk ⟨q.num, (q.den : ℤ), Int.natCast_pos.mpr q.pos⟩, ?_⟩
  change (q.num : ℚ) / ((q.den : ℤ) : ℚ) = q
  simpa using Rat.num_div_den q

/-- Compatibility of `robpkRatToRatRingHom` with `PvPCore.robpk_ratInv` (including `0⁻¹ = 0`). -/
theorem robpkRatToRat_inv (q : PvPCore.robpk_Rat) :
    robpkRatToRatRingHom (PvPCore.robpk_ratInv q) = (robpkRatToRatRingHom q)⁻¹ := by
  by_cases hq : q = 0
  · subst hq
    have h0 : PvPCore.robpk_ratInv 0 = 0 := by decide
    rw [h0, map_zero, inv_zero]
  · have hmul := congrArg robpkRatToRatRingHom (PvPCore.robpk_rat_mul_inv_cancel hq)
    rw [map_mul, map_one] at hmul
    have hq_rat : robpkRatToRatRingHom q ≠ 0 := fun h0 =>
      hq (robpkRatToRat_injective (h0.trans (map_zero robpkRatToRatRingHom).symm))
    exact eq_inv_of_mul_eq_one_right hmul

@[simp]
theorem robpkRatToRat_ratDiv (a b : ℤ) (hb : b ≠ 0) :
    robpkRatToRatRingHom (PvPCore.robpk_ratDiv a b hb) = (a : ℚ) / (b : ℚ) := by
  rw [PvPCore.robpk_ratDiv_eq_mul_inv, map_mul, robpkRatToRat_inv]
  change robpkRatToRat (PvPCore.robpk_ratOfInt a) *
      (robpkRatToRat (PvPCore.robpk_ratOfInt b))⁻¹ = (a : ℚ) / (b : ℚ)
  rw [robpkRatToRat_ofInt, robpkRatToRat_ofInt, div_eq_mul_inv]

private theorem robpk_ratOfInt_pos_iff (z : ℤ) :
    (0 : PvPCore.robpk_Rat) < PvPCore.robpk_ratOfInt z ↔ 0 < z := by
  constructor
  · intro hz
    by_contra hle
    have hz_le : z ≤ 0 := by omega
    rcases Int.lt_or_eq_of_le hz_le with hneg | rfl
    · have hpos_neg : (0 : PvPCore.robpk_Rat) < PvPCore.robpk_ratOfInt (-z) :=
        PvPCore.robpk_ratOfInt_pos (by omega)
      have hsum : PvPCore.robpk_ratOfInt z + PvPCore.robpk_ratOfInt (-z) = 0 := by
        rw [← PvPCore.robpk_ratOfInt_add, add_neg_cancel]
        rfl
      have hsum_pos := PvPCore.LinearOrderedCommRing.add_pos hz hpos_neg
      rw [hsum] at hsum_pos
      exact PvPCore.LinearOrderedCommRing.lt_irrefl 0 hsum_pos
    · exact PvPCore.LinearOrderedCommRing.lt_irrefl 0 hz
  · exact PvPCore.robpk_ratOfInt_pos

/-- Exact strict-order preservation and reflection between `PvPCore.robpk_Rat` and `ℚ`. -/
theorem robpkRatToRat_lt_iff (a b : PvPCore.robpk_Rat) :
    a < b ↔ robpkRatToRatRingHom a < robpkRatToRatRingHom b := by
  refine Quotient.inductionOn₂ a b fun x y => ?_
  change PvPCore.robpk_ratMk x < PvPCore.robpk_ratMk y ↔
    (x.num : ℚ) / (x.den : ℚ) < (y.num : ℚ) / (y.den : ℚ)
  have hd_pos : 0 < x.den * y.den := Int.mul_pos x.denPos y.denPos
  have hd_rat_pos : (0 : PvPCore.robpk_Rat) < PvPCore.robpk_ratOfInt (x.den * y.den) :=
    PvPCore.robpk_ratOfInt_pos hd_pos
  have hL : PvPCore.robpk_ratOfInt (x.den * y.den) * PvPCore.robpk_ratMk x =
      PvPCore.robpk_ratOfInt (x.num * y.den) := by
    calc
      PvPCore.robpk_ratOfInt (x.den * y.den) * PvPCore.robpk_ratMk x
        = PvPCore.robpk_ratOfInt y.den * (PvPCore.robpk_ratOfInt x.den * PvPCore.robpk_ratMk x) := by
          rw [PvPCore.robpk_ratOfInt_mul]
          ring
      _ = PvPCore.robpk_ratOfInt y.den * PvPCore.robpk_ratOfInt x.num := by
          rw [robpk_ratOfInt_mul_mk]
      _ = PvPCore.robpk_ratOfInt (x.num * y.den) := by
          rw [← PvPCore.robpk_ratOfInt_mul]
          ring_nf
  have hR : PvPCore.robpk_ratOfInt (x.den * y.den) * PvPCore.robpk_ratMk y =
      PvPCore.robpk_ratOfInt (y.num * x.den) := by
    calc
      PvPCore.robpk_ratOfInt (x.den * y.den) * PvPCore.robpk_ratMk y
        = PvPCore.robpk_ratOfInt x.den * (PvPCore.robpk_ratOfInt y.den * PvPCore.robpk_ratMk y) := by
          rw [PvPCore.robpk_ratOfInt_mul]
          ring
      _ = PvPCore.robpk_ratOfInt x.den * PvPCore.robpk_ratOfInt y.num := by
          rw [robpk_ratOfInt_mul_mk]
      _ = PvPCore.robpk_ratOfInt (y.num * x.den) := by
          rw [← PvPCore.robpk_ratOfInt_mul]
          ring_nf
  have hmul_iff :
      PvPCore.robpk_ratMk x < PvPCore.robpk_ratMk y ↔
        PvPCore.robpk_ratOfInt (x.num * y.den) < PvPCore.robpk_ratOfInt (y.num * x.den) := by
    constructor
    · intro hlt
      rw [← hL, ← hR]
      exact PvPCore.mul_lt_mul_of_pos_left_ord hd_rat_pos hlt
    · intro hlt
      rw [← hL, ← hR] at hlt
      exact PvPCore.lt_of_mul_lt_mul_left_pos hd_rat_pos hlt
  have hsub_eq :
      PvPCore.robpk_ratOfInt (y.num * x.den) - PvPCore.robpk_ratOfInt (x.num * y.den) =
        PvPCore.robpk_ratOfInt (y.num * x.den - x.num * y.den) := by
    change ((y.num * x.den : ℤ) : PvPCore.robpk_Rat) - ((x.num * y.den : ℤ) : PvPCore.robpk_Rat) =
      ((y.num * x.den - x.num * y.den : ℤ) : PvPCore.robpk_Rat)
    exact (Int.cast_sub _ _).symm
  rw [hmul_iff, ← PvPCore.LinearOrderedCommRing.sub_pos_iff, hsub_eq, robpk_ratOfInt_pos_iff]
  have hxd_q : (0 : ℚ) < (x.den : ℚ) := Int.cast_pos.mpr x.denPos
  have hyd_q : (0 : ℚ) < (y.den : ℚ) := Int.cast_pos.mpr y.denPos
  rw [div_lt_div_iff₀ hxd_q hyd_q]
  constructor
  · intro hpos
    have hlt_int : x.num * y.den < y.num * x.den := by omega
    exact_mod_cast hlt_int
  · intro hlt_q
    have hlt_int : x.num * y.den < y.num * x.den := by exact_mod_cast hlt_q
    omega

/-- Exact non-strict order preservation and reflection between `PvPCore.robpk_Rat` and `ℚ`. -/
theorem robpkRatToRat_le_iff (a b : PvPCore.robpk_Rat) :
    PvPCore.LinearOrderedCommRing.le a b ↔ robpkRatToRatRingHom a ≤ robpkRatToRatRingHom b := by
  unfold PvPCore.LinearOrderedCommRing.le
  rw [le_iff_lt_or_eq, robpkRatToRat_lt_iff, robpkRatToRat_injective.eq_iff]

theorem robpkRatToRat_finProd :
    ∀ {n : ℕ} (f : Fin n → PvPCore.robpk_Rat),
      robpkRatToRatRingHom (PvPCore.robpk_ratFinProd f) =
        ∏ k : Fin n, robpkRatToRatRingHom (f k)
  | 0, _ => by simp [PvPCore.robpk_ratFinProd]
  | n + 1, f => by
      simp only [PvPCore.robpk_ratFinProd, map_mul, robpkRatToRat_finProd, Fin.prod_univ_castSucc]

theorem robpkRatToRat_3forrProb {n : ℕ} (f1 : (Fin n → Bool) → Bool) (y : Fin n → Bool) :
    robpkRatToRatRingHom (PvPCore.robpk_3forrProb f1 y) =
      (PvPCore.boolWalshInt f1 y : ℚ) ^ 2 / (2 : ℚ) ^ (2 * n) := by
  unfold PvPCore.robpk_3forrProb
  rw [robpkRatToRat_ratDiv]
  push_cast
  rw [sq]

/-- **Exact `ℚ` Transport of `PvPCore.robpk_sequential_sampler_chain_rule`**:
In Mathlib's `ℚ`, the product over `k : Fin n` of the sequential conditional ROBP bit probabilities
`robpk_seqCondBitProb P k.val k.isLt y` equals the exact Fourier sampling weight
`(boolWalshInt P.eval y : ℚ) ^ 2 / 2 ^ (2 * n)`. -/
theorem robpk_sequential_sampler_chain_rule_rat {n w : ℕ}
    (P : PvPCore.ROBP n w) (y : Fin n → Bool) :
    (∏ k : Fin n, robpkRatToRatRingHom (PvPCore.robpk_seqCondBitProb P k.val k.isLt y)) =
      (PvPCore.boolWalshInt P.eval y : ℚ) ^ 2 / (2 : ℚ) ^ (2 * n) := by
  rw [← robpkRatToRat_finProd, PvPCore.robpk_sequential_sampler_chain_rule,
      robpkRatToRat_3forrProb]

/-- **Exact `ℚ` Transport of `PvPCore.crk4_three_perm_4forr_chebyshev_bound`**:
In Mathlib's `ℚ`, the `B`-sample Chebyshev bad-event probability `badProb` for three-permutation
`4`-Forrelation importance sampling satisfies `(B : ℚ) * (ε_ℚ)^2 * badProb_ℚ ≤ 1`. -/
theorem crk4_three_perm_4forr_chebyshev_bound_rat {n B : ℕ} (hB : 1 ≤ B)
    (f1 f2 f3 f4 : (Fin n → Bool) → Bool) (ε : PvPCore.robpk_Rat) :
    let μ := PvPCore.crk4_fourForrScaledRat f1 f2 f3 f4
    let bad := fun ys : Fin B → (Fin n → Bool) =>
      let diff := PvPCore.finSum (fun j => PvPCore.crk4_3permEstScaled f1 f2 f3 f4 (ys j) - μ)
      PvPCore.LinearOrderedCommRing.le
        (PvPCore.robpk_ratOfInt ((2 ^ n : ℕ) : ℤ) *
          ((PvPCore.CommRingOps.intCast (B : ℤ) : PvPCore.robpk_Rat) * ε *
            ((PvPCore.CommRingOps.intCast (B : ℤ) : PvPCore.robpk_Rat) * ε)))
        (diff * diff)
    let badProb := PvPCore.robpk_batchSum (R := PvPCore.robpk_Rat) (n := n) (B := B)
      (fun ys => if bad ys then PvPCore.robpk_batchWeight (PvPCore.robpk_3forrProb f1) ys else 0)
    (B : ℚ) * (robpkRatToRatRingHom ε) ^ 2 * robpkRatToRatRingHom badProb ≤ 1 := by
  intro μ bad badProb
  have hcore := PvPCore.crk4_three_perm_4forr_chebyshev_bound hB f1 f2 f3 f4 ε
  have hrat := (robpkRatToRat_le_iff _ _).mp hcore
  have hB_eq : (PvPCore.CommRingOps.intCast (B : ℤ) : PvPCore.robpk_Rat) =
      PvPCore.robpk_ratOfInt (B : ℤ) := (PvPCore.robpk_ratOfInt_eq_intCast (B : ℤ)).symm
  have houter :
      robpkRatToRatRingHom
          ((PvPCore.CommRingOps.intCast (B : ℤ) : PvPCore.robpk_Rat) * (ε * ε) * badProb) =
        (B : ℚ) * (robpkRatToRatRingHom ε) ^ 2 * robpkRatToRatRingHom badProb := by
    rw [map_mul, map_mul, map_mul, ← sq, hB_eq,
        robpkRatToRatRingHom_apply (PvPCore.robpk_ratOfInt (B : ℤ)),
        robpkRatToRat_ofInt, Int.cast_natCast]
  rwa [houter, map_one] at hrat

end RationalCarrierWeld

/-! ### Part 2: Exact Dyadic & Complex Hilbert-Space Validation (`DyadicQ ↪+* ℝ`, `ComplexPair DyadicQ ↪+* ℂ`) -/

section DyadicAndComplexWeld

/-- Raw real evaluation `(a + b * √2) / 2^k ∈ ℝ` of a `PvPCore.Dyadic` representation. -/
noncomputable def dyadicRepToReal (x : PvPCore.Dyadic) : ℝ :=
  ((x.a : ℝ) + (x.b : ℝ) * Real.sqrt 2) / (2 : ℝ) ^ x.k

private theorem pow2Int_cast_real (k : ℕ) :
    ((PvPCore.Dyadic.pow2Int k : ℤ) : ℝ) = (2 : ℝ) ^ k := by
  unfold PvPCore.Dyadic.pow2Int
  push_cast
  rfl

theorem dyadicRepToReal_congr {x y : PvPCore.Dyadic} (h : x ≈ y) :
    dyadicRepToReal x = dyadicRepToReal y := by
  rcases h with ⟨ha, hb⟩
  unfold dyadicRepToReal
  have hx : ((2 : ℝ) ^ x.k) ≠ 0 := by positivity
  have hy : ((2 : ℝ) ^ y.k) ≠ 0 := by positivity
  rw [div_eq_div_iff hx hy]
  have ha_r : (x.a : ℝ) * (2 : ℝ) ^ y.k = (y.a : ℝ) * (2 : ℝ) ^ x.k := by
    have h1 : ((x.a * PvPCore.Dyadic.pow2Int y.k : ℤ) : ℝ) =
        ((y.a * PvPCore.Dyadic.pow2Int x.k : ℤ) : ℝ) := by exact_mod_cast ha
    simpa [pow2Int_cast_real] using h1
  have hb_r : (x.b : ℝ) * (2 : ℝ) ^ y.k = (y.b : ℝ) * (2 : ℝ) ^ x.k := by
    have h1 : ((x.b * PvPCore.Dyadic.pow2Int y.k : ℤ) : ℝ) =
        ((y.b * PvPCore.Dyadic.pow2Int x.k : ℤ) : ℝ) := by exact_mod_cast hb
    simpa [pow2Int_cast_real] using h1
  calc
    ((x.a : ℝ) + (x.b : ℝ) * Real.sqrt 2) * (2 : ℝ) ^ y.k
      = (x.a : ℝ) * (2 : ℝ) ^ y.k + ((x.b : ℝ) * (2 : ℝ) ^ y.k) * Real.sqrt 2 := by ring
    _ = (y.a : ℝ) * (2 : ℝ) ^ x.k + ((y.b : ℝ) * (2 : ℝ) ^ x.k) * Real.sqrt 2 := by
          rw [ha_r, hb_r]
    _ = ((y.a : ℝ) + (y.b : ℝ) * Real.sqrt 2) * (2 : ℝ) ^ x.k := by ring

/-- Exact ring homomorphism `PvPCore.DyadicQ →+* ℝ` embedding `ℤ[1/√2]` into `ℝ`. -/
noncomputable def dyadicQToReal : PvPCore.DyadicQ →+* ℝ where
  toFun := Quotient.lift dyadicRepToReal (fun _ _ h => dyadicRepToReal_congr h)
  map_one' := by
    change (((1 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * Real.sqrt 2) / (2 : ℝ) ^ 0 = 1
    simp
  map_mul' p q := by
    refine Quotient.inductionOn₂ p q fun x y => ?_
    change dyadicRepToReal (PvPCore.Dyadic.mul x y) = dyadicRepToReal x * dyadicRepToReal y
    unfold dyadicRepToReal PvPCore.Dyadic.mul
    dsimp only
    rw [pow_add, div_mul_div_comm]
    congr 1
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    push_cast
    linear_combination ((x.b : ℝ) * (y.b : ℝ)) * h2.symm
  map_zero' := by
    change (((0 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * Real.sqrt 2) / (2 : ℝ) ^ 0 = 0
    simp
  map_add' p q := by
    refine Quotient.inductionOn₂ p q fun x y => ?_
    change dyadicRepToReal (PvPCore.Dyadic.add x y) = dyadicRepToReal x + dyadicRepToReal y
    unfold dyadicRepToReal PvPCore.Dyadic.add
    by_cases hle : x.k ≤ y.k
    · simp only [hle, ↓reduceIte]
      have hpow : (2 : ℝ) ^ y.k = (2 : ℝ) ^ (y.k - x.k) * (2 : ℝ) ^ x.k := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      have hx : ((2 : ℝ) ^ x.k) ≠ 0 := by positivity
      have hy : ((2 : ℝ) ^ y.k) ≠ 0 := by positivity
      rw [div_add_div _ _ hx hy, div_eq_div_iff hy (mul_ne_zero hx hy)]
      push_cast [pow2Int_cast_real]
      rw [hpow]
      ring
    · simp only [hle, ↓reduceIte]
      have hle' : y.k ≤ x.k := by omega
      have hpow : (2 : ℝ) ^ x.k = (2 : ℝ) ^ (x.k - y.k) * (2 : ℝ) ^ y.k := by
        rw [← pow_add, Nat.sub_add_cancel hle']
      have hx : ((2 : ℝ) ^ x.k) ≠ 0 := by positivity
      have hy : ((2 : ℝ) ^ y.k) ≠ 0 := by positivity
      rw [div_add_div _ _ hx hy, div_eq_div_iff hx (mul_ne_zero hx hy)]
      push_cast [pow2Int_cast_real]
      rw [hpow]
      ring

@[simp]
theorem dyadicQToReal_mk (x : PvPCore.Dyadic) :
    dyadicQToReal (PvPCore.DyadicQ.mk x) =
      ((x.a : ℝ) + (x.b : ℝ) * Real.sqrt 2) / (2 : ℝ) ^ x.k := rfl

private theorem dyadic_isPos_implies_real_pos {x : PvPCore.Dyadic}
    (hx : PvPCore.Dyadic.isPos x) : 0 < dyadicRepToReal x := by
  unfold dyadicRepToReal
  have hden : (0 : ℝ) < (2 : ℝ) ^ x.k := by positivity
  refine div_pos ?_ hden
  unfold PvPCore.Dyadic.isPos PvPCore.Dyadic.sgnSq at hx
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  by_cases ha : 0 ≤ x.a <;> by_cases hb : 0 ≤ x.b <;> simp only [ha, hb, ↓reduceIte] at hx
  · by_cases ha0 : x.a = 0
    · have hb_pos : 0 < x.b := by
        by_contra hnb
        have hb0 : x.b = 0 := by omega
        rw [ha0, hb0] at hx
        omega
      have ha_r : (x.a : ℝ) = 0 := by exact_mod_cast ha0
      have hb_r : (0 : ℝ) < (x.b : ℝ) := by exact_mod_cast hb_pos
      nlinarith
    · have ha_pos : 0 < x.a := by omega
      have ha_r : (0 : ℝ) < (x.a : ℝ) := by exact_mod_cast ha_pos
      have hb_r : (0 : ℝ) ≤ (x.b : ℝ) := by exact_mod_cast hb
      nlinarith
  · have hb_neg : x.b < 0 := by omega
    have hsq_int : 2 * (x.b * x.b) < x.a * x.a := by omega
    have ha_pos : 0 < x.a := by
      by_contra hna
      have ha0 : x.a = 0 := by omega
      rw [ha0] at hsq_int
      have : 0 ≤ x.b * x.b := Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      omega
    have ha_r : (0 : ℝ) < (x.a : ℝ) := by exact_mod_cast ha_pos
    have hb_r : (x.b : ℝ) < 0 := by exact_mod_cast hb_neg
    have hsq_r : 2 * (x.b : ℝ) ^ 2 < (x.a : ℝ) ^ 2 := by
      have h1 : ((2 * (x.b * x.b) : ℤ) : ℝ) < ((x.a * x.a : ℤ) : ℝ) := by exact_mod_cast hsq_int
      push_cast at h1
      linarith
    have hv_neg : (x.b : ℝ) * Real.sqrt 2 < 0 := mul_neg_of_neg_of_pos hb_r hsqrt_pos
    have hv_sq : ((x.b : ℝ) * Real.sqrt 2) ^ 2 = 2 * (x.b : ℝ) ^ 2 := by
      rw [mul_pow, hsqrt_sq]; ring
    nlinarith
  · have ha_neg : x.a < 0 := by omega
    have hsq_int : x.a * x.a < 2 * (x.b * x.b) := by omega
    have hb_pos : 0 < x.b := by
      by_contra hnb
      have hb0 : x.b = 0 := by omega
      rw [hb0] at hsq_int
      have : 0 < x.a * x.a := Int.mul_pos_of_neg_of_neg ha_neg ha_neg
      omega
    have ha_r : (x.a : ℝ) < 0 := by exact_mod_cast ha_neg
    have hb_r : (0 : ℝ) < (x.b : ℝ) := by exact_mod_cast hb_pos
    have hsq_r : (x.a : ℝ) ^ 2 < 2 * (x.b : ℝ) ^ 2 := by
      have h1 : ((x.a * x.a : ℤ) : ℝ) < ((2 * (x.b * x.b) : ℤ) : ℝ) := by exact_mod_cast hsq_int
      push_cast at h1
      linarith
    have hv_pos : 0 < (x.b : ℝ) * Real.sqrt 2 := mul_pos hb_r hsqrt_pos
    have hv_sq : ((x.b : ℝ) * Real.sqrt 2) ^ 2 = 2 * (x.b : ℝ) ^ 2 := by
      rw [mul_pow, hsqrt_sq]; ring
    nlinarith
  · exfalso
    have ha2 : 0 < x.a * x.a := Int.mul_pos_of_neg_of_neg (by omega) (by omega)
    have hb2 : 0 < x.b * x.b := Int.mul_pos_of_neg_of_neg (by omega) (by omega)
    omega

private theorem dyadicQToReal_strictMono {p q : PvPCore.DyadicQ} (h : p < q) :
    dyadicQToReal p < dyadicQToReal q := by
  have hsub : 0 < dyadicQToReal (q - p) := by
    change PvPCore.DyadicQ.isPos (q - p) at h
    refine Quotient.inductionOn (q - p) (fun d hd => dyadic_isPos_implies_real_pos hd) h
  rw [map_sub] at hsub
  linarith

/-- Injectivity of `dyadicQToReal : PvPCore.DyadicQ →+* ℝ`. -/
theorem dyadicQToReal_injective : Function.Injective dyadicQToReal := by
  intro p q h
  rcases PvPCore.LinearOrderedCommRing.lt_trichotomy p q with hlt | heq | hgt
  · exact absurd h (ne_of_lt (dyadicQToReal_strictMono hlt))
  · exact heq
  · exact absurd h.symm (ne_of_lt (dyadicQToReal_strictMono hgt))

/-- Exact strict-order equivalence for `dyadicQToReal : PvPCore.DyadicQ →+* ℝ`. -/
theorem dyadicQToReal_lt_iff (p q : PvPCore.DyadicQ) :
    p < q ↔ dyadicQToReal p < dyadicQToReal q := by
  constructor
  · exact dyadicQToReal_strictMono
  · intro hlt
    rcases PvPCore.LinearOrderedCommRing.lt_trichotomy p q with h | rfl | h
    · exact h
    · exact absurd hlt (lt_irrefl _)
    · exact absurd (lt_trans hlt (dyadicQToReal_strictMono h)) (lt_irrefl _)

/-- Exact non-strict order equivalence for `dyadicQToReal : PvPCore.DyadicQ →+* ℝ`. -/
theorem dyadicQToReal_le_iff (p q : PvPCore.DyadicQ) :
    PvPCore.LinearOrderedCommRing.le p q ↔ dyadicQToReal p ≤ dyadicQToReal q := by
  unfold PvPCore.LinearOrderedCommRing.le
  rw [le_iff_lt_or_eq, dyadicQToReal_lt_iff, dyadicQToReal_injective.eq_iff]

/-- Faithful ring homomorphism `PvPCore.ComplexPair PvPCore.DyadicQ →+* ℂ` sending
`⟨re, im⟩ ↦ dyadicQToReal re + dyadicQToReal im * I`. -/
noncomputable def complexPairDyadicToComplex :
    PvPCore.ComplexPair PvPCore.DyadicQ →+* ℂ where
  toFun z := (dyadicQToReal z.re : ℂ) + (dyadicQToReal z.im : ℂ) * Complex.I
  map_one' := by
    change (dyadicQToReal 1 : ℂ) + (dyadicQToReal 0 : ℂ) * Complex.I = 1
    simp
  map_mul' z w := by
    change (dyadicQToReal (z.re * w.re - z.im * w.im) : ℂ) +
        (dyadicQToReal (z.re * w.im + z.im * w.re) : ℂ) * Complex.I =
      ((dyadicQToReal z.re : ℂ) + (dyadicQToReal z.im : ℂ) * Complex.I) *
        ((dyadicQToReal w.re : ℂ) + (dyadicQToReal w.im : ℂ) * Complex.I)
    simp only [map_sub, map_add, map_mul]
    push_cast
    linear_combination (dyadicQToReal z.im : ℂ) * (dyadicQToReal w.im : ℂ) * Complex.I_sq.symm
  map_zero' := by
    change (dyadicQToReal 0 : ℂ) + (dyadicQToReal 0 : ℂ) * Complex.I = 0
    simp
  map_add' z w := by
    change (dyadicQToReal (z.re + w.re) : ℂ) + (dyadicQToReal (z.im + w.im) : ℂ) * Complex.I =
      ((dyadicQToReal z.re : ℂ) + (dyadicQToReal z.im : ℂ) * Complex.I) +
        ((dyadicQToReal w.re : ℂ) + (dyadicQToReal w.im : ℂ) * Complex.I)
    simp only [map_add]
    push_cast
    ring

@[simp]
theorem complexPairDyadicToComplex_re (z : PvPCore.ComplexPair PvPCore.DyadicQ) :
    (complexPairDyadicToComplex z).re = dyadicQToReal z.re := by
  change ((dyadicQToReal z.re : ℂ) + (dyadicQToReal z.im : ℂ) * Complex.I).re = _
  simp

@[simp]
theorem complexPairDyadicToComplex_im (z : PvPCore.ComplexPair PvPCore.DyadicQ) :
    (complexPairDyadicToComplex z).im = dyadicQToReal z.im := by
  change ((dyadicQToReal z.re : ℂ) + (dyadicQToReal z.im : ℂ) * Complex.I).im = _
  simp

/-- Injectivity of `complexPairDyadicToComplex : PvPCore.ComplexPair PvPCore.DyadicQ →+* ℂ`. -/
theorem complexPairDyadicToComplex_injective :
    Function.Injective complexPairDyadicToComplex := by
  intro z w h
  have hre : dyadicQToReal z.re = dyadicQToReal w.re := by
    simpa using congrArg Complex.re h
  have him : dyadicQToReal z.im = dyadicQToReal w.im := by
    simpa using congrArg Complex.im h
  exact PvPCore.ComplexPair.ext (dyadicQToReal_injective hre) (dyadicQToReal_injective him)

/-- Exact compatibility of `PvPCore.ComplexPair.conj` with complex conjugation `starRingEnd ℂ`. -/
theorem complexPairDyadicToComplex_conj (z : PvPCore.ComplexPair PvPCore.DyadicQ) :
    complexPairDyadicToComplex (PvPCore.ComplexPair.conj z) =
      (starRingEnd ℂ) (complexPairDyadicToComplex z) := by
  apply Complex.ext
  · simp [PvPCore.ComplexPair.conj]
  · simp [PvPCore.ComplexPair.conj]

theorem complexPairDyadicToComplex_normSq (z : PvPCore.ComplexPair PvPCore.DyadicQ) :
    dyadicQToReal (PvPCore.ComplexPair.normSq z) =
      Complex.normSq (complexPairDyadicToComplex z) := by
  simp [PvPCore.ComplexPair.normSq, Complex.normSq_apply]

/-- Exact compatibility of `PvPCore.cNormSq` on `Fin n → ComplexPair DyadicQ` with the sum of
Mathlib `Complex.normSq` values. -/
theorem complexPairDyadicToComplex_cNormSq {n : ℕ}
    (v : Fin n → PvPCore.ComplexPair PvPCore.DyadicQ) :
    dyadicQToReal (PvPCore.cNormSq v) =
      ∑ i : Fin n, Complex.normSq (complexPairDyadicToComplex (v i)) := by
  unfold PvPCore.cNormSq
  rw [pvp_finSum_eq_univ_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => complexPairDyadicToComplex_normSq (v i)

/-- Entrywise lift of a `PvPCore.Mat m n (ComplexPair DyadicQ)` matrix to `Matrix (Fin m) (Fin n) ℂ`. -/
noncomputable def complexPairMatToComplex {m n : ℕ}
    (M : PvPCore.Mat m n (PvPCore.ComplexPair PvPCore.DyadicQ)) :
    Matrix (Fin m) (Fin n) ℂ :=
  Matrix.of fun i j => complexPairDyadicToComplex (M i j)

theorem complexPairMatToComplex_injective {m n : ℕ} :
    Function.Injective (complexPairMatToComplex (m := m) (n := n)) := by
  intro A B h
  funext i j
  exact complexPairDyadicToComplex_injective (congrFun (congrFun h i) j)

@[simp]
theorem complexPairMatToComplex_matId (n : ℕ) :
    complexPairMatToComplex (PvPCore.matId n) = (1 : Matrix (Fin n) (Fin n) ℂ) := by
  ext i j
  simp only [complexPairMatToComplex, Matrix.of_apply, PvPCore.matId, Matrix.one_apply]
  split_ifs <;> simp

@[simp]
theorem complexPairMatToComplex_matMul {m k n : ℕ}
    (A : PvPCore.Mat m k (PvPCore.ComplexPair PvPCore.DyadicQ))
    (B : PvPCore.Mat k n (PvPCore.ComplexPair PvPCore.DyadicQ)) :
    complexPairMatToComplex (PvPCore.matMul A B) =
      complexPairMatToComplex A * complexPairMatToComplex B := by
  ext i j
  simp only [complexPairMatToComplex, Matrix.of_apply, PvPCore.matMul, Matrix.mul_apply,
    pvp_finSum_eq_univ_sum, map_sum, map_mul]

@[simp]
theorem complexPairMatToComplex_cAdjoint {m n : ℕ}
    (A : PvPCore.Mat m n (PvPCore.ComplexPair PvPCore.DyadicQ)) :
    complexPairMatToComplex (PvPCore.cAdjoint A) =
      (complexPairMatToComplex A).conjTranspose := by
  ext i j
  simp only [complexPairMatToComplex, Matrix.of_apply, PvPCore.cAdjoint,
    Matrix.conjTranspose_apply, Complex.star_def, complexPairDyadicToComplex_conj]

/-- **Unitary Semantic Equivalence (`isUnitaryMat_iff_complex_unitary`)**:
`PvPCore.IsUnitaryMat U` on `PvPCore.Mat n n (ComplexPair DyadicQ)` holds if and only if the
mapped complex matrix `U_C = complexPairMatToComplex U` satisfies
`U_C.conjTranspose * U_C = 1 ∧ U_C * U_C.conjTranspose = 1`. -/
theorem isUnitaryMat_iff_complex_unitary {n : ℕ}
    (U : PvPCore.Mat n n (PvPCore.ComplexPair PvPCore.DyadicQ)) :
    PvPCore.IsUnitaryMat U ↔
      (complexPairMatToComplex U).conjTranspose * complexPairMatToComplex U = 1 ∧
      complexPairMatToComplex U * (complexPairMatToComplex U).conjTranspose = 1 := by
  unfold PvPCore.IsUnitaryMat
  rw [← complexPairMatToComplex_injective.eq_iff (a := PvPCore.matMul (PvPCore.cAdjoint U) U),
      ← complexPairMatToComplex_injective.eq_iff (a := PvPCore.matMul U (PvPCore.cAdjoint U)),
      complexPairMatToComplex_matMul, complexPairMatToComplex_matMul,
      complexPairMatToComplex_cAdjoint, complexPairMatToComplex_matId]

/-- **Gram-PSD Semantic Validation (`tci_isGramPSD_implies_complex_posSemidef`)**:
Every `PvPCore.tci_IsGramPSD M` matrix over `ComplexPair DyadicQ` maps to a genuine Mathlib
positive-semidefinite complex matrix `Matrix.PosSemidef`, which is Hermitian and satisfies
`0 ≤ (star x ⬝ᵥ M_C.mulVec x).re` for every complex state vector `x : Fin n → ℂ`. -/
theorem tci_isGramPSD_implies_complex_posSemidef {n : ℕ}
    {M : PvPCore.Mat n n (PvPCore.ComplexPair PvPCore.DyadicQ)}
    (hM : PvPCore.tci_IsGramPSD M) :
    let M_C := complexPairMatToComplex M
    M_C.PosSemidef ∧ M_C.IsHermitian ∧
      ∀ x : Fin n → ℂ, 0 ≤ (star x ⬝ᵥ M_C.mulVec x).re := by
  dsimp only
  obtain ⟨k, G, rfl⟩ := hM
  rw [complexPairMatToComplex_matMul, complexPairMatToComplex_cAdjoint]
  let G_C := complexPairMatToComplex G
  have hpsd : (G_C.conjTranspose * G_C).PosSemidef :=
    Matrix.posSemidef_conjTranspose_mul_self G_C
  refine ⟨hpsd, hpsd.isHermitian, fun x => ?_⟩
  have hquad : star x ⬝ᵥ (G_C.conjTranspose * G_C).mulVec x =
      star (G_C.mulVec x) ⬝ᵥ G_C.mulVec x := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
  rw [hquad]
  simp only [dotProduct, Pi.star_apply]
  rw [Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  have hre : (star (G_C.mulVec x i) * G_C.mulVec x i).re =
      (G_C.mulVec x i).re * (G_C.mulVec x i).re +
        (G_C.mulVec x i).im * (G_C.mulVec x i).im := by
    simp [Complex.mul_re]
  rw [hre]
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

end DyadicAndComplexWeld

/-! ### Part 3: Bit-Sliced Finite-Field Validation (`BridgeGF16` & `BridgeGF32`) -/

section FiniteFieldWelds

/-- Wrapper type around `Fin 16` equipping `PvPCore`'s bit-sliced `F_16 = F_2[t]/(t^4 + t + 1)`
operations (`sek_xor16`, `sek_gf16_mul`, `sek_gf16_inv`) with Mathlib's `Field` hierarchy. -/
@[ext]
structure BridgeGF16 where
  val : Fin 16
  deriving DecidableEq, Repr

/-- Canonical equivalence `BridgeGF16 ≃ Fin 16`. -/
def bridgeGF16EquivFin16 : BridgeGF16 ≃ Fin 16 where
  toFun := BridgeGF16.val
  invFun := BridgeGF16.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype BridgeGF16 :=
  Fintype.ofEquiv (Fin 16) bridgeGF16EquivFin16.symm

@[simp]
theorem card_bridgeGF16 : Fintype.card BridgeGF16 = 16 := by
  rw [Fintype.card_congr bridgeGF16EquivFin16, Fintype.card_fin]

instance : Zero BridgeGF16 := ⟨⟨⟨0, by decide⟩⟩⟩
instance : One BridgeGF16 := ⟨⟨⟨1, by decide⟩⟩⟩
instance : Add BridgeGF16 := ⟨fun a b => ⟨PvPCore.sek_xor16 a.val b.val⟩⟩
instance : Neg BridgeGF16 := ⟨fun a => a⟩
instance : Sub BridgeGF16 := ⟨fun a b => ⟨PvPCore.sek_xor16 a.val b.val⟩⟩
instance : Mul BridgeGF16 := ⟨fun a b => ⟨PvPCore.sek_gf16_mul a.val b.val⟩⟩
instance : Inv BridgeGF16 := ⟨fun a => ⟨PvPCore.sek_gf16_inv a.val⟩⟩

private theorem gf16_xor_assoc :
    ∀ a b c : Fin 16,
      PvPCore.sek_xor16 (PvPCore.sek_xor16 a b) c =
        PvPCore.sek_xor16 a (PvPCore.sek_xor16 b c) := by decide +kernel

private theorem gf16_xor_comm :
    ∀ a b : Fin 16, PvPCore.sek_xor16 a b = PvPCore.sek_xor16 b a := by decide +kernel

private theorem gf16_zero_xor :
    ∀ a : Fin 16, PvPCore.sek_xor16 ⟨0, by decide⟩ a = a := by decide +kernel

private theorem gf16_xor_zero :
    ∀ a : Fin 16, PvPCore.sek_xor16 a ⟨0, by decide⟩ = a := by decide +kernel

private theorem gf16_xor_self :
    ∀ a : Fin 16, PvPCore.sek_xor16 a a = ⟨0, by decide⟩ := by decide +kernel

private theorem gf16_mul_assoc :
    ∀ a b c : Fin 16,
      PvPCore.sek_gf16_mul (PvPCore.sek_gf16_mul a b) c =
        PvPCore.sek_gf16_mul a (PvPCore.sek_gf16_mul b c) := by decide +kernel

private theorem gf16_mul_comm :
    ∀ a b : Fin 16, PvPCore.sek_gf16_mul a b = PvPCore.sek_gf16_mul b a := by decide +kernel

private theorem gf16_one_mul :
    ∀ a : Fin 16, PvPCore.sek_gf16_mul ⟨1, by decide⟩ a = a := by decide +kernel

private theorem gf16_mul_one :
    ∀ a : Fin 16, PvPCore.sek_gf16_mul a ⟨1, by decide⟩ = a := by decide +kernel

private theorem gf16_zero_mul :
    ∀ a : Fin 16, PvPCore.sek_gf16_mul ⟨0, by decide⟩ a = ⟨0, by decide⟩ := by decide +kernel

private theorem gf16_mul_zero :
    ∀ a : Fin 16, PvPCore.sek_gf16_mul a ⟨0, by decide⟩ = ⟨0, by decide⟩ := by decide +kernel

private theorem gf16_left_distrib :
    ∀ a b c : Fin 16,
      PvPCore.sek_gf16_mul a (PvPCore.sek_xor16 b c) =
        PvPCore.sek_xor16 (PvPCore.sek_gf16_mul a b) (PvPCore.sek_gf16_mul a c) := by
  decide +kernel

private theorem gf16_right_distrib :
    ∀ a b c : Fin 16,
      PvPCore.sek_gf16_mul (PvPCore.sek_xor16 a b) c =
        PvPCore.sek_xor16 (PvPCore.sek_gf16_mul a c) (PvPCore.sek_gf16_mul b c) := by
  decide +kernel

private theorem gf16_mul_inv :
    ∀ a : Fin 16, a ≠ ⟨0, by decide⟩ →
      PvPCore.sek_gf16_mul a (PvPCore.sek_gf16_inv a) = ⟨1, by decide⟩ := by
  decide +kernel

private theorem gf16_inv_zero :
    PvPCore.sek_gf16_inv ⟨0, by decide⟩ = ⟨0, by decide⟩ := by decide +kernel

instance instCommRingBridgeGF16 : CommRing BridgeGF16 where
  add_assoc a b c := BridgeGF16.ext (gf16_xor_assoc a.val b.val c.val)
  zero_add a := BridgeGF16.ext (gf16_zero_xor a.val)
  add_zero a := BridgeGF16.ext (gf16_xor_zero a.val)
  nsmul := nsmulRec
  add_comm a b := BridgeGF16.ext (gf16_xor_comm a.val b.val)
  sub_eq_add_neg _ _ := rfl
  zsmul := zsmulRec
  neg_add_cancel a := BridgeGF16.ext (gf16_xor_self a.val)
  left_distrib a b c := BridgeGF16.ext (gf16_left_distrib a.val b.val c.val)
  right_distrib a b c := BridgeGF16.ext (gf16_right_distrib a.val b.val c.val)
  zero_mul a := BridgeGF16.ext (gf16_zero_mul a.val)
  mul_zero a := BridgeGF16.ext (gf16_mul_zero a.val)
  mul_assoc a b c := BridgeGF16.ext (gf16_mul_assoc a.val b.val c.val)
  one_mul a := BridgeGF16.ext (gf16_one_mul a.val)
  mul_one a := BridgeGF16.ext (gf16_mul_one a.val)
  npow := npowRec
  mul_comm a b := BridgeGF16.ext (gf16_mul_comm a.val b.val)

/-- Genuine Mathlib `Field` instance on `BridgeGF16`. -/
instance instFieldBridgeGF16 : Field BridgeGF16 where
  exists_pair_ne := ⟨0, 1, by decide⟩
  mul_inv_cancel a ha := BridgeGF16.ext (gf16_mul_inv a.val (fun h => ha (BridgeGF16.ext h)))
  inv_zero := BridgeGF16.ext gf16_inv_zero
  nnqsmul := _
  qsmul := _

theorem bridgeGF16_add_self_eq_zero (x : BridgeGF16) : x + x = 0 :=
  BridgeGF16.ext (gf16_xor_self x.val)

/-- `BridgeGF16` has prime characteristic `2`. -/
instance instCharPBridgeGF16 : CharP BridgeGF16 2 where
  cast_eq_zero_iff n := by
    have h2 : ((2 : ℕ) : BridgeGF16) = 0 := by
      have : ((2 : ℕ) : BridgeGF16) = (1 : BridgeGF16) + 1 := Nat.cast_two
      rw [this, bridgeGF16_add_self_eq_zero]
    have hdiv : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
    conv_lhs => rw [hdiv]
    rw [Nat.cast_add, Nat.cast_mul, h2, zero_mul, zero_add]
    rcases Nat.mod_two_eq_zero_or_one n with hm | hm
    · rw [hm, Nat.cast_zero]
      exact ⟨fun _ => Nat.dvd_of_mod_eq_zero hm, fun _ => rfl⟩
    · rw [hm, Nat.cast_one]
      exact ⟨fun h10 => absurd h10 one_ne_zero,
        fun hdvd => absurd (Nat.mod_eq_zero_of_dvd hdvd) (by omega)⟩

/-- `frobenius BridgeGF16 2` is a `RingHom` executing `x ↦ x^2` and agreeing identically with
`PvPCore.kfj_gf16Sq`. -/
theorem bridgeGF16_frobenius_eq_sq_and_kfj (x : BridgeGF16) :
    frobenius BridgeGF16 2 x = x ^ 2 ∧
    frobenius BridgeGF16 2 x = ⟨PvPCore.kfj_gf16Sq x.val⟩ := by
  refine ⟨rfl, ?_⟩
  change x ^ 2 = ⟨PvPCore.kfj_gf16Sq x.val⟩
  rw [sq]
  rfl

/-- Wrapper type around `Fin 32` equipping `PvPCore`'s bit-sliced `F_32 = F_2[t]/(t^5 + t^2 + 1)`
operations (`pks_xor32`, `pks_gf32_mul`, `pks_gf32_inv`) with Mathlib's `Field` hierarchy. -/
@[ext]
structure BridgeGF32 where
  val : Fin 32
  deriving DecidableEq, Repr

/-- Canonical equivalence `BridgeGF32 ≃ Fin 32`. -/
def bridgeGF32EquivFin32 : BridgeGF32 ≃ Fin 32 where
  toFun := BridgeGF32.val
  invFun := BridgeGF32.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype BridgeGF32 :=
  Fintype.ofEquiv (Fin 32) bridgeGF32EquivFin32.symm

@[simp]
theorem card_bridgeGF32 : Fintype.card BridgeGF32 = 32 := by
  rw [Fintype.card_congr bridgeGF32EquivFin32, Fintype.card_fin]

instance : Zero BridgeGF32 := ⟨⟨⟨0, by decide⟩⟩⟩
instance : One BridgeGF32 := ⟨⟨⟨1, by decide⟩⟩⟩
instance : Add BridgeGF32 := ⟨fun a b => ⟨PvPCore.pks_xor32 a.val b.val⟩⟩
instance : Neg BridgeGF32 := ⟨fun a => a⟩
instance : Sub BridgeGF32 := ⟨fun a b => ⟨PvPCore.pks_xor32 a.val b.val⟩⟩
instance : Mul BridgeGF32 := ⟨fun a b => ⟨PvPCore.pks_gf32_mul a.val b.val⟩⟩
instance : Inv BridgeGF32 := ⟨fun a => ⟨PvPCore.pks_gf32_inv a.val⟩⟩

private theorem gf32_xor_assoc :
    ∀ a b c : Fin 32,
      PvPCore.pks_xor32 (PvPCore.pks_xor32 a b) c =
        PvPCore.pks_xor32 a (PvPCore.pks_xor32 b c) := by decide +kernel

private theorem gf32_xor_comm :
    ∀ a b : Fin 32, PvPCore.pks_xor32 a b = PvPCore.pks_xor32 b a := by decide +kernel

private theorem gf32_zero_xor :
    ∀ a : Fin 32, PvPCore.pks_xor32 ⟨0, by decide⟩ a = a := by decide +kernel

private theorem gf32_xor_zero :
    ∀ a : Fin 32, PvPCore.pks_xor32 a ⟨0, by decide⟩ = a := by decide +kernel

private theorem gf32_xor_self :
    ∀ a : Fin 32, PvPCore.pks_xor32 a a = ⟨0, by decide⟩ := by decide +kernel

private theorem gf32_mul_assoc :
    ∀ a b c : Fin 32,
      PvPCore.pks_gf32_mul (PvPCore.pks_gf32_mul a b) c =
        PvPCore.pks_gf32_mul a (PvPCore.pks_gf32_mul b c) := by decide +kernel

private theorem gf32_mul_comm :
    ∀ a b : Fin 32, PvPCore.pks_gf32_mul a b = PvPCore.pks_gf32_mul b a := by decide +kernel

private theorem gf32_one_mul :
    ∀ a : Fin 32, PvPCore.pks_gf32_mul ⟨1, by decide⟩ a = a := by decide +kernel

private theorem gf32_mul_one :
    ∀ a : Fin 32, PvPCore.pks_gf32_mul a ⟨1, by decide⟩ = a := by decide +kernel

private theorem gf32_zero_mul :
    ∀ a : Fin 32, PvPCore.pks_gf32_mul ⟨0, by decide⟩ a = ⟨0, by decide⟩ := by decide +kernel

private theorem gf32_mul_zero :
    ∀ a : Fin 32, PvPCore.pks_gf32_mul a ⟨0, by decide⟩ = ⟨0, by decide⟩ := by decide +kernel

private theorem gf32_left_distrib :
    ∀ a b c : Fin 32,
      PvPCore.pks_gf32_mul a (PvPCore.pks_xor32 b c) =
        PvPCore.pks_xor32 (PvPCore.pks_gf32_mul a b) (PvPCore.pks_gf32_mul a c) := by
  decide +kernel

private theorem gf32_right_distrib :
    ∀ a b c : Fin 32,
      PvPCore.pks_gf32_mul (PvPCore.pks_xor32 a b) c =
        PvPCore.pks_xor32 (PvPCore.pks_gf32_mul a c) (PvPCore.pks_gf32_mul b c) := by
  intro a b c
  rw [gf32_mul_comm, gf32_left_distrib, gf32_mul_comm c a, gf32_mul_comm c b]

private theorem gf32_mul_inv :
    ∀ a : Fin 32, a ≠ ⟨0, by decide⟩ →
      PvPCore.pks_gf32_mul a (PvPCore.pks_gf32_inv a) = ⟨1, by decide⟩ := by
  intro a ha
  exact PvPCore.pks_gf32_inv_involutive.2.1 a (fun hv => ha (Fin.ext hv))

private theorem gf32_inv_zero :
    PvPCore.pks_gf32_inv ⟨0, by decide⟩ = ⟨0, by decide⟩ := by decide +kernel

instance instCommRingBridgeGF32 : CommRing BridgeGF32 where
  add_assoc a b c := BridgeGF32.ext (gf32_xor_assoc a.val b.val c.val)
  zero_add a := BridgeGF32.ext (gf32_zero_xor a.val)
  add_zero a := BridgeGF32.ext (gf32_xor_zero a.val)
  nsmul := nsmulRec
  add_comm a b := BridgeGF32.ext (gf32_xor_comm a.val b.val)
  sub_eq_add_neg _ _ := rfl
  zsmul := zsmulRec
  neg_add_cancel a := BridgeGF32.ext (gf32_xor_self a.val)
  left_distrib a b c := BridgeGF32.ext (gf32_left_distrib a.val b.val c.val)
  right_distrib a b c := BridgeGF32.ext (gf32_right_distrib a.val b.val c.val)
  zero_mul a := BridgeGF32.ext (gf32_zero_mul a.val)
  mul_zero a := BridgeGF32.ext (gf32_mul_zero a.val)
  mul_assoc a b c := BridgeGF32.ext (gf32_mul_assoc a.val b.val c.val)
  one_mul a := BridgeGF32.ext (gf32_one_mul a.val)
  mul_one a := BridgeGF32.ext (gf32_mul_one a.val)
  npow := npowRec
  mul_comm a b := BridgeGF32.ext (gf32_mul_comm a.val b.val)

/-- Genuine Mathlib `Field` instance on `BridgeGF32`. -/
instance instFieldBridgeGF32 : Field BridgeGF32 where
  exists_pair_ne := ⟨0, 1, by decide⟩
  mul_inv_cancel a ha := BridgeGF32.ext (gf32_mul_inv a.val (fun h => ha (BridgeGF32.ext h)))
  inv_zero := BridgeGF32.ext gf32_inv_zero
  nnqsmul := _
  qsmul := _

theorem bridgeGF32_add_self_eq_zero (x : BridgeGF32) : x + x = 0 :=
  BridgeGF32.ext (gf32_xor_self x.val)

/-- `BridgeGF32` has prime characteristic `2`. -/
instance instCharPBridgeGF32 : CharP BridgeGF32 2 where
  cast_eq_zero_iff n := by
    have h2 : ((2 : ℕ) : BridgeGF32) = 0 := by
      have : ((2 : ℕ) : BridgeGF32) = (1 : BridgeGF32) + 1 := Nat.cast_two
      rw [this, bridgeGF32_add_self_eq_zero]
    have hdiv : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
    conv_lhs => rw [hdiv]
    rw [Nat.cast_add, Nat.cast_mul, h2, zero_mul, zero_add]
    rcases Nat.mod_two_eq_zero_or_one n with hm | hm
    · rw [hm, Nat.cast_zero]
      exact ⟨fun _ => Nat.dvd_of_mod_eq_zero hm, fun _ => rfl⟩
    · rw [hm, Nat.cast_one]
      exact ⟨fun h10 => absurd h10 one_ne_zero,
        fun hdvd => absurd (Nat.mod_eq_zero_of_dvd hdvd) (by omega)⟩

/-- `frobenius BridgeGF32 2` is a `RingHom` executing `x ↦ x^2` on `BridgeGF32`. -/
theorem bridgeGF32_frobenius_eq_sq (x : BridgeGF32) :
    frobenius BridgeGF32 2 x = x ^ 2 := rfl

end FiniteFieldWelds

/-! ### Part 4: `PvPCore.matDet` & `Syntax.bql_circuit_cramer_minor` <-> Mathlib `Matrix.det` Weld -/

section DeterminantCramerWeld

/-- `PvPCore.skipIdx c i` agrees identically with Mathlib's `c.succAbove i`. -/
theorem pvPCoreSkipIdx_eq_succAbove {n : ℕ} (c : Fin (n + 1)) (i : Fin n) :
    PvPCore.skipIdx c i = c.succAbove i := by
  unfold PvPCore.skipIdx Fin.succAbove
  by_cases h : i.val < c.val
  · have hc : i.castSucc < c := h
    simp only [h, hc, ↓reduceIte]
    rfl
  · have hc : ¬ (i.castSucc < c) := h
    simp only [h, hc, ↓reduceIte]
    rfl

/-- `Matrix.of (PvPCore.eraseRowCol M r0 c0)` agrees identically with Mathlib's submatrix
`(Matrix.of M).submatrix r0.succAbove c0.succAbove`. -/
theorem pvPCoreEraseRowCol_eq_submatrix {n : ℕ} {R : Type}
    (M : PvPCore.Mat (n + 1) (n + 1) R) (r0 c0 : Fin (n + 1)) :
    Matrix.of (PvPCore.eraseRowCol M r0 c0) =
      (Matrix.of M).submatrix r0.succAbove c0.succAbove := by
  ext i j
  simp [PvPCore.eraseRowCol, pvPCoreSkipIdx_eq_succAbove]

/-- `PvPCore.altSign k : ℤ` agrees identically with `(-1 : ℤ) ^ k`. -/
theorem pvPCoreAltSign_int_eq_neg_one_pow :
    ∀ k : ℕ, (PvPCore.altSign k : ℤ) = (-1 : ℤ) ^ k
  | 0 => rfl
  | k + 1 => by
      have hsucc : (PvPCore.altSign (k + 1) : ℤ) = -(PvPCore.altSign k : ℤ) := by
        unfold PvPCore.altSign
        rcases Nat.mod_two_eq_zero_or_one k with h | h
        · simp [h, show (k + 1) % 2 ≠ 0 by omega]
        · simp [show k % 2 ≠ 0 by omega, show (k + 1) % 2 = 0 by omega]
      rw [hsucc, pvPCoreAltSign_int_eq_neg_one_pow k, pow_succ]
      ring

/-- **Exact `PvPCore.matDet` <-> Mathlib `Matrix.det` Weld (`pvPCoreMatDet_eq_mathlibDet`)**:
For every dimension `N : ℕ` and every `N × N` integer matrix `A : PvPCore.Mat N N ℤ`,
`PvPCore.matDet A` equals Mathlib's `(Matrix.of A).det` identically. -/
theorem pvPCoreMatDet_eq_mathlibDet :
    ∀ {N : ℕ} (A : PvPCore.Mat N N ℤ), PvPCore.matDet A = (Matrix.of A).det
  | 0, A => by
      simp [PvPCore.matDet]
  | n + 1, A => by
      unfold PvPCore.matDet
      rw [pvp_finSum_eq_univ_sum, Matrix.det_succ_row_zero (Matrix.of A)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pvPCoreAltSign_int_eq_neg_one_pow, pvPCoreMatDet_eq_mathlibDet (PvPCore.eraseRowCol A 0 j),
          pvPCoreEraseRowCol_eq_submatrix, Fin.succAbove_zero]
      rfl

/-- **Mathlib `Matrix.det` Transport of `PvPCore.bql_circuit_cramer_minor`**:
For any `n`-qubit `{H, X, Z, CNOT, Toffoli}` circuit `c : PvPCore.CircuitCode n` and basis states
`x, y : Fin (2 ^ n)`, both `ℤ[√2]` integer matrix components `(A_{x, y}, B_{x, y})` of
`2^{c.length} • evalCircuitMat c` equal signed Mathlib `Matrix.det` cofactor minors of the
unimodular (`det = 1`) integer lower-bidiagonal matrix `Matrix.of (PvPCore.bidiagMat G)`. -/
theorem bql_circuit_cramer_minor_mathlibDet {n : ℕ}
    (c : PvPCore.CircuitCode n) (x y : Fin (2 ^ n)) :
    let m := 2 ^ n + 2 ^ n - 1
    let hm : m + 1 = 2 ^ n + 2 ^ n := by have := Nat.two_pow_pos n; omega
    let G : Fin c.length → PvPCore.Mat (m + 1) (m + 1) ℤ :=
      fun t => PvPCore.relabelSquareMat hm (PvPCore.circuitZSqrt2Blocks c t)
    let L : Matrix (Fin ((c.length + 1) * (m + 1))) (Fin ((c.length + 1) * (m + 1))) ℤ :=
      Matrix.of (PvPCore.bidiagMat G)
    let ixA : Fin (m + 1) := Fin.cast hm.symm (Fin.castAdd (2 ^ n) x)
    let ixB : Fin (m + 1) := Fin.cast hm.symm (Fin.natAdd (2 ^ n) x)
    let jy  : Fin (m + 1) := Fin.cast hm.symm (Fin.castAdd (2 ^ n) y)
    let row0 := PvPCore.blockIdx ⟨0, Nat.succ_pos c.length⟩ jy
    let colA := PvPCore.blockIdx (Fin.last c.length) ixA
    let colB := PvPCore.blockIdx (Fin.last c.length) ixB
    L.det = 1 ∧
    (PvPCore.twiceCircuitAB c).1 x y =
      (-1 : ℤ) ^ (jy.val + (c.length * (m + 1) + ixA.val)) *
        (L.submatrix row0.succAbove colA.succAbove).det ∧
    (PvPCore.twiceCircuitAB c).2 x y =
      (-1 : ℤ) ^ (jy.val + (c.length * (m + 1) + ixB.val)) *
        (L.submatrix row0.succAbove colB.succAbove).det := by
  intro m hm G L ixA ixB jy row0 colA colB
  have hdetL : L.det = 1 := by
    rw [← pvPCoreMatDet_eq_mathlibDet (PvPCore.bidiagMat G)]
    exact PvPCore.bidiag_det_eq_one G
  obtain ⟨hA, hB⟩ := PvPCore.bql_circuit_cramer_minor c x y
  refine ⟨hdetL, ?_, ?_⟩
  · rw [hA, pvPCoreAltSign_int_eq_neg_one_pow, pvPCoreMatDet_eq_mathlibDet,
        pvPCoreEraseRowCol_eq_submatrix]
  · rw [hB, pvPCoreAltSign_int_eq_neg_one_pow, pvPCoreMatDet_eq_mathlibDet,
        pvPCoreEraseRowCol_eq_submatrix]

end DeterminantCramerWeld

end PvPBridge
