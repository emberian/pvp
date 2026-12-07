/-
  PvPCore/CrossedROBPk4Cliff.lean
  The k = 4 Crossed-ROBP Forrelation Cliff: Three-Permutation PromiseBPP Collapse,
  Bounded-Bandwidth Exact Transfer Contraction, Inner Width-2 vs. Width-3 Sharpness,
  Scale-1 Unitary Degree-3 IQP Embedding, and Simultaneously Crossed Lower Bounds
  (Classical.choice-Free, Zero Lean.ofReduceBool).

  Main machine-checked results (all prefixed `crk4_`):
  1. Operator alignment (`crk4_kForrAmplitude_four`), reversal symmetry
     (`crk4_fourForrSum_reverse`), disjoint multiplicativity (`crk4_fourForrSum_appendVec`),
     and outer width-2 exponential decay (`crk4_width2_outer_4forr_exp_decay`).
  2. Three-permutation `PromiseBPP` collapse at `k = 4` (and general right-paired `k`-Forrelation):
     exact `O(n w_3 w_4)` right-paired transfer-matrix evaluation (`crk4_right_paired_transfer_exact`),
     row-`L_1` bound `4^n` (`crk4_rightPairedTransferProd_row_l1_le`), double-Parseval unit `L_2`
     norm (`crk4_right_paired_unit_l2_parseval`, `crk4_tailAmpInt_parseval`), exact rational
     importance unbiasedness and unit second moment (`crk4_three_perm_4forr_importance_expectation`,
     `crk4_three_perm_4forr_importance_second_moment_le_one`), and `B`-sample `P_1^{otimes B}`
     Chebyshev concentration (`crk4_three_perm_4forr_chebyshev_bound`,
     `crk4_left_paired_4forr_chebyshev_bound`).
  3. Same-order `4`-Forrelation exact transfer contraction (`crk4_all_same_order_4forr_transfer`),
     sliding-window bandwidth-`B` permutation compilation (`crk4_band_perm_robp_compile`,
     `crk4_bounded_bandwidth_4forr_exact`), and same-outer inner width-2 exact `GapL` collapse
     (`crk4_width2_inner_same_outer_exact_collapse`).
  4. Exact scale-1 unitary even-odd bent decoupling (`crk4_even_odd_bent_decoupling`,
     `crk4_iqp_amplitude_eq_4forr_exact`), scale-1 bipartite degree-3 `IQP` embedding at width 4
     (`crk4_bipartite_iqp_eq_width4_4forr`), width-3 inner `#SAT` reduction
     (`crk4_width3_inner_4forr_sat_identity`), universal cubic hypergraph and echo-circuit
     completeness (`crk4_crossed_4forr_embeds_cubic_iqp`, `crk4_crossed_4forr_embeds_echo_circuit`),
     and simultaneously crossed two-sided exponential ROBP width + `2^N` sign-problem cliff
     (`crk4_simultaneously_crossed_both_halves_cliff`).
-/

import PvPCore.ROBPForrelationBPPCollapse

namespace PvPCore

open CommRingOps LinearOrderedCommRing

-- ============================================================================
-- Section 1: k = 4 Operator Alignment, Symmetry, Multiplicativity, & Width-2 Decay
-- ============================================================================

private theorem crk4_cubeSum_finSum_comm {R : Type} [CommRingOps R] {a : Nat} :
    {v : Nat} → (F : (Fin v → Bool) → Fin a → R) →
    cubeSum (fun y => finSum (fun k => F y k)) = finSum (fun k => cubeSum (fun y => F y k))
  | 0, _ => rfl
  | _ + 1, F => by
      simp only [cubeSum]
      rw [crk4_cubeSum_finSum_comm (fun y k => F (bsnoc y false) k),
          crk4_cubeSum_finSum_comm (fun y k => F (bsnoc y true) k), ← finSum_add]

private theorem crk4_ratOfInt_cubeSum :
    {v : Nat} → (F : (Fin v → Bool) → Int) →
    cubeSum (fun y => robpk_ratOfInt (F y)) = robpk_ratOfInt (cubeSum F)
  | 0, _ => rfl
  | _ + 1, F => by
      simp only [cubeSum]
      rw [crk4_ratOfInt_cubeSum (fun y => F (bsnoc y false)),
          crk4_ratOfInt_cubeSum (fun y => F (bsnoc y true)), robpk_ratOfInt_add]

private theorem crk4_two_pow_mul_halfQ_pow (r : Nat) :
    (intCast ((2 ^ r : Nat) : Int) : DyadicQ) * npow halfQ r = 1 := by
  induction r with
  | zero => change (intCast 1 : DyadicQ) * 1 = 1; rw [intCast_one, one_mul]
  | succ k ih =>
      rw [Nat.pow_succ, Int.natCast_mul, intCast_mul]
      have hnp : npow halfQ (k + 1) = npow halfQ k * halfQ := rfl
      have h2h : (intCast ((2 : Nat) : Int) : DyadicQ) * halfQ = 1 := by
        show DyadicQ.mk (Dyadic.ofInt 2) * DyadicQ.mk Dyadic.half = 1
        rw [← DyadicQ.mk_mul, ← DyadicQ.mk_one]; exact Quotient.sound (by decide)
      rw [hnp]
      calc (intCast ((2 ^ k : Nat) : Int) : DyadicQ) * intCast ((2 : Nat) : Int) *
              (npow halfQ k * halfQ)
          = ((intCast ((2 ^ k : Nat) : Int) : DyadicQ) * npow halfQ k) *
              ((intCast ((2 : Nat) : Int) : DyadicQ) * halfQ) := by poly_ring_r
        _ = 1 := by rw [ih, h2h, one_mul]

private theorem crk4_halfQ_pos : (0 : DyadicQ) < halfQ := by
  have h2h : (intCast ((2 : Nat) : Int) : DyadicQ) * halfQ = 1 := by
    show DyadicQ.mk (Dyadic.ofInt 2) * DyadicQ.mk Dyadic.half = 1
    rw [← DyadicQ.mk_mul, ← DyadicQ.mk_one]; exact Quotient.sound (by decide)
  have h2pos : (0 : DyadicQ) < intCast ((2 : Nat) : Int) := natCast_pos (by decide)
  rcases LinearOrderedCommRing.lt_trichotomy (0 : DyadicQ) halfQ with hlt | heq | hgt
  · exact hlt
  · exfalso; rw [← heq, mul_zero] at h2h
    have h01 : (0 : DyadicQ) < 1 := LinearOrderedCommRing.zero_lt_one
    rw [← h2h] at h01
    exact LinearOrderedCommRing.lt_irrefl (0 : DyadicQ) h01
  · exfalso
    have hp := LinearOrderedCommRing.mul_pos h2pos ((neg_pos_iff halfQ).mpr hgt)
    have hneg1 : (intCast ((2 : Nat) : Int) : DyadicQ) * (-halfQ) = -1 := by
      calc (intCast ((2 : Nat) : Int) : DyadicQ) * (-halfQ)
          = -((intCast ((2 : Nat) : Int) : DyadicQ) * halfQ) := by poly_ring_r
        _ = -1 := by rw [h2h]
    rw [hneg1] at hp
    exact LinearOrderedCommRing.lt_irrefl (0 : DyadicQ)
      (LinearOrderedCommRing.lt_trans LinearOrderedCommRing.zero_lt_one ((neg_pos_iff 1).mp hp))

private theorem crk4_npow_halfQ_nonneg (r : Nat) : le (0 : DyadicQ) (npow halfQ r) := by
  induction r with
  | zero => exact Or.inl LinearOrderedCommRing.zero_lt_one
  | succ k ih =>
      have hnp : npow halfQ (k + 1) = npow halfQ k * halfQ := rfl
      rw [hnp]; exact mul_nonneg ih (Or.inl crk4_halfQ_pos)

private theorem crk4_intCast_le_dyadic {a b : Int} (hab : a ≤ b) :
    le (intCast a : DyadicQ) (intCast b : DyadicQ) := by
  rw [le_iff_sub_nonneg, ← intCast_sub]
  cases hba : b - a with
  | ofNat m =>
      change le (0 : DyadicQ) (intCast (m : Int))
      rw [intCast_ofNat]
      cases m with
      | zero => right; rfl
      | succ k => left; exact natCast_pos (Nat.succ_pos k)
  | negSucc k =>
      exfalso
      have hnn : 0 ≤ b - a := Int.sub_nonneg.mpr hab
      rw [hba] at hnn
      exact Int.not_le.mpr (Int.negSucc_lt_zero k) hnn

private theorem crk4_intAbs_finSum_le :
    {m : Nat} → (f : Fin m → Int) → intAbs (finSum f) ≤ finSum (fun i => intAbs (f i))
  | 0, _ => Int.le_refl 0
  | m + 1, f => by
      simp only [finSum]
      have htri := intAbs_add_le (finSum (fun i : Fin m => f i.castSucc)) (f (Fin.last m))
      have hih := crk4_intAbs_finSum_le (fun i : Fin m => f i.castSucc)
      exact Int.le_trans htri (Int.add_le_add_right hih _)

private theorem crk4_finSum_le_of_pointwise :
    {m : Nat} → {f g : Fin m → Int} → (∀ i, f i ≤ g i) → finSum f ≤ finSum g
  | 0, _, _, _ => Int.le_refl 0
  | m + 1, _, _, h => by
      simp only [finSum]
      have h1 := crk4_finSum_le_of_pointwise (fun i : Fin m => h i.castSucc)
      have h2 := h (Fin.last m)
      omega

/-- Exact alignment between the `WhiteBoxForrelation` matrix operator `kForrAmplitude [f1, f2, f3, f4]`
    and the explicit phase-sum amplitude `robpk_fourForrAmplitude f1 f2 f3 f4`. -/
theorem crk4_kForrAmplitude_four {n : Nat} (f1 f2 f3 f4 : (Fin n → Bool) → Bool) :
    kForrAmplitude [f1, f2, f3, f4] = robpk_fourForrAmplitude f1 f2 f3 f4 := by
  unfold kForrAmplitude robpk_fourForrAmplitude
  rw [kForrMat_eq_walsh]
  simp only [List.length_cons, List.length_nil, matScale, intCastMat]
  have hlen : (1 + 1 + 1 + 1 + 1) * n = 5 * n := by omega
  rw [hlen]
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
  let A4 := matMul (walshMat n) (matMul (diagBasisIntMat f4) (walshMat n))
  let A3 := matMul (diagBasisIntMat f3) (walshMat n)
  let A2 := matMul (diagBasisIntMat f2) (walshMat n)
  let A1 := matMul (diagBasisIntMat f1) (walshMat n)
  show matMul (matMul (matMul A4 A3) A2) A1 (zeroBasis n) (zeroBasis n) = _
  have hA4_entry : ∀ iz : Fin (2 ^ n), A4 (zeroBasis n) iz = boolWalshInt f4 (basisBits iz) := by
    intro iz; unfold A4
    change finSum (fun iw : Fin (2 ^ n) =>
      walshMat n (zeroBasis n) iw * matMul (diagBasisIntMat f4) (walshMat n) iw iz) = _
    have hr : (fun iw : Fin (2 ^ n) =>
        walshMat n (zeroBasis n) iw * matMul (diagBasisIntMat f4) (walshMat n) iw iz) =
        (fun iw => bsign (xor (f4 (basisBits iw)) (bitVecDot (basisBits iw) (basisBits iz)))) := by
      funext iw
      rw [hwalsh_zero_left, Int.one_mul, hdiag, walshMat_eq_basisBits, hphase_int, bsign_xor]
    rw [hr, hfin_cube (fun w => bsign (xor (f4 w) (bitVecDot w (basisBits iz))))]; rfl
  have hA21_entry : ∀ iy : Fin (2 ^ n),
      matMul A2 A1 iy (zeroBasis n) = bsign (f2 (basisBits iy)) * boolWalshInt f1 (basisBits iy) := by
    intro iy; unfold A2 A1
    rw [matMul_assoc (diagBasisIntMat f2), hdiag]; congr 1
    change finSum (fun ix : Fin (2 ^ n) =>
      walshMat n iy ix * matMul (diagBasisIntMat f1) (walshMat n) ix (zeroBasis n)) = _
    have hr : (fun ix : Fin (2 ^ n) =>
        walshMat n iy ix * matMul (diagBasisIntMat f1) (walshMat n) ix (zeroBasis n)) =
        (fun ix => bsign (xor (f1 (basisBits ix)) (bitVecDot (basisBits ix) (basisBits iy)))) := by
      funext ix
      rw [hdiag, hwalsh_zero_right, Int.mul_one, walshMat_eq_basisBits, hphase_int,
          bitVecDot_comm (basisBits iy) (basisBits ix), bsign_xor]
      poly_ring_r
    rw [hr, hfin_cube (fun x => bsign (xor (f1 x) (bitVecDot x (basisBits iy))))]; rfl
  have hA3_entry : ∀ iz iy : Fin (2 ^ n),
      A3 iz iy = bsign (f3 (basisBits iz)) * bsign (bitVecDot (basisBits iy) (basisBits iz)) := by
    intro iz iy; unfold A3
    rw [hdiag, walshMat_eq_basisBits, hphase_int, bitVecDot_comm (basisBits iz) (basisBits iy)]
  rw [matMul_assoc (matMul A4 A3) A2 A1]
  change finSum (fun iy : Fin (2 ^ n) =>
    matMul A4 A3 (zeroBasis n) iy * matMul A2 A1 iy (zeroBasis n)) = _
  have hterm : ∀ iy : Fin (2 ^ n),
      matMul A4 A3 (zeroBasis n) iy * matMul A2 A1 iy (zeroBasis n) =
      cubeSum (fun z : Fin n → Bool =>
        boolWalshInt f1 (basisBits iy) *
          bsign (xor (xor (f2 (basisBits iy)) (bitVecDot (basisBits iy) z)) (f3 z)) *
          boolWalshInt f4 z) := by
    intro iy
    rw [hA21_entry iy]
    change finSum (fun iz : Fin (2 ^ n) => A4 (zeroBasis n) iz * A3 iz iy) * _ = _
    rw [← finSum_mul_right]
    have hinner : (fun iz : Fin (2 ^ n) =>
        A4 (zeroBasis n) iz * A3 iz iy *
          (bsign (f2 (basisBits iy)) * boolWalshInt f1 (basisBits iy))) =
        (fun iz => boolWalshInt f1 (basisBits iy) *
          bsign (xor (xor (f2 (basisBits iy)) (bitVecDot (basisBits iy) (basisBits iz)))
                     (f3 (basisBits iz))) *
          boolWalshInt f4 (basisBits iz)) := by
      funext iz
      rw [hA4_entry iz, hA3_entry iz iy, bsign_xor, bsign_xor]
      poly_ring_r
    rw [hinner, hfin_cube (fun z =>
      boolWalshInt f1 (basisBits iy) *
        bsign (xor (xor (f2 (basisBits iy)) (bitVecDot (basisBits iy) z)) (f3 z)) *
        boolWalshInt f4 z)]
  rw [finSum_congr hterm, hfin_cube (fun y =>
    cubeSum (fun z : Fin n → Bool =>
      boolWalshInt f1 y * bsign (xor (xor (f2 y) (bitVecDot y z)) (f3 z)) * boolWalshInt f4 z)),
      ← robpk_fourForrSum_eq_walsh_bilin]

/-- Left-right reversal symmetry of integer `4`-Forrelation:
    `robpk_fourForrSum f1 f2 f3 f4 = robpk_fourForrSum f4 f3 f2 f1`. -/
theorem crk4_fourForrSum_reverse {n : Nat} (f1 f2 f3 f4 : (Fin n → Bool) → Bool) :
    robpk_fourForrSum f1 f2 f3 f4 = robpk_fourForrSum f4 f3 f2 f1 := by
  rw [robpk_fourForrSum_eq_walsh_bilin, robpk_fourForrSum_eq_walsh_bilin, cubeSum_comm]
  congr 1; funext z; congr 1; funext y
  rw [bitVecDot_comm y z, bsign_xor, bsign_xor, bsign_xor, bsign_xor]
  poly_ring_r

/-- Left-right reversal symmetry of normalized `4`-Forrelation amplitude. -/
theorem crk4_fourForrAmplitude_reverse {n : Nat} (f1 f2 f3 f4 : (Fin n → Bool) → Bool) :
    robpk_fourForrAmplitude f1 f2 f3 f4 = robpk_fourForrAmplitude f4 f3 f2 f1 := by
  unfold robpk_fourForrAmplitude; rw [crk4_fourForrSum_reverse]

private theorem crk4_bitVecDot_appendVec {n1 n2 : Nat}
    (a1 b1 : Fin n1 → Bool) (a2 b2 : Fin n2 → Bool) :
    bitVecDot (appendVec a1 a2) (appendVec b1 b2) = xor (bitVecDot a1 b1) (bitVecDot a2 b2) := by
  unfold bitVecDot
  have hsplit : ∀ (m : Nat) (p : Fin (n1 + m) → Bool),
      finXor p = xor (finXor (fun i : Fin n1 => p (Fin.castAdd m i)))
                     (finXor (fun j : Fin m => p (Fin.natAdd n1 j))) := by
    intro m; induction m with
    | zero =>
        intro p
        have h0 : finXor (fun j : Fin 0 => p (Fin.natAdd n1 j)) = false := rfl
        rw [h0, Bool.xor_false]
        rfl
    | succ m ih =>
        intro p
        simp only [finXor]
        have hcast : ∀ i : Fin n1, (Fin.castAdd (m + 1) i) = (Fin.castAdd m i).castSucc := fun _ => rfl
        have hnat : ∀ j : Fin m, (Fin.natAdd n1 j.castSucc) = (Fin.natAdd n1 j).castSucc := fun _ => rfl
        have hlast : Fin.natAdd n1 (Fin.last m) = Fin.last (n1 + m) := by ext; simp [Fin.val_last]
        have hih := ih (fun i : Fin (n1 + m) => p i.castSucc)
        change ((finXor fun i : Fin (n1 + m) => p i.castSucc) ^^ p (Fin.last (n1 + m))) = _
        rw [hih]
        simp only [hcast, hnat, hlast]
        cases finXor (fun i : Fin n1 => p (Fin.castAdd m i).castSucc) <;>
          cases finXor (fun j : Fin m => p (Fin.natAdd n1 j).castSucc) <;>
          cases p (Fin.last (n1 + m)) <;> rfl
  rw [hsplit n2]
  congr 1
  · apply finXor_congr; intro i
    have h1 : appendVec a1 a2 (Fin.castAdd n2 i) = a1 i := by
      unfold appendVec; simp [i.isLt]
    have h2 : appendVec b1 b2 (Fin.castAdd n2 i) = b1 i := by
      unfold appendVec; simp [i.isLt]
    rw [h1, h2]
  · apply finXor_congr; intro j
    have h1 : appendVec a1 a2 (Fin.natAdd n1 j) = a2 j := by
      unfold appendVec
      have hge : ¬ ((Fin.natAdd n1 j).val < n1) := by simp
      simp only [hge, ↓reduceDIte]; congr 1; ext; simp
    have h2 : appendVec b1 b2 (Fin.natAdd n1 j) = b2 j := by
      unfold appendVec
      have hge : ¬ ((Fin.natAdd n1 j).val < n1) := by simp
      simp only [hge, ↓reduceDIte]; congr 1; ext; simp
    rw [h1, h2]

private theorem crk4_appendVec_split {n1 n2 : Nat} (x : Fin (n1 + n2) → Bool) :
    appendVec (splitLeft x) (splitRight x) = x := by
  funext i; unfold appendVec splitLeft splitRight
  by_cases hi : i.val < n1
  · simp [hi]
  · simp only [hi, ↓reduceDIte]; congr 1; ext; dsimp only [Fin.natAdd]; omega

private theorem crk4_boolWalshInt_appendVec {n1 n2 : Nat}
    (f : (Fin n1 → Bool) → Bool) (g : (Fin n2 → Bool) → Bool)
    (y1 : Fin n1 → Bool) (y2 : Fin n2 → Bool) :
    boolWalshInt (fun x => xor (f (splitLeft x)) (g (splitRight x))) (appendVec y1 y2) =
      boolWalshInt f y1 * boolWalshInt g y2 := by
  unfold boolWalshInt
  have hrew : (fun x : Fin (n1 + n2) → Bool =>
      bsign (xor (xor (f (splitLeft x)) (g (splitRight x))) (bitVecDot x (appendVec y1 y2)))) =
      (fun x => bsign (xor (xor (f (splitLeft x)) (g (splitRight x)))
                           (bitVecDot (appendVec (splitLeft x) (splitRight x)) (appendVec y1 y2)))) := by
    funext x; rw [crk4_appendVec_split x]
  rw [hrew, cubeSum_appendVec (fun x1 x2 =>
    bsign (xor (xor (f x1) (g x2)) (bitVecDot (appendVec x1 x2) (appendVec y1 y2))))]
  have hinner : ∀ x1 : Fin n1 → Bool,
      cubeSum (fun x2 : Fin n2 → Bool =>
        bsign (xor (xor (f x1) (g x2)) (bitVecDot (appendVec x1 x2) (appendVec y1 y2)))) =
      bsign (xor (f x1) (bitVecDot x1 y1)) * boolWalshInt g y2 := by
    intro x1
    unfold boolWalshInt
    rw [← cubeSum_mul_left]
    congr 1; funext x2
    rw [crk4_bitVecDot_appendVec, bsign_xor, bsign_xor, bsign_xor, bsign_xor, bsign_xor]
    poly_ring_r
  simp only [hinner, cubeSum_mul_right]; rfl

/-- Exact multiplicativity of `4`-Forrelation across disjoint wire blocks `Fin (n1 + n2)`. -/
theorem crk4_fourForrSum_appendVec {n1 n2 : Nat}
    (f1 f2 f3 f4 : (Fin n1 → Bool) → Bool)
    (g1 g2 g3 g4 : (Fin n2 → Bool) → Bool) :
    robpk_fourForrSum
      (fun x => xor (f1 (splitLeft x)) (g1 (splitRight x)))
      (fun x => xor (f2 (splitLeft x)) (g2 (splitRight x)))
      (fun x => xor (f3 (splitLeft x)) (g3 (splitRight x)))
      (fun x => xor (f4 (splitLeft x)) (g4 (splitRight x))) =
    robpk_fourForrSum f1 f2 f3 f4 * robpk_fourForrSum g1 g2 g3 g4 := by
  rw [robpk_fourForrSum_eq_walsh_bilin, robpk_fourForrSum_eq_walsh_bilin,
      robpk_fourForrSum_eq_walsh_bilin]
  let F1 := fun x : Fin (n1 + n2) → Bool => xor (f1 (splitLeft x)) (g1 (splitRight x))
  let F2 := fun x : Fin (n1 + n2) → Bool => xor (f2 (splitLeft x)) (g2 (splitRight x))
  let F3 := fun x : Fin (n1 + n2) → Bool => xor (f3 (splitLeft x)) (g3 (splitRight x))
  let F4 := fun x : Fin (n1 + n2) → Bool => xor (f4 (splitLeft x)) (g4 (splitRight x))
  have hrew_y : (fun y : Fin (n1 + n2) → Bool =>
      cubeSum (fun z : Fin (n1 + n2) → Bool =>
        boolWalshInt F1 y * bsign (xor (xor (F2 y) (bitVecDot y z)) (F3 z)) * boolWalshInt F4 z)) =
      (fun y =>
        cubeSum (fun z : Fin (n1 + n2) → Bool =>
          boolWalshInt F1 (appendVec (splitLeft y) (splitRight y)) *
          bsign (xor (xor (F2 (appendVec (splitLeft y) (splitRight y)))
                          (bitVecDot (appendVec (splitLeft y) (splitRight y)) z))
                     (F3 z)) *
          boolWalshInt F4 z)) := by
    funext y; rw [crk4_appendVec_split y]
  change cubeSum (fun y => cubeSum (fun z =>
    boolWalshInt F1 y * bsign (xor (xor (F2 y) (bitVecDot y z)) (F3 z)) * boolWalshInt F4 z)) = _
  rw [hrew_y, cubeSum_appendVec (fun y1 y2 =>
    cubeSum (fun z : Fin (n1 + n2) → Bool =>
      boolWalshInt F1 (appendVec y1 y2) *
      bsign (xor (xor (F2 (appendVec y1 y2)) (bitVecDot (appendVec y1 y2) z)) (F3 z)) *
      boolWalshInt F4 z))]
  have hinner : ∀ (y1 : Fin n1 → Bool) (y2 : Fin n2 → Bool),
      cubeSum (fun z : Fin (n1 + n2) → Bool =>
        boolWalshInt F1 (appendVec y1 y2) *
        bsign (xor (xor (F2 (appendVec y1 y2)) (bitVecDot (appendVec y1 y2) z)) (F3 z)) *
        boolWalshInt F4 z) =
      cubeSum (fun z1 : Fin n1 → Bool =>
        boolWalshInt f1 y1 * bsign (xor (xor (f2 y1) (bitVecDot y1 z1)) (f3 z1)) * boolWalshInt f4 z1) *
      cubeSum (fun z2 : Fin n2 → Bool =>
        boolWalshInt g1 y2 * bsign (xor (xor (g2 y2) (bitVecDot y2 z2)) (g3 z2)) * boolWalshInt g4 z2) := by
    intro y1 y2
    have hrew_z : (fun z : Fin (n1 + n2) → Bool =>
        boolWalshInt F1 (appendVec y1 y2) *
        bsign (xor (xor (F2 (appendVec y1 y2)) (bitVecDot (appendVec y1 y2) z)) (F3 z)) *
        boolWalshInt F4 z) =
        (fun z =>
          boolWalshInt F1 (appendVec y1 y2) *
          bsign (xor (xor (F2 (appendVec y1 y2))
                          (bitVecDot (appendVec y1 y2) (appendVec (splitLeft z) (splitRight z))))
                     (F3 (appendVec (splitLeft z) (splitRight z)))) *
          boolWalshInt F4 (appendVec (splitLeft z) (splitRight z))) := by
      funext z; rw [crk4_appendVec_split z]
    rw [hrew_z, cubeSum_appendVec (fun z1 z2 =>
      boolWalshInt F1 (appendVec y1 y2) *
      bsign (xor (xor (F2 (appendVec y1 y2)) (bitVecDot (appendVec y1 y2) (appendVec z1 z2)))
                 (F3 (appendVec z1 z2))) *
      boolWalshInt F4 (appendVec z1 z2))]
    have hpt : ∀ (z1 : Fin n1 → Bool) (z2 : Fin n2 → Bool),
        boolWalshInt F1 (appendVec y1 y2) *
        bsign (xor (xor (F2 (appendVec y1 y2)) (bitVecDot (appendVec y1 y2) (appendVec z1 z2)))
                   (F3 (appendVec z1 z2))) *
        boolWalshInt F4 (appendVec z1 z2) =
        (boolWalshInt f1 y1 * bsign (xor (xor (f2 y1) (bitVecDot y1 z1)) (f3 z1)) * boolWalshInt f4 z1) *
        (boolWalshInt g1 y2 * bsign (xor (xor (g2 y2) (bitVecDot y2 z2)) (g3 z2)) * boolWalshInt g4 z2) := by
      intro z1 z2
      dsimp only [F1, F2, F3, F4]
      rw [crk4_boolWalshInt_appendVec, crk4_boolWalshInt_appendVec,
          splitLeft_appendVec, splitRight_appendVec, splitLeft_appendVec, splitRight_appendVec,
          crk4_bitVecDot_appendVec]
      rw [bsign_xor, bsign_xor, bsign_xor, bsign_xor, bsign_xor,
          bsign_xor, bsign_xor, bsign_xor, bsign_xor]
      poly_ring_r
    simp only [hpt, cubeSum_mul_left, cubeSum_mul_right]
  simp only [hinner, cubeSum_mul_left, cubeSum_mul_right]

private theorem crk4_permuted_walsh_l1_eq {n w : Nat}
    (P : ROBP n w) (π π_inv : Fin n → Fin n)
    (hL : ∀ i, π_inv (π i) = i) (hR : ∀ i, π (π_inv i) = i) :
    cubeSum (fun α : Fin n → Bool => intAbs (boolWalshInt (robpk_permEval P π) α)) =
      cubeSum (fun α : Fin n → Bool => intAbs (boolWalshInt P.eval α)) := by
  have hwalsh_perm : ∀ α : Fin n → Bool,
      boolWalshInt (robpk_permEval P π) α = boolWalshInt P.eval (fun i => α (π i)) := by
    intro α
    unfold boolWalshInt robpk_permEval
    let σ : (Fin n → Bool) → (Fin n → Bool) := fun x i => x (π i)
    let ρ : (Fin n → Bool) → (Fin n → Bool) := fun x i => x (π_inv i)
    have hσL : ∀ x, ρ (σ x) = x := fun x => funext fun i => by dsimp [σ, ρ]; rw [hR i]
    have hσR : ∀ x, σ (ρ x) = x := fun x => funext fun i => by dsimp [σ, ρ]; rw [hL i]
    rw [← cubeSum_bijection ρ σ hσR hσL]
    congr 1; funext x
    have hpx : (fun i => ρ x (π i)) = x := hσR x
    have hdot : bitVecDot (ρ x) α = bitVecDot x (σ α) := by
      have h := bitVecDot_perm π π_inv hL hR (ρ x) α
      rw [hpx] at h; exact h.symm
    rw [hpx, hdot]
  simp only [hwalsh_perm]
  let σ : (Fin n → Bool) → (Fin n → Bool) := fun α i => α (π i)
  let ρ : (Fin n → Bool) → (Fin n → Bool) := fun α i => α (π_inv i)
  have hσL : ∀ α, ρ (σ α) = α := fun α => funext fun i => by dsimp [σ, ρ]; rw [hR i]
  have hσR : ∀ α, σ (ρ α) = α := fun α => funext fun i => by dsimp [σ, ρ]; rw [hL i]
  exact cubeSum_bijection σ ρ hσL hσR (fun α => intAbs (boolWalshInt P.eval α))

/-- **Outer Width-2 Exponential Decay at `k = 4` (`crk4_width2_outer_4forr_exp_decay`)**:
    whenever both outer ROBPs `P1, P4 : ROBP n 2` have width `2` (under arbitrary wire
    bijections `π1, π4`), for EVERY pair of arbitrary middle Boolean functions `f2, f3`:
    1. `|S_4(P1 ∘ π1, f2, f3, P4 ∘ π4)| ≤ (n + 1)^2 * 2^{2n}`,
    2. `Phi_4(P1 ∘ π1, f2, f3, P4 ∘ π4)^2 ≤ (n + 1)^4 * (1/2)^n` in `DyadicQ`. -/
theorem crk4_width2_outer_4forr_exp_decay {n : Nat}
    (P1 P4 : ROBP n 2)
    (π1 π1_inv π4 π4_inv : Fin n → Fin n)
    (hL1 : ∀ i, π1_inv (π1 i) = i) (hR1 : ∀ i, π1 (π1_inv i) = i)
    (hL4 : ∀ i, π4_inv (π4 i) = i) (hR4 : ∀ i, π4 (π4_inv i) = i)
    (f2 f3 : (Fin n → Bool) → Bool) :
    let f1 := robpk_permEval P1 π1
    let f4 := robpk_permEval P4 π4
    let B : Int := ((n + 1 : Nat) : Int) * ((n + 1 : Nat) : Int)
    intAbs (robpk_fourForrSum f1 f2 f3 f4) ≤ B * ((2 ^ (2 * n) : Nat) : Int) ∧
    le (robpk_fourForrAmplitude f1 f2 f3 f4 * robpk_fourForrAmplitude f1 f2 f3 f4)
       (intCast (B * B) * npow halfQ n) := by
  intro f1 f4 B
  have hL1_1 : cubeSum (fun y : Fin n → Bool => intAbs (boolWalshInt f1 y)) ≤
      ((n + 1 : Nat) : Int) * (2 ^ n : Int) := by
    rw [crk4_permuted_walsh_l1_eq P1 π1 π1_inv hL1 hR1]
    exact width2_robp_fourier_l1_le P1
  have hL1_4 : cubeSum (fun z : Fin n → Bool => intAbs (boolWalshInt f4 z)) ≤
      ((n + 1 : Nat) : Int) * (2 ^ n : Int) := by
    rw [crk4_permuted_walsh_l1_eq P4 π4 π4_inv hL4 hR4]
    exact width2_robp_fourier_l1_le P4
  have hnn1 : 0 ≤ cubeSum (fun y : Fin n → Bool => intAbs (boolWalshInt f1 y)) := by
    have h := cubeSum_le_cubeSum_int (f := fun _ => (0 : Int)) (fun y => intAbs_nonneg (boolWalshInt f1 y))
    rwa [cubeSum_zero_const] at h
  have hnn4 : 0 ≤ cubeSum (fun z : Fin n → Bool => intAbs (boolWalshInt f4 z)) := by
    have h := cubeSum_le_cubeSum_int (f := fun _ => (0 : Int)) (fun z => intAbs_nonneg (boolWalshInt f4 z))
    rwa [cubeSum_zero_const] at h
  have hS_le_prod : intAbs (robpk_fourForrSum f1 f2 f3 f4) ≤
      cubeSum (fun y : Fin n → Bool => intAbs (boolWalshInt f1 y)) *
        cubeSum (fun z : Fin n → Bool => intAbs (boolWalshInt f4 z)) := by
    rw [robpk_fourForrSum_eq_walsh_bilin]
    refine Int.le_trans (intAbs_cubeSum_le _) ?_
    have hpt : ∀ y : Fin n → Bool,
        intAbs (cubeSum (fun z : Fin n → Bool =>
          boolWalshInt f1 y * bsign (xor (xor (f2 y) (bitVecDot y z)) (f3 z)) * boolWalshInt f4 z)) ≤
        intAbs (boolWalshInt f1 y) * cubeSum (fun z : Fin n → Bool => intAbs (boolWalshInt f4 z)) := by
      intro y
      refine Int.le_trans (intAbs_cubeSum_le _) ?_
      rw [← cubeSum_mul_left]
      apply cubeSum_le_cubeSum_int; intro z
      rw [intAbs_mul, intAbs_mul, intAbs_bsign, Int.mul_one]
      exact Int.le_refl _
    have hs := cubeSum_le_cubeSum_int hpt
    rwa [cubeSum_mul_right] at hs
  have hprod_le : cubeSum (fun y : Fin n → Bool => intAbs (boolWalshInt f1 y)) *
      cubeSum (fun z : Fin n → Bool => intAbs (boolWalshInt f4 z)) ≤
      B * ((2 ^ (2 * n) : Nat) : Int) := by
    have hbn : 0 ≤ ((n + 1 : Nat) : Int) * (2 ^ n : Int) :=
      Int.mul_nonneg (Int.natCast_nonneg _) (Int.pow_nonneg (by decide))
    have h1 := Int.mul_le_mul_of_nonneg_right hL1_1 hnn4
    have h2 := Int.mul_le_mul_of_nonneg_left hL1_4 hbn
    have h3 := Int.le_trans h1 h2
    have heq : (((n + 1 : Nat) : Int) * (2 ^ n : Int)) * (((n + 1 : Nat) : Int) * (2 ^ n : Int)) =
        B * ((2 ^ (2 * n) : Nat) : Int) := by
      have h2p : (2 ^ n : Int) * (2 ^ n : Int) = ((2 ^ (2 * n) : Nat) : Int) := by
        rw [← Int.pow_add]
        have h2n : n + n = 2 * n := by omega
        rw [h2n]; norm_cast
      dsimp only [B]
      calc (((n + 1 : Nat) : Int) * (2 ^ n : Int)) * (((n + 1 : Nat) : Int) * (2 ^ n : Int))
          = (((n + 1 : Nat) : Int) * ((n + 1 : Nat) : Int)) * ((2 ^ n : Int) * (2 ^ n : Int)) := by poly_ring_r
        _ = (((n + 1 : Nat) : Int) * ((n + 1 : Nat) : Int)) * ((2 ^ (2 * n) : Nat) : Int) := by rw [h2p]
    rwa [heq] at h3
  have hS : intAbs (robpk_fourForrSum f1 f2 f3 f4) ≤ B * ((2 ^ (2 * n) : Nat) : Int) :=
    Int.le_trans hS_le_prod hprod_le
  refine ⟨hS, ?_⟩
  have hS_sq : robpk_fourForrSum f1 f2 f3 f4 * robpk_fourForrSum f1 f2 f3 f4 ≤
      (B * B) * ((2 ^ (4 * n) : Nat) : Int) := by
    have hab := intAbs_le_iff.mp hS
    have h1 : 0 ≤ (B * ((2 ^ (2 * n) : Nat) : Int) - robpk_fourForrSum f1 f2 f3 f4) *
                  (robpk_fourForrSum f1 f2 f3 f4 + B * ((2 ^ (2 * n) : Nat) : Int)) :=
      Int.mul_nonneg (by omega) (by omega)
    have h2 : (B * ((2 ^ (2 * n) : Nat) : Int) - robpk_fourForrSum f1 f2 f3 f4) *
              (robpk_fourForrSum f1 f2 f3 f4 + B * ((2 ^ (2 * n) : Nat) : Int)) =
              (B * ((2 ^ (2 * n) : Nat) : Int)) * (B * ((2 ^ (2 * n) : Nat) : Int)) -
              robpk_fourForrSum f1 f2 f3 f4 * robpk_fourForrSum f1 f2 f3 f4 := by poly_ring_r
    rw [h2] at h1
    have hpow4 : ((2 ^ (2 * n) : Nat) : Int) * ((2 ^ (2 * n) : Nat) : Int) = ((2 ^ (4 * n) : Nat) : Int) := by
      rw [← Int.natCast_mul, ← Nat.pow_add]; congr 1; congr 1; omega
    have hrew : (B * ((2 ^ (2 * n) : Nat) : Int)) * (B * ((2 ^ (2 * n) : Nat) : Int)) =
        (B * B) * ((2 ^ (4 * n) : Nat) : Int) := by
      calc (B * ((2 ^ (2 * n) : Nat) : Int)) * (B * ((2 ^ (2 * n) : Nat) : Int))
          = (B * B) * (((2 ^ (2 * n) : Nat) : Int) * ((2 ^ (2 * n) : Nat) : Int)) := by poly_ring_r
        _ = (B * B) * ((2 ^ (4 * n) : Nat) : Int) := by rw [hpow4]
    omega
  unfold robpk_fourForrAmplitude
  have hPhi_sq : (npow invSqrt2Q (5 * n) * intCast (robpk_fourForrSum f1 f2 f3 f4)) *
      (npow invSqrt2Q (5 * n) * intCast (robpk_fourForrSum f1 f2 f3 f4)) =
      npow halfQ (5 * n) * intCast (robpk_fourForrSum f1 f2 f3 f4 * robpk_fourForrSum f1 f2 f3 f4) := by
    rw [intCast_mul]
    calc (npow invSqrt2Q (5 * n) * intCast (robpk_fourForrSum f1 f2 f3 f4)) *
         (npow invSqrt2Q (5 * n) * intCast (robpk_fourForrSum f1 f2 f3 f4))
        = (npow invSqrt2Q (5 * n) * npow invSqrt2Q (5 * n)) *
          (intCast (robpk_fourForrSum f1 f2 f3 f4) * intCast (robpk_fourForrSum f1 f2 f3 f4)) := by poly_ring_r
      _ = npow halfQ (5 * n) *
          (intCast (robpk_fourForrSum f1 f2 f3 f4) * intCast (robpk_fourForrSum f1 f2 f3 f4)) := by
            rw [invSqrt2Q_npow_sq]
  rw [hPhi_sq]
  have hmul := mul_le_mul_of_nonneg_left_ord (crk4_npow_halfQ_nonneg (5 * n)) (crk4_intCast_le_dyadic hS_sq)
  have hrhs : npow halfQ (5 * n) * intCast ((B * B) * ((2 ^ (4 * n) : Nat) : Int)) =
      intCast (B * B) * npow halfQ n := by
    rw [intCast_mul]
    have h5 : 5 * n = 4 * n + n := by omega
    rw [h5, npow_add]
    calc (npow halfQ (4 * n) * npow halfQ n) * (intCast (B * B) * intCast ((2 ^ (4 * n) : Nat) : Int))
        = (intCast ((2 ^ (4 * n) : Nat) : Int) * npow halfQ (4 * n)) * (intCast (B * B) * npow halfQ n) := by poly_ring_r
      _ = intCast (B * B) * npow halfQ n := by rw [crk4_two_pow_mul_halfQ_pow (4 * n), one_mul]
  rwa [hrhs] at hmul

-- ============================================================================
-- Section 2: Three-Permutation PromiseBPP Collapse at k = 4 (and General Tail)
-- ============================================================================

/-- Unnormalized integer right-half amplitude for `4`-Forrelation at fixed `y`:
    `H_{3,4,int}(f3, f4; y) = ∑_{z, w} (-1)^{y·z ⊕ f3(z) ⊕ z·w ⊕ f4(w)}`. -/
def crk4_rightHalfAmpInt {n : Nat} (f3 f4 : (Fin n → Bool) → Bool) (y : Fin n → Bool) : Int :=
  cubeSum (fun z : Fin n → Bool =>
    cubeSum (fun w : Fin n → Bool =>
      bsign (xor (xor (xor (bitVecDot y z) (f3 z)) (bitVecDot z w)) (f4 w))))

/-- Walsh representation `H_{3,4,int}(f3, f4; y) = walshIntFn (z ↦ (-1)^{f3(z)} W(f4, z)) y`. -/
theorem crk4_rightHalfAmpInt_eq_walsh {n : Nat} (f3 f4 : (Fin n → Bool) → Bool) (y : Fin n → Bool) :
    crk4_rightHalfAmpInt f3 f4 y =
      walshIntFn (fun z => bsign (f3 z) * boolWalshInt f4 z) y := by
  unfold crk4_rightHalfAmpInt walshIntFn boolWalshInt
  congr 1; funext z
  dsimp only
  rw [← cubeSum_mul_left, ← cubeSum_mul_right]
  congr 1; funext w
  rw [bsign_xor, bsign_xor, bsign_xor, bsign_xor, bitVecDot_comm y z, bitVecDot_comm z w]
  poly_ring_r

/-- Factorization of `robpk_fourForrSum` through the right-half amplitude `H_{3,4,int}(y)`. -/
theorem crk4_fourForrSum_eq_rightHalf {n : Nat} (f1 f2 f3 f4 : (Fin n → Bool) → Bool) :
    robpk_fourForrSum f1 f2 f3 f4 =
      cubeSum (fun y : Fin n → Bool =>
        boolWalshInt f1 y * bsign (f2 y) * crk4_rightHalfAmpInt f3 f4 y) := by
  rw [robpk_fourForrSum_eq_walsh_bilin]
  congr 1; funext y
  rw [crk4_rightHalfAmpInt_eq_walsh]
  unfold walshIntFn
  rw [← cubeSum_mul_left]
  congr 1; funext z
  rw [bsign_xor, bsign_xor, bitVecDot_comm z y]
  poly_ring_r

/-- Single-layer `(w3 * w4) × (w3 * w4)` integer transfer matrix for same-order right-paired
    ROBPs `(P3, P4)` at external bit `α_i`:
    `T^{(i)}(α_i) = (A_0 ⊗ B_0 + A_0 ⊗ B_1) + (-1)^{α_i} (A_1 ⊗ B_0 - A_1 ⊗ B_1)`. -/
def crk4_rightPairedLayerMat {n w3 w4 : Nat}
    (P3 : ROBP n w3) (P4 : ROBP n w4) (α : Fin n → Bool) (i : Fin n) :
    Mat (w3 * w4) (w3 * w4) Int :=
  matAdd
    (matAdd (robpMatKron (P3.transMat i false) (P4.transMat i false))
            (robpMatKron (P3.transMat i false) (P4.transMat i true)))
    (matScale (bsign (α i))
      (matSub (robpMatKron (P3.transMat i true) (P4.transMat i false))
              (robpMatKron (P3.transMat i true) (P4.transMat i true))))

/-- Exact `n`-step `(w3 * w4) × (w3 * w4)` right-paired transfer-matrix product. -/
def crk4_rightPairedTransferProd :
    {n w3 w4 : Nat} → ROBP n w3 → ROBP n w4 → (Fin n → Bool) → Mat (w3 * w4) (w3 * w4) Int
  | 0, w3, w4, _, _, _ => matId (w3 * w4)
  | _ + 1, _, _, P3, P4, α =>
      matMul (crk4_rightPairedTransferProd P3.dropLast P4.dropLast (fun j => α j.castSucc))
             (crk4_rightPairedLayerMat P3 P4 α (Fin.last _))

private theorem crk4_bitVecDot_bsnoc {n : Nat} (x y : Fin n → Bool) (a b : Bool) :
    bitVecDot (bsnoc x a) (bsnoc y b) = xor (bitVecDot x y) (a && b) := by
  unfold bitVecDot
  simp only [finXor, bsnoc_last]
  congr 1
  apply finXor_congr; intro j
  rw [bsnoc_castSucc, bsnoc_castSucc]

private theorem crk4_rightPairedLayerMat_entry_expand {n w3 w4 : Nat}
    (P3 : ROBP n w3) (P4 : ROBP n w4) (α : Fin n → Bool) (i : Fin n)
    (s3 t3 : Fin w3) (s4 t4 : Fin w4) :
    crk4_rightPairedLayerMat P3 P4 α i (pairFin s3 s4) (pairFin t3 t4) =
      ((if P3.step i false s3 = t3 ∧ P4.step i false s4 = t4 then (1 : Int) else 0) +
       (if P3.step i false s3 = t3 ∧ P4.step i true s4 = t4 then (1 : Int) else 0)) +
      bsign (α i) *
        ((if P3.step i true s3 = t3 ∧ P4.step i false s4 = t4 then (1 : Int) else 0) -
         (if P3.step i true s3 = t3 ∧ P4.step i true s4 = t4 then (1 : Int) else 0)) := by
  unfold crk4_rightPairedLayerMat matAdd matSub matScale
  simp only [robpMatKron_pairFin, ROBP.transMat]
  have hite : ∀ (p q : Prop) [Decidable p] [Decidable q],
      (if p then (1 : Int) else 0) * (if q then (1 : Int) else 0) = if p ∧ q then 1 else 0 := by
    intro p q _ _; by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
  rw [hite, hite, hite, hite]

theorem crk4_rightPairedTransferProd_entry :
    {n w3 w4 : Nat} → (P3 : ROBP n w3) → (P4 : ROBP n w4) → (α : Fin n → Bool) →
    (s3 t3 : Fin w3) → (s4 t4 : Fin w4) →
    crk4_rightPairedTransferProd P3 P4 α (pairFin s3 s4) (pairFin t3 t4) =
      cubeSum (fun z : Fin n → Bool => cubeSum (fun w : Fin n → Bool =>
        if P3.runFrom s3 z = t3 ∧ P4.runFrom s4 w = t4 then
          bsign (xor (bitVecDot α z) (bitVecDot z w))
        else 0))
  | 0, w3, w4, P3, P4, α, s3, t3, s4, t4 => by
      simp only [crk4_rightPairedTransferProd, matId, cubeSum, ROBP.runFrom]
      have hd1 : bitVecDot α (fun k : Fin 0 => k.elim0) = false := rfl
      have hd2 : bitVecDot (fun k : Fin 0 => k.elim0) (fun k : Fin 0 => k.elim0) = false := rfl
      rw [hd1, hd2]
      by_cases h1 : s3 = t3 <;> by_cases h2 : s4 = t4
      · subst h1; subst h2; simp [bsign]
      · have hne : pairFin s3 s4 ≠ pairFin t3 t4 := fun h => h2 (pairFin_inj h).2
        simp only [hne, h2, and_false, ↓reduceIte]
      · have hne : pairFin s3 s4 ≠ pairFin t3 t4 := fun h => h1 (pairFin_inj h).1
        simp only [hne, h1, false_and, ↓reduceIte]
      · have hne : pairFin s3 s4 ≠ pairFin t3 t4 := fun h => h1 (pairFin_inj h).1
        simp only [hne, h1, false_and, ↓reduceIte]
  | n + 1, w3, w4, P3, P4, α, s3, t3, s4, t4 => by
      simp only [crk4_rightPairedTransferProd, matMul]
      rw [robpFinSum_prod]
      have hih : ∀ (m3 : Fin w3) (m4 : Fin w4),
          crk4_rightPairedTransferProd P3.dropLast P4.dropLast (fun j => α j.castSucc)
              (pairFin s3 s4) (pairFin m3 m4) *
            crk4_rightPairedLayerMat P3 P4 α (Fin.last n) (pairFin m3 m4) (pairFin t3 t4) =
          cubeSum (fun z : Fin n → Bool => cubeSum (fun w : Fin n → Bool =>
            (if P3.dropLast.runFrom s3 z = m3 ∧ P4.dropLast.runFrom s4 w = m4 then
              bsign (xor (bitVecDot (fun j => α j.castSucc) z) (bitVecDot z w))
            else 0) * crk4_rightPairedLayerMat P3 P4 α (Fin.last n) (pairFin m3 m4) (pairFin t3 t4))) := by
        intro m3 m4
        rw [crk4_rightPairedTransferProd_entry P3.dropLast P4.dropLast (fun j => α j.castSucc) s3 m3 s4 m4,
            ← cubeSum_mul_right]
        congr 1; funext z; rw [← cubeSum_mul_right]
      simp only [hih]
      have hswap : finSum (fun m3 : Fin w3 => finSum (fun m4 : Fin w4 =>
            cubeSum (fun z : Fin n → Bool => cubeSum (fun w : Fin n → Bool =>
              (if P3.dropLast.runFrom s3 z = m3 ∧ P4.dropLast.runFrom s4 w = m4 then
                bsign (xor (bitVecDot (fun j => α j.castSucc) z) (bitVecDot z w))
              else 0) * crk4_rightPairedLayerMat P3 P4 α (Fin.last n) (pairFin m3 m4) (pairFin t3 t4))))) =
          cubeSum (fun z : Fin n → Bool => cubeSum (fun w : Fin n → Bool =>
            finSum (fun m3 : Fin w3 => finSum (fun m4 : Fin w4 =>
              (if P3.dropLast.runFrom s3 z = m3 ∧ P4.dropLast.runFrom s4 w = m4 then
                bsign (xor (bitVecDot (fun j => α j.castSucc) z) (bitVecDot z w))
              else 0) * crk4_rightPairedLayerMat P3 P4 α (Fin.last n) (pairFin m3 m4) (pairFin t3 t4))))) := by
        have h1 : ∀ m3 : Fin w3,
            finSum (fun m4 : Fin w4 => cubeSum (fun z : Fin n → Bool => cubeSum (fun w : Fin n → Bool =>
              (if P3.dropLast.runFrom s3 z = m3 ∧ P4.dropLast.runFrom s4 w = m4 then
                bsign (xor (bitVecDot (fun j => α j.castSucc) z) (bitVecDot z w))
              else 0) * crk4_rightPairedLayerMat P3 P4 α (Fin.last n) (pairFin m3 m4) (pairFin t3 t4)))) =
            cubeSum (fun z : Fin n → Bool => finSum (fun m4 : Fin w4 => cubeSum (fun w : Fin n → Bool =>
              (if P3.dropLast.runFrom s3 z = m3 ∧ P4.dropLast.runFrom s4 w = m4 then
                bsign (xor (bitVecDot (fun j => α j.castSucc) z) (bitVecDot z w))
              else 0) * crk4_rightPairedLayerMat P3 P4 α (Fin.last n) (pairFin m3 m4) (pairFin t3 t4)))) :=
          fun m3 => (crk4_cubeSum_finSum_comm _).symm
        simp only [h1]
        rw [← crk4_cubeSum_finSum_comm]
        congr 1; funext z
        have h2 : ∀ m3 : Fin w3,
            finSum (fun m4 : Fin w4 => cubeSum (fun w : Fin n → Bool =>
              (if P3.dropLast.runFrom s3 z = m3 ∧ P4.dropLast.runFrom s4 w = m4 then
                bsign (xor (bitVecDot (fun j => α j.castSucc) z) (bitVecDot z w))
              else 0) * crk4_rightPairedLayerMat P3 P4 α (Fin.last n) (pairFin m3 m4) (pairFin t3 t4))) =
            cubeSum (fun w : Fin n → Bool => finSum (fun m4 : Fin w4 =>
              (if P3.dropLast.runFrom s3 z = m3 ∧ P4.dropLast.runFrom s4 w = m4 then
                bsign (xor (bitVecDot (fun j => α j.castSucc) z) (bitVecDot z w))
              else 0) * crk4_rightPairedLayerMat P3 P4 α (Fin.last n) (pairFin m3 m4) (pairFin t3 t4))) :=
          fun m3 => (crk4_cubeSum_finSum_comm _).symm
        simp only [h2]
        exact (crk4_cubeSum_finSum_comm _).symm
      rw [hswap]
      have hcol : ∀ (z w : Fin n → Bool),
          finSum (fun m3 : Fin w3 => finSum (fun m4 : Fin w4 =>
            (if P3.dropLast.runFrom s3 z = m3 ∧ P4.dropLast.runFrom s4 w = m4 then
              bsign (xor (bitVecDot (fun j => α j.castSucc) z) (bitVecDot z w))
            else 0) * crk4_rightPairedLayerMat P3 P4 α (Fin.last n) (pairFin m3 m4) (pairFin t3 t4))) =
          bsign (xor (bitVecDot (fun j => α j.castSucc) z) (bitVecDot z w)) *
            crk4_rightPairedLayerMat P3 P4 α (Fin.last n)
              (pairFin (P3.dropLast.runFrom s3 z) (P4.dropLast.runFrom s4 w)) (pairFin t3 t4) := by
        intro z w
        let mz := P3.dropLast.runFrom s3 z
        let mw := P4.dropLast.runFrom s4 w
        rw [finSum_eq_single mz (fun m3 hm3 => by
          apply finSum_eq_zero; intro m4
          have hne : ¬ (mz = m3 ∧ mw = m4) := fun h => hm3 h.1.symm
          simp [mz, mw, hne])]
        rw [finSum_eq_single mw (fun m4 hm4 => by
          have hne : mw ≠ m4 := fun h => hm4 h.symm
          simp only [mz, mw] at hne ⊢
          simp only [hne, and_false, ↓reduceIte, Int.zero_mul])]
        simp [mz, mw]
      simp only [hcol]
      conv => rhs; simp only [cubeSum, ← cubeSum_add]
      congr 1; funext z; congr 1; funext w
      rw [crk4_rightPairedLayerMat_entry_expand, P3.runFrom_bsnoc, P3.runFrom_bsnoc,
          P4.runFrom_bsnoc, P4.runFrom_bsnoc]
      have hα_eta : α = bsnoc (fun j : Fin n => α j.castSucc) (α (Fin.last n)) := (bsnoc_eta α).symm
      have hd : ∀ (a : Bool),
          bitVecDot α (bsnoc z a) = xor (bitVecDot (fun j : Fin n => α j.castSucc) z) (α (Fin.last n) && a) := by
        intro a; conv => lhs; rw [hα_eta]; rw [crk4_bitVecDot_bsnoc]
      rw [hd false, hd true,
          crk4_bitVecDot_bsnoc, crk4_bitVecDot_bsnoc, crk4_bitVecDot_bsnoc, crk4_bitVecDot_bsnoc]
      simp only [Bool.and_false, Bool.and_true, Bool.xor_false]
      have hterm : ∀ (p : Prop) [Decidable p] (c : Int),
          c * (if p then (1 : Int) else 0) = if p then c else 0 := by
        intro p _ c; by_cases hp : p <;> simp [hp]
      have hmul_sub_bs : ∀ (a0 b0 : Bool),
          bsign (xor (xor a0 (α (Fin.last n))) (xor b0 true)) =
            -(bsign (xor a0 b0) * bsign (α (Fin.last n))) := by
        intro a0 b0; cases a0 <;> cases b0 <;> cases α (Fin.last n) <;> rfl
      have hmul_add_bs : ∀ (a0 b0 : Bool),
          bsign (xor (xor a0 (α (Fin.last n))) b0) =
            bsign (xor a0 b0) * bsign (α (Fin.last n)) := by
        intro a0 b0; cases a0 <;> cases b0 <;> cases α (Fin.last n) <;> rfl
      rw [hmul_add_bs, hmul_sub_bs]
      have hneg : ∀ (p : Prop) [Decidable p] (c : Int),
          (if p then -c else (0 : Int)) = -(if p then c else 0) := by
        intro p _ c; by_cases hp : p <;> simp [hp]
      rw [hneg]
      have hexp : ∀ (c d e1 e2 e3 e4 : Int),
          c * ((e1 + e2) + d * (e3 - e4)) =
            (c * e1 + c * e2) + ((c * d) * e3 - (c * d) * e4) := by
        intro c d e1 e2 e3 e4; poly_ring_r
      rw [hexp, hterm, hterm, hterm, hterm, Int.sub_eq_add_neg]

/-- **Exact Right-Paired Transfer-Matrix Theorem (`crk4_right_paired_transfer_exact`)**:
    for ANY two ROBPs `P3 : ROBP n w3`, `P4 : ROBP n w4` sharing a common arbitrary wire
    bijection `(σR, σR_inv)` and ANY `y : Fin n → Bool`, the right-half amplitude
    `H_{3,4,int}(P3 ∘ σR, P4 ∘ σR; y)` equals the exact `n`-step `(w3 * w4)`-state
    transfer-matrix contraction at `i ↦ y (σR i)`. -/
theorem crk4_right_paired_transfer_exact {n w3 w4 : Nat}
    (P3 : ROBP n w3) (P4 : ROBP n w4)
    (σR σR_inv : Fin n → Fin n)
    (hL : ∀ i, σR_inv (σR i) = i) (hR : ∀ i, σR (σR_inv i) = i)
    (y : Fin n → Bool) :
    crk4_rightHalfAmpInt (robpk_permEval P3 σR) (robpk_permEval P4 σR) y =
      finSum (fun c : Fin (w3 * w4) =>
        crk4_rightPairedTransferProd P3 P4 (fun i => y (σR i)) (pairFin P3.start P4.start) c *
          bsign (xor (P3.accept (fstFin c)) (P4.accept (sndFin c)))) := by
  have hperm : crk4_rightHalfAmpInt (robpk_permEval P3 σR) (robpk_permEval P4 σR) y =
      crk4_rightHalfAmpInt P3.eval P4.eval (fun i => y (σR i)) := by
    unfold crk4_rightHalfAmpInt robpk_permEval
    let act : (Fin n → Bool) → (Fin n → Bool) := fun x i => x (σR i)
    let inv : (Fin n → Bool) → (Fin n → Bool) := fun x i => x (σR_inv i)
    have hactL : ∀ x, inv (act x) = x := fun x => funext fun i => by dsimp [act, inv]; rw [hR i]
    have hactR : ∀ x, act (inv x) = x := fun x => funext fun i => by dsimp [act, inv]; rw [hL i]
    rw [← cubeSum_bijection inv act hactR hactL]
    congr 1; funext z
    rw [← cubeSum_bijection inv act hactR hactL]
    congr 1; funext w
    have hz : (fun t => inv z (σR t)) = z := hactR z
    have hw : (fun t => inv w (σR t)) = w := hactR w
    have hdot1 : bitVecDot y (inv z) = bitVecDot (act y) z := by
      have h := bitVecDot_perm σR σR_inv hL hR y (inv z)
      rw [hz] at h; exact h.symm
    have hdot2 : bitVecDot (inv z) (inv w) = bitVecDot z w := by
      have h := bitVecDot_perm σR σR_inv hL hR (inv z) (inv w)
      rw [hz, hw] at h; exact h.symm
    rw [hz, hw, hdot1, hdot2]
  rw [hperm]
  let α : Fin n → Bool := fun i => y (σR i)
  rw [robpFinSum_prod]
  have hterm : ∀ (t3 : Fin w3) (t4 : Fin w4),
      crk4_rightPairedTransferProd P3 P4 α (pairFin P3.start P4.start) (pairFin t3 t4) *
        bsign (xor (P3.accept (fstFin (pairFin t3 t4))) (P4.accept (sndFin (pairFin t3 t4)))) =
      cubeSum (fun z : Fin n → Bool => cubeSum (fun w : Fin n → Bool =>
        if P3.run z = t3 ∧ P4.run w = t4 then
          bsign (xor (xor (xor (bitVecDot α z) (P3.eval z)) (bitVecDot z w)) (P4.eval w))
        else 0)) := by
    intro t3 t4
    rw [fstFin_pairFin, sndFin_pairFin,
        crk4_rightPairedTransferProd_entry P3 P4 α P3.start t3 P4.start t4,
        ← cubeSum_mul_right]
    congr 1; funext z; rw [← cubeSum_mul_right]; congr 1; funext w
    by_cases h : P3.run z = t3 ∧ P4.run w = t4
    · rcases h with ⟨h1, h2⟩
      simp only [ROBP.run] at h1 h2
      simp only [h1, h2, and_self, ↓reduceIte, ROBP.eval, ROBP.run]
      rw [bsign_xor, bsign_xor, bsign_xor, bsign_xor, bsign_xor]
      poly_ring_r
    · have h' : ¬ (P3.runFrom P3.start z = t3 ∧ P4.runFrom P4.start w = t4) := h
      rw [ite_eq_right h, ite_eq_right h', Int.zero_mul]
  change crk4_rightHalfAmpInt P3.eval P4.eval α =
      finSum (fun t3 : Fin w3 => finSum (fun t4 : Fin w4 =>
        crk4_rightPairedTransferProd P3 P4 α (pairFin P3.start P4.start) (pairFin t3 t4) *
          bsign (xor (P3.accept (fstFin (pairFin t3 t4))) (P4.accept (sndFin (pairFin t3 t4))))))
  simp only [hterm]
  have hswap : finSum (fun t3 : Fin w3 => finSum (fun t4 : Fin w4 =>
        cubeSum (fun z : Fin n → Bool => cubeSum (fun w : Fin n → Bool =>
          if P3.run z = t3 ∧ P4.run w = t4 then
            bsign (xor (xor (xor (bitVecDot α z) (P3.eval z)) (bitVecDot z w)) (P4.eval w))
          else 0)))) =
      cubeSum (fun z : Fin n → Bool => cubeSum (fun w : Fin n → Bool =>
        finSum (fun t3 : Fin w3 => finSum (fun t4 : Fin w4 =>
          if P3.run z = t3 ∧ P4.run w = t4 then
            bsign (xor (xor (xor (bitVecDot α z) (P3.eval z)) (bitVecDot z w)) (P4.eval w))
          else 0)))) := by
    have h1 : ∀ t3 : Fin w3,
        finSum (fun t4 : Fin w4 => cubeSum (fun z : Fin n → Bool => cubeSum (fun w : Fin n → Bool =>
          if P3.run z = t3 ∧ P4.run w = t4 then
            bsign (xor (xor (xor (bitVecDot α z) (P3.eval z)) (bitVecDot z w)) (P4.eval w))
          else 0))) =
        cubeSum (fun z : Fin n → Bool => finSum (fun t4 : Fin w4 => cubeSum (fun w : Fin n → Bool =>
          if P3.run z = t3 ∧ P4.run w = t4 then
            bsign (xor (xor (xor (bitVecDot α z) (P3.eval z)) (bitVecDot z w)) (P4.eval w))
          else 0))) := fun t3 => (crk4_cubeSum_finSum_comm _).symm
    simp only [h1]
    rw [← crk4_cubeSum_finSum_comm]
    congr 1; funext z
    have h2 : ∀ t3 : Fin w3,
        finSum (fun t4 : Fin w4 => cubeSum (fun w : Fin n → Bool =>
          if P3.run z = t3 ∧ P4.run w = t4 then
            bsign (xor (xor (xor (bitVecDot α z) (P3.eval z)) (bitVecDot z w)) (P4.eval w))
          else 0)) =
        cubeSum (fun w : Fin n → Bool => finSum (fun t4 : Fin w4 =>
          if P3.run z = t3 ∧ P4.run w = t4 then
            bsign (xor (xor (xor (bitVecDot α z) (P3.eval z)) (bitVecDot z w)) (P4.eval w))
          else 0)) := fun t3 => (crk4_cubeSum_finSum_comm _).symm
    simp only [h2]
    exact (crk4_cubeSum_finSum_comm _).symm
  rw [hswap]
  have hcol : ∀ (z w : Fin n → Bool),
      finSum (fun t3 : Fin w3 => finSum (fun t4 : Fin w4 =>
        if P3.run z = t3 ∧ P4.run w = t4 then
          bsign (xor (xor (xor (bitVecDot α z) (P3.eval z)) (bitVecDot z w)) (P4.eval w))
        else 0)) =
      bsign (xor (xor (xor (bitVecDot α z) (P3.eval z)) (bitVecDot z w)) (P4.eval w)) := by
    intro z w
    rw [finSum_eq_single (P3.run z) (fun t3 ht3 => by
      apply finSum_eq_zero; intro t4
      have hne : ¬ (P3.run z = t3 ∧ P4.run w = t4) := fun h => ht3 h.1.symm
      simp [hne])]
    rw [finSum_eq_single (P4.run w) (fun t4 ht4 => by
      have hne : P4.run w ≠ t4 := fun h => ht4 h.symm
      simp only [hne, and_false, ↓reduceIte])]
    simp
  simp only [hcol]; rfl

/-- Row-`L_1` bound on `crk4_rightPairedTransferProd`: every row sums in absolute value to
    at most `4^n = 2^{2n}`, certifying signed `(2n + 2)`-bit integer arithmetic. -/
theorem crk4_rightPairedTransferProd_row_l1_le :
    {n w3 w4 : Nat} → (P3 : ROBP n w3) → (P4 : ROBP n w4) → (α : Fin n → Bool) →
    (s : Fin (w3 * w4)) →
    finSum (fun t : Fin (w3 * w4) => intAbs (crk4_rightPairedTransferProd P3 P4 α s t)) ≤
      ((2 ^ (2 * n) : Nat) : Int)
  | 0, w3, w4, _, _, _, s => by
      simp only [crk4_rightPairedTransferProd, matId, Nat.mul_zero, Nat.pow_zero]
      rw [finSum_eq_single s (fun t ht => by
        have hne : s ≠ t := fun h => ht h.symm
        rw [ite_eq_right hne]; rfl)]
      rw [ite_eq_left rfl]; exact Int.le_refl 1
  | n + 1, w3, w4, P3, P4, α, s => by
      have hstep : ∀ t : Fin (w3 * w4),
          intAbs (crk4_rightPairedTransferProd P3 P4 α s t) ≤
            finSum (fun m : Fin (w3 * w4) =>
              intAbs (crk4_rightPairedTransferProd P3.dropLast P4.dropLast (fun j => α j.castSucc) s m) *
              intAbs (crk4_rightPairedLayerMat P3 P4 α (Fin.last n) m t)) := by
        intro t
        simp only [crk4_rightPairedTransferProd, matMul]
        have htri := crk4_intAbs_finSum_le (fun m : Fin (w3 * w4) =>
          crk4_rightPairedTransferProd P3.dropLast P4.dropLast (fun j => α j.castSucc) s m *
          crk4_rightPairedLayerMat P3 P4 α (Fin.last n) m t)
        have hrew : (fun m : Fin (w3 * w4) =>
            intAbs (crk4_rightPairedTransferProd P3.dropLast P4.dropLast (fun j => α j.castSucc) s m *
              crk4_rightPairedLayerMat P3 P4 α (Fin.last n) m t)) =
            (fun m =>
              intAbs (crk4_rightPairedTransferProd P3.dropLast P4.dropLast (fun j => α j.castSucc) s m) *
              intAbs (crk4_rightPairedLayerMat P3 P4 α (Fin.last n) m t)) :=
          funext fun m => intAbs_mul _ _
        rw [hrew] at htri; exact htri
      have hsum1 := crk4_finSum_le_of_pointwise hstep
      rw [finSum_comm] at hsum1
      have hrow_layer : ∀ m : Fin (w3 * w4),
          finSum (fun t : Fin (w3 * w4) =>
            intAbs (crk4_rightPairedLayerMat P3 P4 α (Fin.last n) m t)) ≤ 4 := by
        intro m
        rw [← pairFin_fstFin_sndFin m, robpFinSum_prod]
        let m3 := fstFin m
        let m4 := sndFin m
        have hpt : ∀ (t3 : Fin w3) (t4 : Fin w4),
            intAbs (crk4_rightPairedLayerMat P3 P4 α (Fin.last n) (pairFin m3 m4) (pairFin t3 t4)) ≤
              (if P3.step (Fin.last n) false m3 = t3 ∧ P4.step (Fin.last n) false m4 = t4 then (1 : Int) else 0) +
              (if P3.step (Fin.last n) false m3 = t3 ∧ P4.step (Fin.last n) true m4 = t4 then (1 : Int) else 0) +
              (if P3.step (Fin.last n) true m3 = t3 ∧ P4.step (Fin.last n) false m4 = t4 then (1 : Int) else 0) +
              (if P3.step (Fin.last n) true m3 = t3 ∧ P4.step (Fin.last n) true m4 = t4 then (1 : Int) else 0) := by
          intro t3 t4
          rw [crk4_rightPairedLayerMat_entry_expand]
          have htri1 := intAbs_add_le
            ((if P3.step (Fin.last n) false m3 = t3 ∧ P4.step (Fin.last n) false m4 = t4 then (1 : Int) else 0) +
             (if P3.step (Fin.last n) false m3 = t3 ∧ P4.step (Fin.last n) true m4 = t4 then (1 : Int) else 0))
            (bsign (α (Fin.last n)) *
              ((if P3.step (Fin.last n) true m3 = t3 ∧ P4.step (Fin.last n) false m4 = t4 then (1 : Int) else 0) -
               (if P3.step (Fin.last n) true m3 = t3 ∧ P4.step (Fin.last n) true m4 = t4 then (1 : Int) else 0)))
          have ha : ∀ (p : Prop) [Decidable p],
              intAbs (if p then (1 : Int) else 0) = if p then 1 else 0 := by
            intro p _; by_cases hp : p
            · rw [ite_eq_left hp]; rfl
            · rw [ite_eq_right hp]; rfl
          have hb1 := intAbs_add_le
            (if P3.step (Fin.last n) false m3 = t3 ∧ P4.step (Fin.last n) false m4 = t4 then (1 : Int) else 0)
            (if P3.step (Fin.last n) false m3 = t3 ∧ P4.step (Fin.last n) true m4 = t4 then (1 : Int) else 0)
          rw [ha, ha] at hb1
          have hb2 : intAbs (bsign (α (Fin.last n)) *
              ((if P3.step (Fin.last n) true m3 = t3 ∧ P4.step (Fin.last n) false m4 = t4 then (1 : Int) else 0) -
               (if P3.step (Fin.last n) true m3 = t3 ∧ P4.step (Fin.last n) true m4 = t4 then (1 : Int) else 0))) ≤
              (if P3.step (Fin.last n) true m3 = t3 ∧ P4.step (Fin.last n) false m4 = t4 then (1 : Int) else 0) +
              (if P3.step (Fin.last n) true m3 = t3 ∧ P4.step (Fin.last n) true m4 = t4 then (1 : Int) else 0) := by
            rw [intAbs_mul, intAbs_bsign, Int.one_mul, Int.sub_eq_add_neg]
            have ht := intAbs_add_le
              (if P3.step (Fin.last n) true m3 = t3 ∧ P4.step (Fin.last n) false m4 = t4 then (1 : Int) else 0)
              (-(if P3.step (Fin.last n) true m3 = t3 ∧ P4.step (Fin.last n) true m4 = t4 then (1 : Int) else 0))
            have hneg : ∀ x : Int, intAbs (-x) = intAbs x := intAbs_neg
            rw [hneg, ha, ha] at ht; exact ht
          omega
        have hs1 := crk4_finSum_le_of_pointwise (fun t3 => crk4_finSum_le_of_pointwise (hpt t3))
        have hunit : ∀ (a3 : Fin w3) (a4 : Fin w4),
            finSum (fun t3 : Fin w3 => finSum (fun t4 : Fin w4 =>
              if a3 = t3 ∧ a4 = t4 then (1 : Int) else 0)) = 1 := by
          intro a3 a4
          rw [finSum_eq_single a3 (fun t3 ht3 => by
            apply finSum_eq_zero; intro t4
            have hne : ¬ (a3 = t3 ∧ a4 = t4) := fun h => ht3 h.1.symm
            simp [hne])]
          rw [finSum_eq_single a4 (fun t4 ht4 => by
            have hne : a4 ≠ t4 := fun h => ht4 h.symm
            simp only [hne, and_false, ↓reduceIte])]
          simp
        simp only [finSum_add] at hs1
        rw [hunit, hunit, hunit, hunit] at hs1
        exact hs1
      have hsum2 : finSum (fun m : Fin (w3 * w4) =>
          finSum (fun t : Fin (w3 * w4) =>
            intAbs (crk4_rightPairedTransferProd P3.dropLast P4.dropLast (fun j => α j.castSucc) s m) *
            intAbs (crk4_rightPairedLayerMat P3 P4 α (Fin.last n) m t))) ≤
          4 * finSum (fun m : Fin (w3 * w4) =>
            intAbs (crk4_rightPairedTransferProd P3.dropLast P4.dropLast (fun j => α j.castSucc) s m)) := by
        rw [← finSum_mul_left]
        apply crk4_finSum_le_of_pointwise; intro m
        rw [finSum_mul_left, Int.mul_comm 4]
        exact Int.mul_le_mul_of_nonneg_left (hrow_layer m) (intAbs_nonneg _)
      have hih := crk4_rightPairedTransferProd_row_l1_le P3.dropLast P4.dropLast (fun j => α j.castSucc) s
      have h4pow : ((2 ^ (2 * (n + 1)) : Nat) : Int) = 4 * ((2 ^ (2 * n) : Nat) : Int) := by
        have h1 : 2 * (n + 1) = 2 * n + 2 := by omega
        rw [h1, Nat.pow_add, Int.natCast_mul]
        change ((2 ^ (2 * n) : Nat) : Int) * 4 = 4 * ((2 ^ (2 * n) : Nat) : Int)
        poly_ring_r
      rw [h4pow]
      have h4ih := Int.mul_le_mul_of_nonneg_left hih (by decide : (0 : Int) ≤ 4)
      exact Int.le_trans hsum1 (Int.le_trans hsum2 h4ih)

/-- General integer Parseval identity for arbitrary cube functions `G : (Fin n → Bool) → Int`:
    `∑_y walshIntFn G y ^ 2 = 2^n * ∑_z G z ^ 2`. -/
theorem crk4_walshIntFn_parseval {n : Nat} (G : (Fin n → Bool) → Int) :
    cubeSum (fun y : Fin n → Bool => walshIntFn G y * walshIntFn G y) =
      ((2 ^ n : Nat) : Int) * cubeSum (fun z : Fin n → Bool => G z * G z) := by
  have hexp : ∀ y : Fin n → Bool,
      walshIntFn G y * walshIntFn G y =
        cubeSum (fun z1 : Fin n → Bool => cubeSum (fun z2 : Fin n → Bool =>
          (G z1 * G z2) * bsign (bitVecDot (vecXor z1 z2) y))) := by
    intro y
    unfold walshIntFn
    rw [← cubeSum_mul_left]
    congr 1; funext z1
    rw [← cubeSum_mul_right]
    congr 1; funext z2
    rw [bitVecDot_xor_left, bsign_xor]
    poly_ring_r
  simp only [hexp]
  rw [cubeSum_comm]
  rw [← cubeSum_mul_left]
  congr 1; funext z1
  rw [cubeSum_comm]
  have horth : ∀ z2 : Fin n → Bool,
      cubeSum (fun y : Fin n → Bool => (G z1 * G z2) * bsign (bitVecDot (vecXor z1 z2) y)) =
        if z2 = z1 then ((2 ^ n : Nat) : Int) * (G z1 * G z1) else 0 := by
    intro z2
    rw [cubeSum_mul_left]
    have hcomm : cubeSum (fun y : Fin n → Bool => bsign (bitVecDot (vecXor z1 z2) y)) =
        phaseSum (fun y => bitVecDot y (vecXor z1 z2)) := by
      unfold phaseSum; congr 1; funext y; rw [bitVecDot_comm]
    rw [hcomm, phaseSum_bitVecDot]
    by_cases hz : z2 = z1
    · subst hz
      have h0 : vecXor z2 z2 = vecZero := by funext i; unfold vecXor vecZero zeroVec; cases z2 i <;> rfl
      rw [ite_eq_left h0, ite_eq_left rfl]
      have hc : (2 ^ n : Int) = ((2 ^ n : Nat) : Int) := by norm_cast
      rw [hc, Int.mul_comm]
    · have hne : vecXor z1 z2 ≠ vecZero := fun h => hz (by
        funext i; have hi := congrFun h i; unfold vecXor vecZero zeroVec at hi
        cases h1 : z1 i <;> cases h2 : z2 i <;> simp [h1, h2] at hi ⊢)
      rw [ite_eq_right hne, ite_eq_right hz, Int.mul_zero]
  simp only [horth, cubeSum_single]

/-- **Double-Parseval Unit `L_2`-Norm Theorem (`crk4_right_paired_unit_l2_parseval`)**:
    for ANY two Boolean functions `f3, f4 : (Fin n → Bool) → Bool`,
    `∑_y H_{3,4,int}(f3, f4; y)^2 = 2^{3n}` (unit normalized `L_2` norm). -/
theorem crk4_right_paired_unit_l2_parseval {n : Nat} (f3 f4 : (Fin n → Bool) → Bool) :
    cubeSum (fun y : Fin n → Bool => crk4_rightHalfAmpInt f3 f4 y * crk4_rightHalfAmpInt f3 f4 y) =
      ((2 ^ (3 * n) : Nat) : Int) := by
  have hrew : (fun y : Fin n → Bool => crk4_rightHalfAmpInt f3 f4 y * crk4_rightHalfAmpInt f3 f4 y) =
      (fun y => walshIntFn (fun z => bsign (f3 z) * boolWalshInt f4 z) y *
                walshIntFn (fun z => bsign (f3 z) * boolWalshInt f4 z) y) := by
    funext y; rw [crk4_rightHalfAmpInt_eq_walsh]
  rw [hrew, crk4_walshIntFn_parseval]
  have hsq : (fun z : Fin n → Bool =>
      (bsign (f3 z) * boolWalshInt f4 z) * (bsign (f3 z) * boolWalshInt f4 z)) =
      (fun z => boolWalshInt f4 z * boolWalshInt f4 z) := by
    funext z
    have hb : bsign (f3 z) * bsign (f3 z) = 1 := by cases f3 z <;> rfl
    calc (bsign (f3 z) * boolWalshInt f4 z) * (bsign (f3 z) * boolWalshInt f4 z)
        = (bsign (f3 z) * bsign (f3 z)) * (boolWalshInt f4 z * boolWalshInt f4 z) := by poly_ring_r
      _ = boolWalshInt f4 z * boolWalshInt f4 z := by rw [hb, Int.one_mul]
  rw [hsq, walsh_parseval_int f4]
  have hcast : (2 ^ (2 * n) : Int) = ((2 ^ (2 * n) : Nat) : Int) := by norm_cast
  rw [hcast, ← Int.natCast_mul, ← Nat.pow_add]
  congr 1; congr 1; omega

/-- Inductive integer right-tail amplitude for general `k`-Forrelation (`fs = [f_3, …, f_k]`):
    `crk4_tailAmpInt [] y = 1`, `crk4_tailAmpInt (f :: fs) y = walshIntFn (z ↦ (-1)^{f(z)} * tail fs z) y`. -/
def crk4_tailAmpInt {n : Nat} : List ((Fin n → Bool) → Bool) → (Fin n → Bool) → Int
  | [], _ => 1
  | f :: fs, y => walshIntFn (fun z => bsign (f z) * crk4_tailAmpInt fs z) y

/-- General right-paired `k`-Forrelation Parseval unitarity: for ANY list `fs` of `r`
    Boolean phase layers, `∑_y (crk4_tailAmpInt fs y)^2 = 2^{(r + 1) * n}`. -/
theorem crk4_tailAmpInt_parseval {n : Nat} :
    (fs : List ((Fin n → Bool) → Bool)) →
    cubeSum (fun y : Fin n → Bool => crk4_tailAmpInt fs y * crk4_tailAmpInt fs y) =
      ((2 ^ ((fs.length + 1) * n) : Nat) : Int)
  | [] => by
      simp only [crk4_tailAmpInt, List.length_nil, Nat.zero_add, Nat.one_mul, Int.mul_one]
      have h := cubeSum_const_int (v := n) (1 : Int)
      rw [Int.mul_one] at h; norm_cast at h ⊢
  | f :: fs => by
      simp only [crk4_tailAmpInt, List.length_cons]
      rw [crk4_walshIntFn_parseval]
      have hsq : (fun z : Fin n → Bool =>
          (bsign (f z) * crk4_tailAmpInt fs z) * (bsign (f z) * crk4_tailAmpInt fs z)) =
          (fun z => crk4_tailAmpInt fs z * crk4_tailAmpInt fs z) := by
        funext z
        have hb : bsign (f z) * bsign (f z) = 1 := by cases f z <;> rfl
        calc (bsign (f z) * crk4_tailAmpInt fs z) * (bsign (f z) * crk4_tailAmpInt fs z)
            = (bsign (f z) * bsign (f z)) * (crk4_tailAmpInt fs z * crk4_tailAmpInt fs z) := by poly_ring_r
          _ = crk4_tailAmpInt fs z * crk4_tailAmpInt fs z := by rw [hb, Int.one_mul]
      rw [hsq, crk4_tailAmpInt_parseval fs, ← Int.natCast_mul, ← Nat.pow_add]
      congr 1; congr 1
      rw [Nat.add_mul (fs.length + 1) 1 n, Nat.one_mul, Nat.add_comm]

/-- Scaled exact rational `4`-Forrelation target `2^{n/2} * Phi_4 = S_4 / 2^{2n}` in `robpk_Rat`. -/
def crk4_fourForrScaledRat {n : Nat} (f1 f2 f3 f4 : (Fin n → Bool) → Bool) : robpk_Rat :=
  robpk_ratDiv (robpk_fourForrSum f1 f2 f3 f4) ((2 ^ (2 * n) : Nat) : Int)
    (Int.ne_of_gt (Int.natCast_pos.mpr (Nat.two_pow_pos (2 * n))))

/-- Scaled exact rational 3-permutation importance estimator
    `Z̃_4(y) = (-1)^{f2(y)} * H_{3,4,int}(f3, f4; y) / W(f1, y)` on `W(f1, y) ≠ 0`
    (equal to `2^{n/2} * Z_4(y)`, avoiding irrational `√2` for odd `n`). -/
def crk4_3permEstScaled {n : Nat} (f1 f2 f3 f4 : (Fin n → Bool) → Bool)
    (y : Fin n → Bool) : robpk_Rat :=
  if h : boolWalshInt f1 y = 0 then 0
  else robpk_ratDiv (bsign (f2 y) * crk4_rightHalfAmpInt f3 f4 y) (boolWalshInt f1 y) h

/-- **Exact Three-Permutation `4`-Forrelation Importance Expectation
    (`crk4_three_perm_4forr_importance_expectation`)**:
    under `P_1(y) = W(f1, y)^2 / 2^{2n}`, `∑_y P_1(y) * Z̃_4(y) = S_4 / 2^{2n} = 2^{n/2} * Phi_4`. -/
theorem crk4_three_perm_4forr_importance_expectation {n : Nat}
    (f1 f2 f3 f4 : (Fin n → Bool) → Bool) :
    cubeSum (fun y => robpk_3forrProb f1 y * crk4_3permEstScaled f1 f2 f3 f4 y) =
      crk4_fourForrScaledRat f1 f2 f3 f4 := by
  have h2ne : ((2 ^ (2 * n) : Nat) : Int) ≠ 0 :=
    Int.ne_of_gt (Int.natCast_pos.mpr (Nat.two_pow_pos (2 * n)))
  have hpt : ∀ y : Fin n → Bool,
      robpk_3forrProb f1 y * crk4_3permEstScaled f1 f2 f3 f4 y =
        robpk_ratInv (robpk_ratOfInt ((2 ^ (2 * n) : Nat) : Int)) *
          robpk_ratOfInt (boolWalshInt f1 y * bsign (f2 y) * crk4_rightHalfAmpInt f3 f4 y) := by
    intro y
    unfold robpk_3forrProb crk4_3permEstScaled
    by_cases h0 : boolWalshInt f1 y = 0
    · simp only [h0, ↓reduceDIte, mul_zero, Int.zero_mul]
      change (0 : robpk_Rat) = robpk_ratInv _ * 0
      rw [mul_zero]
    · simp only [h0, ↓reduceDIte]
      rw [robpk_ratDiv_eq_mul_inv _ _ h2ne, robpk_ratOfInt_mul]
      calc robpk_ratOfInt (boolWalshInt f1 y) * robpk_ratOfInt (boolWalshInt f1 y) *
             robpk_ratInv (robpk_ratOfInt ((2 ^ (2 * n) : Nat) : Int)) *
             robpk_ratDiv (bsign (f2 y) * crk4_rightHalfAmpInt f3 f4 y) (boolWalshInt f1 y) h0
          = robpk_ratInv (robpk_ratOfInt ((2 ^ (2 * n) : Nat) : Int)) *
              (robpk_ratOfInt (boolWalshInt f1 y) *
                (robpk_ratOfInt (boolWalshInt f1 y) *
                  robpk_ratDiv (bsign (f2 y) * crk4_rightHalfAmpInt f3 f4 y) (boolWalshInt f1 y) h0)) := by poly_ring_r
        _ = robpk_ratInv (robpk_ratOfInt ((2 ^ (2 * n) : Nat) : Int)) *
              (robpk_ratOfInt (boolWalshInt f1 y) *
                robpk_ratOfInt (bsign (f2 y) * crk4_rightHalfAmpInt f3 f4 y)) := by
              rw [robpk_ratDiv_mul_cancel _ _ h0]
        _ = robpk_ratInv (robpk_ratOfInt ((2 ^ (2 * n) : Nat) : Int)) *
              robpk_ratOfInt (boolWalshInt f1 y * bsign (f2 y) * crk4_rightHalfAmpInt f3 f4 y) := by
              rw [← robpk_ratOfInt_mul]; congr 2; poly_ring_r
  have hfun : (fun y => robpk_3forrProb f1 y * crk4_3permEstScaled f1 f2 f3 f4 y) =
      (fun y => robpk_ratInv (robpk_ratOfInt ((2 ^ (2 * n) : Nat) : Int)) *
        robpk_ratOfInt (boolWalshInt f1 y * bsign (f2 y) * crk4_rightHalfAmpInt f3 f4 y)) := funext hpt
  rw [hfun, cubeSum_mul_left, crk4_ratOfInt_cubeSum, ← crk4_fourForrSum_eq_rightHalf]
  unfold crk4_fourForrScaledRat
  rw [robpk_ratDiv_eq_mul_inv _ _ h2ne, mul_comm]

/-- **Exact Three-Permutation `4`-Forrelation Unit Second-Moment Theorem
    (`crk4_three_perm_4forr_importance_second_moment_le_one`)**:
    for ANY `f1, f2, f3, f4 : (Fin n → Bool) → Bool`:
    1. Exact `W(f1, y)^2` denominator cancellation:
       `∑_y P_1(y) * Z̃_4(y)^2 = 2^{-2n} * ∑_{W(f1, y) ≠ 0} H_{3,4,int}(y)^2`;
    2. Exact unit normalized second moment (`E_{P_1}[Z_4^2] ≤ 1`):
       `2^{-n} * ∑_y P_1(y) * Z̃_4(y)^2 ≤ 1` in `robpk_Rat`;
    3. Exact cleared-integer form:
       `∑_{W(f1, y) ≠ 0} H_{3,4,int}(y)^2 ≤ 2^{3n}`. -/
theorem crk4_three_perm_4forr_importance_second_moment_le_one {n : Nat}
    (f1 f2 f3 f4 : (Fin n → Bool) → Bool) :
    cubeSum (fun y => robpk_3forrProb f1 y *
        (crk4_3permEstScaled f1 f2 f3 f4 y * crk4_3permEstScaled f1 f2 f3 f4 y)) =
      robpk_ratDiv
        (cubeSum (fun y => if boolWalshInt f1 y = 0 then (0 : Int)
                           else crk4_rightHalfAmpInt f3 f4 y * crk4_rightHalfAmpInt f3 f4 y))
        ((2 ^ (2 * n) : Nat) : Int)
        (Int.ne_of_gt (Int.natCast_pos.mpr (Nat.two_pow_pos (2 * n)))) ∧
    le (robpk_ratInv (robpk_ratOfInt ((2 ^ n : Nat) : Int)) *
         cubeSum (fun y => robpk_3forrProb f1 y *
           (crk4_3permEstScaled f1 f2 f3 f4 y * crk4_3permEstScaled f1 f2 f3 f4 y)))
       (1 : robpk_Rat) ∧
    cubeSum (fun y => if boolWalshInt f1 y = 0 then (0 : Int)
                      else crk4_rightHalfAmpInt f3 f4 y * crk4_rightHalfAmpInt f3 f4 y) ≤
      ((2 ^ (3 * n) : Nat) : Int) := by
  have h2pos : (0 : Int) < ((2 ^ (2 * n) : Nat) : Int) := Int.natCast_pos.mpr (Nat.two_pow_pos (2 * n))
  have h2ne : ((2 ^ (2 * n) : Nat) : Int) ≠ 0 := Int.ne_of_gt h2pos
  have hnpos : (0 : Int) < ((2 ^ n : Nat) : Int) := Int.natCast_pos.mpr (Nat.two_pow_pos n)
  have h3pos : (0 : Int) < ((2 ^ (3 * n) : Nat) : Int) := Int.natCast_pos.mpr (Nat.two_pow_pos (3 * n))
  have h3ne : ((2 ^ (3 * n) : Nat) : Int) ≠ 0 := Int.ne_of_gt h3pos
  have hpt : ∀ y : Fin n → Bool,
      robpk_3forrProb f1 y *
        (crk4_3permEstScaled f1 f2 f3 f4 y * crk4_3permEstScaled f1 f2 f3 f4 y) =
        robpk_ratInv (robpk_ratOfInt ((2 ^ (2 * n) : Nat) : Int)) *
          robpk_ratOfInt (if boolWalshInt f1 y = 0 then (0 : Int)
                          else crk4_rightHalfAmpInt f3 f4 y * crk4_rightHalfAmpInt f3 f4 y) := by
    intro y
    unfold robpk_3forrProb crk4_3permEstScaled
    by_cases h0 : boolWalshInt f1 y = 0
    · simp only [h0, ↓reduceDIte, mul_zero]
      change (0 : robpk_Rat) = robpk_ratInv _ * 0
      rw [mul_zero]
    · simp only [h0, ↓reduceDIte]
      rw [robpk_ratDiv_eq_mul_inv _ _ h2ne, robpk_ratOfInt_mul]
      have hbf2 : bsign (f2 y) * bsign (f2 y) = 1 := by cases f2 y <;> rfl
      calc robpk_ratOfInt (boolWalshInt f1 y) * robpk_ratOfInt (boolWalshInt f1 y) *
             robpk_ratInv (robpk_ratOfInt ((2 ^ (2 * n) : Nat) : Int)) *
             (robpk_ratDiv (bsign (f2 y) * crk4_rightHalfAmpInt f3 f4 y) (boolWalshInt f1 y) h0 *
              robpk_ratDiv (bsign (f2 y) * crk4_rightHalfAmpInt f3 f4 y) (boolWalshInt f1 y) h0)
          = robpk_ratInv (robpk_ratOfInt ((2 ^ (2 * n) : Nat) : Int)) *
              ((robpk_ratOfInt (boolWalshInt f1 y) *
                 robpk_ratDiv (bsign (f2 y) * crk4_rightHalfAmpInt f3 f4 y) (boolWalshInt f1 y) h0) *
               (robpk_ratOfInt (boolWalshInt f1 y) *
                 robpk_ratDiv (bsign (f2 y) * crk4_rightHalfAmpInt f3 f4 y) (boolWalshInt f1 y) h0)) := by poly_ring_r
        _ = robpk_ratInv (robpk_ratOfInt ((2 ^ (2 * n) : Nat) : Int)) *
              (robpk_ratOfInt (bsign (f2 y) * crk4_rightHalfAmpInt f3 f4 y) *
               robpk_ratOfInt (bsign (f2 y) * crk4_rightHalfAmpInt f3 f4 y)) := by
              rw [robpk_ratDiv_mul_cancel _ _ h0]
        _ = robpk_ratInv (robpk_ratOfInt ((2 ^ (2 * n) : Nat) : Int)) *
              robpk_ratOfInt (crk4_rightHalfAmpInt f3 f4 y * crk4_rightHalfAmpInt f3 f4 y) := by
              rw [← robpk_ratOfInt_mul]; congr 2
              calc (bsign (f2 y) * crk4_rightHalfAmpInt f3 f4 y) *
                   (bsign (f2 y) * crk4_rightHalfAmpInt f3 f4 y)
                  = (bsign (f2 y) * bsign (f2 y)) *
                    (crk4_rightHalfAmpInt f3 f4 y * crk4_rightHalfAmpInt f3 f4 y) := by poly_ring_r
                _ = crk4_rightHalfAmpInt f3 f4 y * crk4_rightHalfAmpInt f3 f4 y := by rw [hbf2, Int.one_mul]
  have hsum_eq :
      cubeSum (fun y => robpk_3forrProb f1 y *
        (crk4_3permEstScaled f1 f2 f3 f4 y * crk4_3permEstScaled f1 f2 f3 f4 y)) =
        robpk_ratDiv
          (cubeSum (fun y => if boolWalshInt f1 y = 0 then (0 : Int)
                             else crk4_rightHalfAmpInt f3 f4 y * crk4_rightHalfAmpInt f3 f4 y))
          ((2 ^ (2 * n) : Nat) : Int) h2ne := by
    have hfun : (fun y => robpk_3forrProb f1 y *
        (crk4_3permEstScaled f1 f2 f3 f4 y * crk4_3permEstScaled f1 f2 f3 f4 y)) =
        (fun y => robpk_ratInv (robpk_ratOfInt ((2 ^ (2 * n) : Nat) : Int)) *
          robpk_ratOfInt (if boolWalshInt f1 y = 0 then (0 : Int)
                          else crk4_rightHalfAmpInt f3 f4 y * crk4_rightHalfAmpInt f3 f4 y)) := funext hpt
    rw [hfun, cubeSum_mul_left, crk4_ratOfInt_cubeSum, robpk_ratDiv_eq_mul_inv _ _ h2ne, mul_comm]
  have hint_le : cubeSum (fun y => if boolWalshInt f1 y = 0 then (0 : Int)
                      else crk4_rightHalfAmpInt f3 f4 y * crk4_rightHalfAmpInt f3 f4 y) ≤
      ((2 ^ (3 * n) : Nat) : Int) := by
    rw [← crk4_right_paired_unit_l2_parseval f3 f4]
    have hmono : le
        (cubeSum (fun y : Fin n → Bool => if boolWalshInt f1 y = 0 then (0 : Int)
                    else crk4_rightHalfAmpInt f3 f4 y * crk4_rightHalfAmpInt f3 f4 y))
        (cubeSum (fun y : Fin n → Bool =>
                    crk4_rightHalfAmpInt f3 f4 y * crk4_rightHalfAmpInt f3 f4 y)) :=
      robpk_cubeSum_mono (R := Int) (fun y => by
        by_cases h0 : boolWalshInt f1 y = 0
        · rw [ite_eq_left h0]; exact mul_self_nonneg _
        · rw [ite_eq_right h0]; exact le_refl _)
    rcases hmono with hlt | heq
    · exact Int.le_of_lt hlt
    · exact Int.le_of_eq heq
  refine ⟨hsum_eq, ?_, hint_le⟩
  rw [hsum_eq, robpk_ratDiv_eq_mul_inv _ _ h2ne]
  have hinv_prod : robpk_ratInv (robpk_ratOfInt ((2 ^ n : Nat) : Int)) *
      robpk_ratInv (robpk_ratOfInt ((2 ^ (2 * n) : Nat) : Int)) =
      robpk_ratInv (robpk_ratOfInt ((2 ^ (3 * n) : Nat) : Int)) := by
    have hne_n : robpk_ratOfInt ((2 ^ n : Nat) : Int) ≠ 0 := by
      intro h0; have heq := Quotient.exact h0; change ((2 ^ n : Nat) : Int) * 1 = 0 * 1 at heq; omega
    have hne_2n : robpk_ratOfInt ((2 ^ (2 * n) : Nat) : Int) ≠ 0 := by
      intro h0; have heq := Quotient.exact h0; change ((2 ^ (2 * n) : Nat) : Int) * 1 = 0 * 1 at heq; omega
    have hne_3n : robpk_ratOfInt ((2 ^ (3 * n) : Nat) : Int) ≠ 0 := by
      intro h0; have heq := Quotient.exact h0; change ((2 ^ (3 * n) : Nat) : Int) * 1 = 0 * 1 at heq; omega
    have h3eq : robpk_ratOfInt ((2 ^ (3 * n) : Nat) : Int) =
        robpk_ratOfInt ((2 ^ n : Nat) : Int) * robpk_ratOfInt ((2 ^ (2 * n) : Nat) : Int) := by
      rw [← robpk_ratOfInt_mul, ← Int.natCast_mul, ← Nat.pow_add]; congr 2; congr 1; omega
    have hmul : robpk_ratOfInt ((2 ^ (3 * n) : Nat) : Int) *
        (robpk_ratInv (robpk_ratOfInt ((2 ^ n : Nat) : Int)) *
         robpk_ratInv (robpk_ratOfInt ((2 ^ (2 * n) : Nat) : Int))) =
        robpk_ratOfInt ((2 ^ (3 * n) : Nat) : Int) *
         robpk_ratInv (robpk_ratOfInt ((2 ^ (3 * n) : Nat) : Int)) := by
      rw [robpk_rat_mul_inv_cancel hne_3n, h3eq]
      calc (robpk_ratOfInt ((2 ^ n : Nat) : Int) * robpk_ratOfInt ((2 ^ (2 * n) : Nat) : Int)) *
           (robpk_ratInv (robpk_ratOfInt ((2 ^ n : Nat) : Int)) *
            robpk_ratInv (robpk_ratOfInt ((2 ^ (2 * n) : Nat) : Int)))
          = (robpk_ratOfInt ((2 ^ n : Nat) : Int) * robpk_ratInv (robpk_ratOfInt ((2 ^ n : Nat) : Int))) *
            (robpk_ratOfInt ((2 ^ (2 * n) : Nat) : Int) * robpk_ratInv (robpk_ratOfInt ((2 ^ (2 * n) : Nat) : Int))) := by poly_ring_r
        _ = 1 := by rw [robpk_rat_mul_inv_cancel hne_n, robpk_rat_mul_inv_cancel hne_2n, one_mul]
    have h2 := congrArg (fun x => robpk_ratInv (robpk_ratOfInt ((2 ^ (3 * n) : Nat) : Int)) * x) hmul
    have hcancel : ∀ x : robpk_Rat,
        robpk_ratInv (robpk_ratOfInt ((2 ^ (3 * n) : Nat) : Int)) *
          (robpk_ratOfInt ((2 ^ (3 * n) : Nat) : Int) * x) = x := by
      intro x; rw [← mul_assoc, mul_comm (robpk_ratInv _), robpk_rat_mul_inv_cancel hne_3n, one_mul]
    rwa [hcancel, hcancel] at h2
  have hL : robpk_ratInv (robpk_ratOfInt ((2 ^ n : Nat) : Int)) *
      (robpk_ratOfInt (cubeSum (fun y => if boolWalshInt f1 y = 0 then (0 : Int)
          else crk4_rightHalfAmpInt f3 f4 y * crk4_rightHalfAmpInt f3 f4 y)) *
       robpk_ratInv (robpk_ratOfInt ((2 ^ (2 * n) : Nat) : Int))) =
      robpk_ratInv (robpk_ratOfInt ((2 ^ (3 * n) : Nat) : Int)) *
        robpk_ratOfInt (cubeSum (fun y => if boolWalshInt f1 y = 0 then (0 : Int)
          else crk4_rightHalfAmpInt f3 f4 y * crk4_rightHalfAmpInt f3 f4 y)) := by
    rw [← hinv_prod]; poly_ring_r
  rw [hL]
  have h1eq : (1 : robpk_Rat) =
      robpk_ratInv (robpk_ratOfInt ((2 ^ (3 * n) : Nat) : Int)) *
        robpk_ratOfInt ((2 ^ (3 * n) : Nat) : Int) := by
    have hne_3n : robpk_ratOfInt ((2 ^ (3 * n) : Nat) : Int) ≠ 0 := by
      intro h0; have heq := Quotient.exact h0; change ((2 ^ (3 * n) : Nat) : Int) * 1 = 0 * 1 at heq; omega
    rw [mul_comm, robpk_rat_mul_inv_cancel hne_3n]
  rw [h1eq]
  have hinv_pos : (0 : robpk_Rat) < robpk_ratInv (robpk_ratOfInt ((2 ^ (3 * n) : Nat) : Int)) :=
    robpk_ratInv_pos (robpk_ratOfInt_pos h3pos)
  have hnum_le : le
      (robpk_ratOfInt (cubeSum (fun y => if boolWalshInt f1 y = 0 then (0 : Int)
          else crk4_rightHalfAmpInt f3 f4 y * crk4_rightHalfAmpInt f3 f4 y)))
      (robpk_ratOfInt ((2 ^ (3 * n) : Nat) : Int)) := by
    rcases Int.lt_or_eq_of_le hint_le with hlt | heq
    · left
      rw [← sub_pos_iff]
      have hpos_d : (0 : robpk_Rat) < robpk_ratOfInt (((2 ^ (3 * n) : Nat) : Int) -
          cubeSum (fun y => if boolWalshInt f1 y = 0 then (0 : Int)
            else crk4_rightHalfAmpInt f3 f4 y * crk4_rightHalfAmpInt f3 f4 y)) :=
        robpk_ratOfInt_pos (by omega)
      have hsub_eq : robpk_ratOfInt ((2 ^ (3 * n) : Nat) : Int) -
          robpk_ratOfInt (cubeSum (fun y => if boolWalshInt f1 y = 0 then (0 : Int)
            else crk4_rightHalfAmpInt f3 f4 y * crk4_rightHalfAmpInt f3 f4 y)) =
          robpk_ratOfInt (((2 ^ (3 * n) : Nat) : Int) -
            cubeSum (fun y => if boolWalshInt f1 y = 0 then (0 : Int)
              else crk4_rightHalfAmpInt f3 f4 y * crk4_rightHalfAmpInt f3 f4 y)) := by
        rw [robpk_ratOfInt_eq_intCast, robpk_ratOfInt_eq_intCast, robpk_ratOfInt_eq_intCast, intCast_sub]
      rwa [hsub_eq]
    · right; rw [heq]
  exact mul_le_mul_of_nonneg_left_ord (Or.inl hinv_pos) hnum_le

/-- **Exact `B`-Sample Chebyshev Concentration Bound for Three-Permutation `4`-Forrelation
    (`crk4_three_perm_4forr_chebyshev_bound`)**:
    for ANY `f1, f2, f3, f4 : (Fin n → Bool) → Bool`, ANY `B ≥ 1`, and ANY rational error
    tolerance `ε : robpk_Rat`, the exact `P_1^{⊗ B}` probability of the bad event
    `(∑_{j=1}^B (Z̃_4(y_j) - μ̃))^2 ≥ 2^n * (B * ε)^2` (equivalently `|mean(Z_4) - Phi_4| ≥ |ε|`)
    satisfies `B * ε^2 * Pr_{P_1^{⊗ B}}[bad] ≤ 1`.
    When `f3 = P3 ∘ σR` and `f4 = P4 ∘ σR` share a wire order `σR` while `f1 = P1 ∘ π1` and
    `f2` are arbitrary, every sample `Z̃_4(y_j)` is computable in polynomial time, placing
    three-permutation `4`-Forrelation unconditionally in `PromiseBPP`. -/
theorem crk4_three_perm_4forr_chebyshev_bound {n B : Nat} (hB : 1 ≤ B)
    (f1 f2 f3 f4 : (Fin n → Bool) → Bool) (ε : robpk_Rat) :
    let μ := crk4_fourForrScaledRat f1 f2 f3 f4
    let bad := fun ys : Fin B → (Fin n → Bool) =>
      let diff := finSum (fun j => crk4_3permEstScaled f1 f2 f3 f4 (ys j) - μ)
      le (robpk_ratOfInt ((2 ^ n : Nat) : Int) *
            ((intCast (B : Int) : robpk_Rat) * ε * ((intCast (B : Int) : robpk_Rat) * ε)))
         (diff * diff)
    let badProb := robpk_batchSum (R := robpk_Rat) (n := n) (B := B)
      (fun ys => if bad ys then robpk_batchWeight (robpk_3forrProb f1) ys else 0)
    le ((intCast (B : Int) : robpk_Rat) * (ε * ε) * badProb) (1 : robpk_Rat) := by
  intro μ bad badProb
  let p := robpk_3forrProb f1
  let Z := crk4_3permEstScaled f1 f2 f3 f4
  let D : (Fin n → Bool) → robpk_Rat := fun y => Z y - μ
  let c2n : robpk_Rat := robpk_ratOfInt ((2 ^ n : Nat) : Int)
  have hc2n_pos : (0 : robpk_Rat) < c2n :=
    robpk_ratOfInt_pos (Int.natCast_pos.mpr (Nat.two_pow_pos n))
  have hc2n_ne : c2n ≠ 0 := (ne_of_lt hc2n_pos).symm
  have hp_sum : cubeSum p = (1 : robpk_Rat) := robpk_3forr_importance_prob_sum_eq_one f1
  have hp_nn : ∀ y, le (0 : robpk_Rat) (p y) := robpk_3forrProb_nonneg f1
  have hwt_nn_all : ∀ (k : Nat) (ys : Fin k → (Fin n → Bool)),
      le (0 : robpk_Rat) (robpk_batchWeight p ys) := by
    intro k; induction k with
    | zero => intro _; exact Or.inl LinearOrderedCommRing.zero_lt_one
    | succ k ih =>
        intro ys; unfold robpk_batchWeight; simp only [finProd]
        exact mul_nonneg (ih (fun j => ys j.castSucc)) (hp_nn (ys (Fin.last k)))
  have hmean : cubeSum (fun y => p y * D y) = (0 : robpk_Rat) := by
    have hrew : (fun y => p y * D y) = (fun y => p y * Z y + (-(μ * p y))) := by
      funext y; dsimp only [D]; poly_ring_r
    rw [hrew, cubeSum_add, cubeSum_neg, cubeSum_mul_left, hp_sum,
        crk4_three_perm_4forr_importance_expectation f1 f2 f3 f4]
    dsimp only [μ]; poly_ring_r
  have h2m_scaled : le (cubeSum (fun y => p y * (Z y * Z y))) c2n := by
    have h1 := (crk4_three_perm_4forr_importance_second_moment_le_one f1 f2 f3 f4).2.1
    have hmul := mul_le_mul_of_nonneg_left_ord (Or.inl hc2n_pos) h1
    rw [mul_one, ← mul_assoc, robpk_rat_mul_inv_cancel hc2n_ne, one_mul] at hmul
    exact hmul
  have hvar_le : le (cubeSum (fun y => p y * (D y * D y))) c2n := by
    have hexp : (fun y => p y * (D y * D y)) =
        (fun y => p y * (Z y * Z y) + (-(intCast 2 * μ)) * (p y * Z y) + (μ * μ) * p y) := by
      funext y; dsimp only [D]
      have h2 : (intCast 2 : robpk_Rat) = 1 + 1 := by
        show natCast 2 = 1 + 1; simp only [natCast, zero_add]
      rw [h2]; poly_ring_r
    rw [hexp, cubeSum_add, cubeSum_add, cubeSum_mul_left, cubeSum_mul_left,
        hp_sum, crk4_three_perm_4forr_importance_expectation f1 f2 f3 f4]
    have h2 : (intCast 2 : robpk_Rat) = 1 + 1 := by
      show natCast 2 = 1 + 1; simp only [natCast, zero_add]
    have hsimp : cubeSum (fun y => p y * (Z y * Z y)) + (-(intCast 2 * μ)) * μ + (μ * μ) * 1 =
        cubeSum (fun y => p y * (Z y * Z y)) - μ * μ := by
      rw [h2]; poly_ring_r
    rw [hsimp, le_iff_sub_nonneg]
    have hrew2 : c2n - (cubeSum (fun y => p y * (Z y * Z y)) - μ * μ) =
        (c2n - cubeSum (fun y => p y * (Z y * Z y))) + μ * μ := by poly_ring_r
    rw [hrew2]
    exact add_nonneg ((le_iff_sub_nonneg _ _).mp h2m_scaled) (mul_self_nonneg μ)
  let thresh : robpk_Rat :=
    c2n * ((intCast (B : Int) : robpk_Rat) * ε * ((intCast (B : Int) : robpk_Rat) * ε))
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
  have hiid := robpk_iid_centered_batch_sq p D hmean B
  have hnp1 : ∀ k : Nat, npow (1 : robpk_Rat) k = 1 := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => change npow (1 : robpk_Rat) k * 1 = 1; rw [ih, one_mul]
  rw [hp_sum, one_mul, hnp1, mul_one] at hiid
  rw [hiid] at hmarkov
  have hBpos : (0 : robpk_Rat) < (intCast (B : Int) : robpk_Rat) := by
    rw [← robpk_ratOfInt_eq_intCast]; exact robpk_ratOfInt_pos (by omega)
  have hBne : (intCast (B : Int) : robpk_Rat) ≠ 0 := (ne_of_lt hBpos).symm
  have hcomb : le ((c2n * (intCast (B : Int) : robpk_Rat)) *
                     ((intCast (B : Int) : robpk_Rat) * (ε * ε) * badProb))
                  ((c2n * (intCast (B : Int) : robpk_Rat)) * (1 : robpk_Rat)) := by
    have hL : (c2n * (intCast (B : Int) : robpk_Rat)) *
        ((intCast (B : Int) : robpk_Rat) * (ε * ε) * badProb) = thresh * badProb := by
      dsimp only [thresh]; poly_ring_r
    have hR : (c2n * (intCast (B : Int) : robpk_Rat)) * (1 : robpk_Rat) =
        (intCast (B : Int) : robpk_Rat) * c2n := by poly_ring_r
    rw [hL, hR]
    exact le_trans hmarkov (mul_le_mul_of_nonneg_left_ord (Or.inl hBpos) hvar_le)
  have hpos_prod : (0 : robpk_Rat) < c2n * (intCast (B : Int) : robpk_Rat) :=
    mul_pos hc2n_pos hBpos
  have hne_prod : c2n * (intCast (B : Int) : robpk_Rat) ≠ 0 := (ne_of_lt hpos_prod).symm
  have hscaled := mul_le_mul_of_nonneg_left_ord (Or.inl (robpk_ratInv_pos hpos_prod)) hcomb
  rw [mul_one, ← mul_assoc, mul_comm (robpk_ratInv _), robpk_rat_mul_inv_cancel hne_prod,
      one_mul] at hscaled
  exact hscaled

/-- Symmetric left-paired three-permutation `4`-Forrelation Chebyshev collapse:
    when `f1` and `f2` share a common order `σL` (while `f3` and `f4` have arbitrary independent
    orders), reversing via `crk4_fourForrSum_reverse` yields the exact same `B * ε^2 * Pr[bad] ≤ 1`
    concentration bound under `P_4^{⊗ B}` sampling. -/
theorem crk4_left_paired_4forr_chebyshev_bound {n B : Nat} (hB : 1 ≤ B)
    (f1 f2 f3 f4 : (Fin n → Bool) → Bool) (ε : robpk_Rat) :
    let μ := crk4_fourForrScaledRat f1 f2 f3 f4
    let bad := fun zs : Fin B → (Fin n → Bool) =>
      let diff := finSum (fun j => crk4_3permEstScaled f4 f3 f2 f1 (zs j) - μ)
      le (robpk_ratOfInt ((2 ^ n : Nat) : Int) *
            ((intCast (B : Int) : robpk_Rat) * ε * ((intCast (B : Int) : robpk_Rat) * ε)))
         (diff * diff)
    let badProb := robpk_batchSum (R := robpk_Rat) (n := n) (B := B)
      (fun zs => if bad zs then robpk_batchWeight (robpk_3forrProb f4) zs else 0)
    le ((intCast (B : Int) : robpk_Rat) * (ε * ε) * badProb) (1 : robpk_Rat) := by
  have hμ : crk4_fourForrScaledRat f1 f2 f3 f4 = crk4_fourForrScaledRat f4 f3 f2 f1 := by
    unfold crk4_fourForrScaledRat; rw [crk4_fourForrSum_reverse]
  dsimp only
  rw [hμ]
  exact crk4_three_perm_4forr_chebyshev_bound hB f4 f3 f2 f1 ε

-- ============================================================================
-- Section 3: Same-Order 4-Forrelation, Bandwidth-B Compilation, & Width-2 Inner Collapse
-- ============================================================================

private def crk4_boolSum (F : Bool → Int) : Int := F false + F true

private theorem crk4_boolSum_mul_left (c : Int) (F : Bool → Int) :
    c * crk4_boolSum F = crk4_boolSum (fun b => c * F b) := by
  unfold crk4_boolSum; poly_ring_r

private theorem crk4_boolSum_congr {F G : Bool → Int} (h : ∀ b, F b = G b) :
    crk4_boolSum F = crk4_boolSum G := by
  unfold crk4_boolSum; rw [h false, h true]

/-- Single-layer `((w1 * w2) * (w3 * w4))` transfer matrix for same-order `4`-Forrelation,
    summing over `(a, b, d, e) ∈ {0, 1}^4` with phase `(-1)^{(a∧b) ⊕ (b∧d) ⊕ (d∧e)}`. -/
def crk4_sameOrder4LayerMat {n w1 w2 w3 w4 : Nat}
    (P1 : ROBP n w1) (P2 : ROBP n w2) (P3 : ROBP n w3) (P4 : ROBP n w4) (i : Fin n) :
    Mat ((w1 * w2) * (w3 * w4)) ((w1 * w2) * (w3 * w4)) Int :=
  fun r c =>
    crk4_boolSum (fun a => crk4_boolSum (fun b => crk4_boolSum (fun d => crk4_boolSum (fun e =>
      bsign (xor (xor (a && b) (b && d)) (d && e)) *
        robpMatKron (robpMatKron (P1.transMat i a) (P2.transMat i b))
                    (robpMatKron (P3.transMat i d) (P4.transMat i e)) r c))))

/-- Exact `n`-step `((w1 * w2) * (w3 * w4))` transfer-matrix product for same-order `4`-Forrelation. -/
def crk4_sameOrder4TransferProd :
    {n w1 w2 w3 w4 : Nat} → ROBP n w1 → ROBP n w2 → ROBP n w3 → ROBP n w4 →
    Mat ((w1 * w2) * (w3 * w4)) ((w1 * w2) * (w3 * w4)) Int
  | 0, w1, w2, w3, w4, _, _, _, _ => matId ((w1 * w2) * (w3 * w4))
  | _ + 1, _, _, _, _, P1, P2, P3, P4 =>
      matMul (crk4_sameOrder4TransferProd P1.dropLast P2.dropLast P3.dropLast P4.dropLast)
             (crk4_sameOrder4LayerMat P1 P2 P3 P4 (Fin.last _))

private theorem crk4_kron4_pairFin {w1 w2 w3 w4 : Nat}
    (P1 : ROBP n w1) (P2 : ROBP n w2) (P3 : ROBP n w3) (P4 : ROBP n w4)
    (i : Fin n) (a b d e : Bool)
    (s1 t1 : Fin w1) (s2 t2 : Fin w2) (s3 t3 : Fin w3) (s4 t4 : Fin w4) :
    robpMatKron (robpMatKron (P1.transMat (R := Int) i a) (P2.transMat (R := Int) i b))
                (robpMatKron (P3.transMat (R := Int) i d) (P4.transMat (R := Int) i e))
      (pairFin (pairFin s1 s2) (pairFin s3 s4)) (pairFin (pairFin t1 t2) (pairFin t3 t4)) =
    if P1.step i a s1 = t1 ∧ P2.step i b s2 = t2 ∧ P3.step i d s3 = t3 ∧ P4.step i e s4 = t4 then 1 else 0 := by
  simp only [robpMatKron_pairFin, ROBP.transMat]
  by_cases h1 : P1.step i a s1 = t1 <;>
    by_cases h2 : P2.step i b s2 = t2 <;>
    by_cases h3 : P3.step i d s3 = t3 <;>
    by_cases h4 : P4.step i e s4 = t4 <;>
    simp [h1, h2, h3, h4]

private theorem crk4_cubeSum4_finSum_comm {v a : Nat}
    (F : (Fin v → Bool) → (Fin v → Bool) → (Fin v → Bool) → (Fin v → Bool) → Fin a → Int) :
    finSum (fun k => cubeSum (fun x => cubeSum (fun y => cubeSum (fun z => cubeSum (fun w => F x y z w k))))) =
      cubeSum (fun x => cubeSum (fun y => cubeSum (fun z => cubeSum (fun w => finSum (fun k => F x y z w k))))) := by
  rw [← crk4_cubeSum_finSum_comm]
  congr 1; funext x
  rw [← crk4_cubeSum_finSum_comm]
  congr 1; funext y
  rw [← crk4_cubeSum_finSum_comm]
  congr 1; funext z
  rw [← crk4_cubeSum_finSum_comm]

theorem crk4_sameOrder4TransferProd_entry :
    {n w1 w2 w3 w4 : Nat} → (P1 : ROBP n w1) → (P2 : ROBP n w2) → (P3 : ROBP n w3) → (P4 : ROBP n w4) →
    (s1 t1 : Fin w1) → (s2 t2 : Fin w2) → (s3 t3 : Fin w3) → (s4 t4 : Fin w4) →
    crk4_sameOrder4TransferProd P1 P2 P3 P4
      (pairFin (pairFin s1 s2) (pairFin s3 s4)) (pairFin (pairFin t1 t2) (pairFin t3 t4)) =
      cubeSum (fun x : Fin n → Bool => cubeSum (fun y : Fin n → Bool =>
        cubeSum (fun z : Fin n → Bool => cubeSum (fun w : Fin n → Bool =>
          if P1.runFrom s1 x = t1 ∧ P2.runFrom s2 y = t2 ∧ P3.runFrom s3 z = t3 ∧ P4.runFrom s4 w = t4 then
            bsign (xor (xor (bitVecDot x y) (bitVecDot y z)) (bitVecDot z w))
          else 0))))
  | 0, w1, w2, w3, w4, P1, P2, P3, P4, s1, t1, s2, t2, s3, t3, s4, t4 => by
      simp only [crk4_sameOrder4TransferProd, matId, cubeSum, ROBP.runFrom]
      have hd : bitVecDot (fun k : Fin 0 => k.elim0) (fun k : Fin 0 => k.elim0) = false := rfl
      rw [hd]
      by_cases h1 : s1 = t1 <;> by_cases h2 : s2 = t2 <;> by_cases h3 : s3 = t3 <;> by_cases h4 : s4 = t4
      · subst h1; subst h2; subst h3; subst h4; simp [bsign]
      · have hne : pairFin (pairFin s1 s2) (pairFin s3 s4) ≠ pairFin (pairFin t1 t2) (pairFin t3 t4) :=
          fun h => h4 (pairFin_inj (pairFin_inj h).2).2
        simp [hne, h4]
      · have hne : pairFin (pairFin s1 s2) (pairFin s3 s4) ≠ pairFin (pairFin t1 t2) (pairFin t3 t4) :=
          fun h => h3 (pairFin_inj (pairFin_inj h).2).1
        simp [hne, h3]
      · have hne : pairFin (pairFin s1 s2) (pairFin s3 s4) ≠ pairFin (pairFin t1 t2) (pairFin t3 t4) :=
          fun h => h3 (pairFin_inj (pairFin_inj h).2).1
        simp [hne, h3]
      · have hne : pairFin (pairFin s1 s2) (pairFin s3 s4) ≠ pairFin (pairFin t1 t2) (pairFin t3 t4) :=
          fun h => h2 (pairFin_inj (pairFin_inj h).1).2
        simp [hne, h2]
      · have hne : pairFin (pairFin s1 s2) (pairFin s3 s4) ≠ pairFin (pairFin t1 t2) (pairFin t3 t4) :=
          fun h => h2 (pairFin_inj (pairFin_inj h).1).2
        simp [hne, h2]
      · have hne : pairFin (pairFin s1 s2) (pairFin s3 s4) ≠ pairFin (pairFin t1 t2) (pairFin t3 t4) :=
          fun h => h2 (pairFin_inj (pairFin_inj h).1).2
        simp [hne, h2]
      · have hne : pairFin (pairFin s1 s2) (pairFin s3 s4) ≠ pairFin (pairFin t1 t2) (pairFin t3 t4) :=
          fun h => h2 (pairFin_inj (pairFin_inj h).1).2
        simp [hne, h2]
      · have hne : pairFin (pairFin s1 s2) (pairFin s3 s4) ≠ pairFin (pairFin t1 t2) (pairFin t3 t4) :=
          fun h => h1 (pairFin_inj (pairFin_inj h).1).1
        simp [hne, h1]
      · have hne : pairFin (pairFin s1 s2) (pairFin s3 s4) ≠ pairFin (pairFin t1 t2) (pairFin t3 t4) :=
          fun h => h1 (pairFin_inj (pairFin_inj h).1).1
        simp [hne, h1]
      · have hne : pairFin (pairFin s1 s2) (pairFin s3 s4) ≠ pairFin (pairFin t1 t2) (pairFin t3 t4) :=
          fun h => h1 (pairFin_inj (pairFin_inj h).1).1
        simp [hne, h1]
      · have hne : pairFin (pairFin s1 s2) (pairFin s3 s4) ≠ pairFin (pairFin t1 t2) (pairFin t3 t4) :=
          fun h => h1 (pairFin_inj (pairFin_inj h).1).1
        simp [hne, h1]
      · have hne : pairFin (pairFin s1 s2) (pairFin s3 s4) ≠ pairFin (pairFin t1 t2) (pairFin t3 t4) :=
          fun h => h1 (pairFin_inj (pairFin_inj h).1).1
        simp [hne, h1]
      · have hne : pairFin (pairFin s1 s2) (pairFin s3 s4) ≠ pairFin (pairFin t1 t2) (pairFin t3 t4) :=
          fun h => h1 (pairFin_inj (pairFin_inj h).1).1
        simp [hne, h1]
      · have hne : pairFin (pairFin s1 s2) (pairFin s3 s4) ≠ pairFin (pairFin t1 t2) (pairFin t3 t4) :=
          fun h => h1 (pairFin_inj (pairFin_inj h).1).1
        simp [hne, h1]
      · have hne : pairFin (pairFin s1 s2) (pairFin s3 s4) ≠ pairFin (pairFin t1 t2) (pairFin t3 t4) :=
          fun h => h1 (pairFin_inj (pairFin_inj h).1).1
        simp [hne, h1]
  | n + 1, w1, w2, w3, w4, P1, P2, P3, P4, s1, t1, s2, t2, s3, t3, s4, t4 => by
      simp only [crk4_sameOrder4TransferProd, matMul]
      let L := crk4_sameOrder4LayerMat P1 P2 P3 P4 (Fin.last n)
      let T := pairFin (pairFin t1 t2) (pairFin t3 t4)
      have hih : ∀ m : Fin ((w1 * w2) * (w3 * w4)),
          crk4_sameOrder4TransferProd P1.dropLast P2.dropLast P3.dropLast P4.dropLast
              (pairFin (pairFin s1 s2) (pairFin s3 s4)) m * L m T =
          cubeSum (fun x : Fin n → Bool => cubeSum (fun y : Fin n → Bool =>
            cubeSum (fun z : Fin n → Bool => cubeSum (fun w : Fin n → Bool =>
              (if P1.dropLast.runFrom s1 x = fstFin (fstFin m) ∧
                  P2.dropLast.runFrom s2 y = sndFin (fstFin m) ∧
                  P3.dropLast.runFrom s3 z = fstFin (sndFin m) ∧
                  P4.dropLast.runFrom s4 w = sndFin (sndFin m) then
                bsign (xor (xor (bitVecDot x y) (bitVecDot y z)) (bitVecDot z w))
              else 0) * L m T)))) := by
        intro m
        have hm : m = pairFin (pairFin (fstFin (fstFin m)) (sndFin (fstFin m)))
                              (pairFin (fstFin (sndFin m)) (sndFin (sndFin m))) := by
          rw [pairFin_fstFin_sndFin, pairFin_fstFin_sndFin, pairFin_fstFin_sndFin]
        conv => lhs; rw [hm]
        rw [crk4_sameOrder4TransferProd_entry P1.dropLast P2.dropLast P3.dropLast P4.dropLast, ← hm]
        rw [← cubeSum_mul_right]; congr 1; funext x
        rw [← cubeSum_mul_right]; congr 1; funext y
        rw [← cubeSum_mul_right]; congr 1; funext z
        rw [← cubeSum_mul_right]
      rw [finSum_congr hih, crk4_cubeSum4_finSum_comm]
      have hcol : ∀ (x y z w : Fin n → Bool),
          finSum (fun m : Fin ((w1 * w2) * (w3 * w4)) =>
            (if P1.dropLast.runFrom s1 x = fstFin (fstFin m) ∧
                P2.dropLast.runFrom s2 y = sndFin (fstFin m) ∧
                P3.dropLast.runFrom s3 z = fstFin (sndFin m) ∧
                P4.dropLast.runFrom s4 w = sndFin (sndFin m) then
              bsign (xor (xor (bitVecDot x y) (bitVecDot y z)) (bitVecDot z w))
            else 0) * L m T) =
          bsign (xor (xor (bitVecDot x y) (bitVecDot y z)) (bitVecDot z w)) *
            L (pairFin (pairFin (P1.dropLast.runFrom s1 x) (P2.dropLast.runFrom s2 y))
                       (pairFin (P3.dropLast.runFrom s3 z) (P4.dropLast.runFrom s4 w))) T := by
        intro x y z w
        let m0 := pairFin (pairFin (P1.dropLast.runFrom s1 x) (P2.dropLast.runFrom s2 y))
                          (pairFin (P3.dropLast.runFrom s3 z) (P4.dropLast.runFrom s4 w))
        rw [finSum_eq_single m0 (fun m hm => by
          have hne : ¬ (P1.dropLast.runFrom s1 x = fstFin (fstFin m) ∧
                        P2.dropLast.runFrom s2 y = sndFin (fstFin m) ∧
                        P3.dropLast.runFrom s3 z = fstFin (sndFin m) ∧
                        P4.dropLast.runFrom s4 w = sndFin (sndFin m)) := by
            rintro ⟨h1, h2, h3, h4⟩; apply hm
            dsimp only [m0]
            rw [h1, h2, h3, h4, pairFin_fstFin_sndFin, pairFin_fstFin_sndFin, pairFin_fstFin_sndFin]
          rw [ite_eq_right hne, Int.zero_mul])]
        dsimp only [m0]
        simp only [fstFin_pairFin, sndFin_pairFin, and_self, ↓reduceIte]
      simp only [hcol]
      -- Expand RHS `cubeSum` at `n + 1` into `crk4_boolSum` over `(a, b, d, e)`
      have hcube_step : ∀ (G : (Fin (n + 1) → Bool) → (Fin (n + 1) → Bool) →
            (Fin (n + 1) → Bool) → (Fin (n + 1) → Bool) → Int),
          cubeSum (fun x => cubeSum (fun y => cubeSum (fun z => cubeSum (fun w => G x y z w)))) =
          cubeSum (fun x : Fin n → Bool => cubeSum (fun y : Fin n → Bool =>
            cubeSum (fun z : Fin n → Bool => cubeSum (fun w : Fin n → Bool =>
              crk4_boolSum (fun a => crk4_boolSum (fun b => crk4_boolSum (fun d => crk4_boolSum (fun e =>
                G (bsnoc x a) (bsnoc y b) (bsnoc z d) (bsnoc w e))))))))) := by
        intro G
        simp only [cubeSum, crk4_boolSum, ← cubeSum_add]
      rw [hcube_step]
      congr 1; funext x; congr 1; funext y; congr 1; funext z; congr 1; funext w
      dsimp only [L, T, crk4_sameOrder4LayerMat]
      rw [crk4_boolSum_mul_left]; apply crk4_boolSum_congr; intro a
      rw [crk4_boolSum_mul_left]; apply crk4_boolSum_congr; intro b
      rw [crk4_boolSum_mul_left]; apply crk4_boolSum_congr; intro d
      rw [crk4_boolSum_mul_left]; apply crk4_boolSum_congr; intro e
      rw [crk4_kron4_pairFin, P1.runFrom_bsnoc, P2.runFrom_bsnoc, P3.runFrom_bsnoc, P4.runFrom_bsnoc,
          crk4_bitVecDot_bsnoc, crk4_bitVecDot_bsnoc, crk4_bitVecDot_bsnoc]
      by_cases hstep : P1.step (Fin.last n) a (P1.dropLast.runFrom s1 x) = t1 ∧
                       P2.step (Fin.last n) b (P2.dropLast.runFrom s2 y) = t2 ∧
                       P3.step (Fin.last n) d (P3.dropLast.runFrom s3 z) = t3 ∧
                       P4.step (Fin.last n) e (P4.dropLast.runFrom s4 w) = t4
      · rw [ite_eq_left hstep, ite_eq_left hstep, Int.mul_one]
        rw [bsign_xor, bsign_xor, bsign_xor, bsign_xor, bsign_xor, bsign_xor, bsign_xor, bsign_xor, bsign_xor]
        poly_ring_r
      · rw [ite_eq_right hstep, ite_eq_right hstep, Int.mul_zero, Int.mul_zero]

/-- **Exact Same-Order `4`-Forrelation Transfer-Matrix Collapse (`crk4_all_same_order_4forr_transfer`)**:
    for ANY four ROBPs `P1, P2, P3, P4` sharing ANY wire bijection `(σ, σ_inv)`,
    `robpk_fourForrSum` equals the exact `n`-step `((w1 * w2) * (w3 * w4))` integer
    transfer-matrix contraction (`∈ L / GapL` for constant widths). -/
theorem crk4_all_same_order_4forr_transfer {n w1 w2 w3 w4 : Nat}
    (P1 : ROBP n w1) (P2 : ROBP n w2) (P3 : ROBP n w3) (P4 : ROBP n w4)
    (σ σ_inv : Fin n → Fin n)
    (hL : ∀ i, σ_inv (σ i) = i) (hR : ∀ i, σ (σ_inv i) = i) :
    robpk_fourForrSum (robpk_permEval P1 σ) (robpk_permEval P2 σ)
                      (robpk_permEval P3 σ) (robpk_permEval P4 σ) =
      finSum (fun c : Fin ((w1 * w2) * (w3 * w4)) =>
        crk4_sameOrder4TransferProd P1 P2 P3 P4
          (pairFin (pairFin P1.start P2.start) (pairFin P3.start P4.start)) c *
        bsign (xor (xor (xor (P1.accept (fstFin (fstFin c))) (P2.accept (sndFin (fstFin c))))
                        (P3.accept (fstFin (sndFin c))))
                   (P4.accept (sndFin (sndFin c))))) := by
  have hperm : robpk_fourForrSum (robpk_permEval P1 σ) (robpk_permEval P2 σ)
                                 (robpk_permEval P3 σ) (robpk_permEval P4 σ) =
      robpk_fourForrSum P1.eval P2.eval P3.eval P4.eval := by
    unfold robpk_fourForrSum robpk_permEval
    let act : (Fin n → Bool) → (Fin n → Bool) := fun x i => x (σ i)
    let inv : (Fin n → Bool) → (Fin n → Bool) := fun x i => x (σ_inv i)
    have hactL : ∀ x, inv (act x) = x := fun x => funext fun i => by dsimp [act, inv]; rw [hR i]
    have hactR : ∀ x, act (inv x) = x := fun x => funext fun i => by dsimp [act, inv]; rw [hL i]
    rw [← cubeSum_bijection inv act hactR hactL]; congr 1; funext x
    rw [← cubeSum_bijection inv act hactR hactL]; congr 1; funext y
    rw [← cubeSum_bijection inv act hactR hactL]; congr 1; funext z
    rw [← cubeSum_bijection inv act hactR hactL]; congr 1; funext w
    have hx : (fun t => inv x (σ t)) = x := hactR x
    have hy : (fun t => inv y (σ t)) = y := hactR y
    have hz : (fun t => inv z (σ t)) = z := hactR z
    have hw : (fun t => inv w (σ t)) = w := hactR w
    have hd1 : bitVecDot (inv x) (inv y) = bitVecDot x y := by
      have h := bitVecDot_perm σ σ_inv hL hR (inv x) (inv y); rw [hx, hy] at h; exact h.symm
    have hd2 : bitVecDot (inv y) (inv z) = bitVecDot y z := by
      have h := bitVecDot_perm σ σ_inv hL hR (inv y) (inv z); rw [hy, hz] at h; exact h.symm
    have hd3 : bitVecDot (inv z) (inv w) = bitVecDot z w := by
      have h := bitVecDot_perm σ σ_inv hL hR (inv z) (inv w); rw [hz, hw] at h; exact h.symm
    rw [hx, hy, hz, hw, hd1, hd2, hd3]
  rw [hperm]
  have hterm : ∀ c : Fin ((w1 * w2) * (w3 * w4)),
      crk4_sameOrder4TransferProd P1 P2 P3 P4
        (pairFin (pairFin P1.start P2.start) (pairFin P3.start P4.start)) c *
      bsign (xor (xor (xor (P1.accept (fstFin (fstFin c))) (P2.accept (sndFin (fstFin c))))
                      (P3.accept (fstFin (sndFin c))))
                 (P4.accept (sndFin (sndFin c)))) =
      cubeSum (fun x : Fin n → Bool => cubeSum (fun y : Fin n → Bool =>
        cubeSum (fun z : Fin n → Bool => cubeSum (fun w : Fin n → Bool =>
          if P1.run x = fstFin (fstFin c) ∧ P2.run y = sndFin (fstFin c) ∧
             P3.run z = fstFin (sndFin c) ∧ P4.run w = sndFin (sndFin c) then
            bsign (xor (xor (xor (xor (xor (xor (P1.eval x) (bitVecDot x y)) (P2.eval y))
                                      (bitVecDot y z)) (P3.eval z)) (bitVecDot z w)) (P4.eval w))
          else 0)))) := by
    intro c
    have hc : c = pairFin (pairFin (fstFin (fstFin c)) (sndFin (fstFin c)))
                          (pairFin (fstFin (sndFin c)) (sndFin (sndFin c))) := by
      rw [pairFin_fstFin_sndFin, pairFin_fstFin_sndFin, pairFin_fstFin_sndFin]
    conv => lhs; rw [hc]
    rw [crk4_sameOrder4TransferProd_entry P1 P2 P3 P4, ← hc]
    rw [← cubeSum_mul_right]; congr 1; funext x
    rw [← cubeSum_mul_right]; congr 1; funext y
    rw [← cubeSum_mul_right]; congr 1; funext z
    rw [← cubeSum_mul_right]; congr 1; funext w
    by_cases h : P1.run x = fstFin (fstFin c) ∧ P2.run y = sndFin (fstFin c) ∧
                 P3.run z = fstFin (sndFin c) ∧ P4.run w = sndFin (sndFin c)
    · rcases h with ⟨h1, h2, h3, h4⟩
      simp only [ROBP.run] at h1 h2 h3 h4
      simp only [h1, h2, h3, h4, and_self, ↓reduceIte, ROBP.eval, ROBP.run]
      rw [bsign_xor, bsign_xor, bsign_xor, bsign_xor, bsign_xor,
          bsign_xor, bsign_xor, bsign_xor, bsign_xor, bsign_xor, bsign_xor]
      poly_ring_r
    · have h' : ¬ (P1.runFrom P1.start x = fstFin (fstFin c) ∧ P2.runFrom P2.start y = sndFin (fstFin c) ∧
                   P3.runFrom P3.start z = fstFin (sndFin c) ∧ P4.runFrom P4.start w = sndFin (sndFin c)) := h
      rw [ite_eq_right h, ite_eq_right h', Int.zero_mul]
  simp only [hterm]
  rw [crk4_cubeSum4_finSum_comm]
  unfold robpk_fourForrSum
  congr 1; funext x; congr 1; funext y; congr 1; funext z; congr 1; funext w
  let c0 := pairFin (pairFin (P1.run x) (P2.run y)) (pairFin (P3.run z) (P4.run w))
  rw [finSum_eq_single c0 (fun c hc => by
    have hne : ¬ (P1.run x = fstFin (fstFin c) ∧ P2.run y = sndFin (fstFin c) ∧
                  P3.run z = fstFin (sndFin c) ∧ P4.run w = sndFin (sndFin c)) := by
      rintro ⟨h1, h2, h3, h4⟩; apply hc
      dsimp only [c0]
      rw [h1, h2, h3, h4, pairFin_fstFin_sndFin, pairFin_fstFin_sndFin, pairFin_fstFin_sndFin]
    rw [ite_eq_right hne])]
  dsimp only [c0]
  simp only [fstFin_pairFin, sndFin_pairFin, and_self, ↓reduceIte]

-- Sliding-window bandwidth-B permutation compilation into unpermuted width-(w * 2^(2B)) ROBP

private def crk4_shiftWin {K : Nat} (win : Fin K → Bool) (b : Bool) : Fin K → Bool :=
  fun d => if h : d.val + 1 < K then win ⟨d.val + 1, h⟩ else b

private def crk4_runPrefix {n w : Nat} (P : ROBP n w) (x : Fin n → Bool) :
    (k : Nat) → k ≤ n → Fin w
  | 0, _ => P.start
  | k + 1, hk => P.step ⟨k, by omega⟩ (x ⟨k, by omega⟩) (crk4_runPrefix P x k (by omega))

private theorem crk4_runPrefix_eq_run :
    {n w : Nat} → (P : ROBP n w) → (x : Fin n → Bool) →
    crk4_runPrefix P x n (Nat.le_refl n) = P.run x
  | 0, _, _, _ => rfl
  | n + 1, _, P, x => by
      have hdrop : ∀ (k : Nat) (hk : k ≤ n),
          crk4_runPrefix P x k (by omega) =
            crk4_runPrefix P.dropLast (fun j : Fin n => x j.castSucc) k hk := by
        intro k; induction k with
        | zero => intro _; rfl
        | succ k ih =>
            intro hk; simp only [crk4_runPrefix]
            rw [ih (by omega)]; rfl
      simp only [crk4_runPrefix]
      rw [hdrop n (Nat.le_refl n), crk4_runPrefix_eq_run P.dropLast (fun j => x j.castSucc)]
      rfl

private theorem crk4_runPrefix_congr {n w : Nat} (P : ROBP n w) (x : Fin n → Bool)
    {k1 k2 : Nat} (h1 : k1 ≤ n) (h2 : k2 ≤ n) (heq : k1 = k2) :
    crk4_runPrefix P x k1 h1 = crk4_runPrefix P x k2 h2 := by
  subst heq; rfl

private theorem crk4_runPrefix_step_eq {n w : Nat} (P : ROBP n w) (x : Fin n → Bool)
    {k1 k2 : Nat} (h1 : k1 < n) (h2 : k2 ≤ n) (heq : k2 = k1 + 1) :
    P.step ⟨k1, h1⟩ (x ⟨k1, h1⟩) (crk4_runPrefix P x k1 (Nat.le_of_lt h1)) =
      crk4_runPrefix P x k2 h2 := by
  subst heq; rfl

private def crk4_runBandTail {n w B : Nat} (P : ROBP n w) (σ : Fin n → Fin n)
    (hB : ∀ i : Fin n, i.val ≤ (σ i).val + B ∧ (σ i).val ≤ i.val + B)
    (win : Fin (2 * B) → Bool) (s0 : Fin w) :
    (k : Nat) → k ≤ n → Fin w
  | 0, _ => s0
  | k + 1, hk =>
      let prev := crk4_runBandTail P σ hB win s0 k (by omega)
      if hge : n - B ≤ k then
        let i : Fin n := ⟨k, by omega⟩
        let idx : Fin (2 * B) := ⟨(σ i).val + 2 * B - n, by
          have hi := (hB i).1; dsimp only [i] at hi; have hlt := (σ i).isLt; omega⟩
        P.step i (win idx) prev
      else prev

/-- Explicit sliding-window unpermuted ROBP of width `w * 2^{2B}` compiling `P ∘ σ` whenever
    `σ : Fin n → Fin n` has bandwidth at most `B` (`|σ(i) - i| ≤ B` for all `i`). -/
def crk4_bandCompileROBP {n w B : Nat} (P : ROBP n w) (σ : Fin n → Fin n)
    (hB : ∀ i : Fin n, i.val ≤ (σ i).val + B ∧ (σ i).val ≤ i.val + B) :
    ROBP n (w * 2 ^ (2 * B)) where
  start := pairFin P.start (encodeBits (fun _ : Fin (2 * B) => false))
  step t b st :=
    let s := fstFin st
    let win := decodeBits (sndFin st)
    let win' := crk4_shiftWin win b
    if ht : t.val < B then
      pairFin s (encodeBits win')
    else
      let i : Fin n := ⟨t.val - B, by omega⟩
      let inBit : Bool :=
        if hlt : (σ i).val < t.val then
          win ⟨(σ i).val + 2 * B - t.val, by
            have hi := (hB i).1; have hit : i.val = t.val - B := rfl; omega⟩
        else b
      pairFin (P.step i inBit s) (encodeBits win')
  accept st :=
    let s := fstFin st
    let win := decodeBits (sndFin st)
    P.accept (crk4_runBandTail P σ hB win s n (Nat.le_refl n))

/-- **Sliding-Window Bandwidth-`B` Compilation Theorem (`crk4_band_perm_robp_compile`)**:
    for ANY `P : ROBP n w` and ANY wire map `σ : Fin n → Fin n` of bandwidth `≤ B`,
    `(crk4_bandCompileROBP P σ hB).eval x = robpk_permEval P σ x` identically. -/
theorem crk4_band_perm_robp_compile {n w B : Nat} (P : ROBP n w) (σ : Fin n → Fin n)
    (hB : ∀ i : Fin n, i.val ≤ (σ i).val + B ∧ (σ i).val ≤ i.val + B)
    (x : Fin n → Bool) :
    (crk4_bandCompileROBP P σ hB).eval x = robpk_permEval P σ x := by
  let Q := crk4_bandCompileROBP P σ hB
  let winOf : (t : Nat) → t ≤ n → (Fin (2 * B) → Bool) := fun t _ d =>
    if h : 2 * B ≤ t + d.val then
      x ⟨t + d.val - 2 * B, by have := d.isLt; omega⟩
    else false
  have hinv : ∀ (t : Nat) (ht : t ≤ n),
      crk4_runPrefix Q x t ht =
        pairFin (crk4_runPrefix P (fun i => x (σ i)) (t - B) (by omega))
                (encodeBits (winOf t ht)) := by
    intro t; induction t with
    | zero =>
        intro ht
        simp only [crk4_runPrefix, Nat.zero_sub]
        change pairFin P.start (encodeBits (fun _ => false)) =
               pairFin P.start (encodeBits (winOf 0 ht))
        congr 1; congr 1; funext d
        dsimp only [winOf]
        have hlt : ¬ (2 * B ≤ 0 + d.val) := by have := d.isLt; omega
        rw [dite_eq_right hlt]
    | succ t ih =>
        intro ht
        simp only [crk4_runPrefix]
        rw [ih (by omega)]
        dsimp only [Q, crk4_bandCompileROBP]
        simp only [fstFin_pairFin, sndFin_pairFin, decodeBits_encodeBits]
        have hwin_eq : crk4_shiftWin (winOf t (by omega)) (x ⟨t, by omega⟩) = winOf (t + 1) ht := by
          funext d; dsimp only [crk4_shiftWin, winOf]
          by_cases h1 : d.val + 1 < 2 * B
          · simp only [h1, ↓reduceDIte]
            by_cases h2 : 2 * B ≤ t + (d.val + 1)
            · have h3 : 2 * B ≤ t + 1 + d.val := by omega
              simp only [h2, h3, ↓reduceDIte]
              congr 1; ext; dsimp only; omega
            · have h3 : ¬ (2 * B ≤ t + 1 + d.val) := by omega
              simp only [h2, h3, ↓reduceDIte]
          · have hd_last : d.val + 1 = 2 * B := by have := d.isLt; omega
            have h3 : 2 * B ≤ t + 1 + d.val := by omega
            simp only [h1, h3, ↓reduceDIte]
            congr 1; ext; dsimp only; omega
        by_cases hltB : t < B
        · simp only [hltB, ↓reduceDIte]
          rw [hwin_eq]
          congr 1
          exact crk4_runPrefix_congr P (fun i => x (σ i)) (by omega) (by omega) (by omega)
        · simp only [hltB, ↓reduceDIte]
          rw [hwin_eq]
          have hbit :
              (if hlt : (σ ⟨t - B, by omega⟩).val < t then
                 winOf t (by omega) ⟨(σ ⟨t - B, by omega⟩).val + 2 * B - t, by
                   have hi := (hB ⟨t - B, by omega⟩).1; dsimp only at hi; omega⟩
               else x ⟨t, by omega⟩) =
              x (σ ⟨t - B, by omega⟩) := by
            by_cases hlt : (σ ⟨t - B, by omega⟩).val < t
            · simp only [hlt, ↓reduceDIte]
              dsimp only [winOf]
              have hi := (hB ⟨t - B, by omega⟩).1; dsimp only at hi
              have hge : 2 * B ≤ t + ((σ ⟨t - B, by omega⟩).val + 2 * B - t) := by omega
              simp only [hge, ↓reduceDIte]
              congr 1; ext; dsimp only; omega
            · simp only [hlt, ↓reduceDIte]
              have hi2 := (hB ⟨t - B, by omega⟩).2; dsimp only at hi2
              congr 1; ext; dsimp only; omega
          rw [hbit]
          congr 1
          exact crk4_runPrefix_step_eq P (fun i => x (σ i)) (by omega) (by omega) (by omega)
  have htail_eq : ∀ (k : Nat) (hk : k ≤ n),
      crk4_runBandTail P σ hB (winOf n (Nat.le_refl n))
        (crk4_runPrefix P (fun i => x (σ i)) (n - B) (by omega)) k hk =
      if n - B ≤ k then crk4_runPrefix P (fun i => x (σ i)) k hk
      else crk4_runPrefix P (fun i => x (σ i)) (n - B) (by omega) := by
    intro k; induction k with
    | zero =>
        intro hk
        simp only [crk4_runBandTail]
        by_cases h0 : n - B ≤ 0
        · simp only [h0, ↓reduceIte]
          exact crk4_runPrefix_congr P (fun i => x (σ i)) (by omega) hk (by omega)
        · simp only [h0, ↓reduceIte]
    | succ k ih =>
        intro hk
        simp only [crk4_runBandTail]
        rw [ih (by omega)]
        by_cases hge : n - B ≤ k
        · have hge1 : n - B ≤ k + 1 := by omega
          simp only [hge, hge1, ↓reduceDIte, ↓reduceIte]
          have hwin_k : winOf n (Nat.le_refl n)
              ⟨(σ ⟨k, by omega⟩).val + 2 * B - n, by
                have hi := (hB ⟨k, by omega⟩).1; dsimp only at hi; have hlt := (σ ⟨k, by omega⟩).isLt; omega⟩ =
              x (σ ⟨k, by omega⟩) := by
            dsimp only [winOf]
            have hi := (hB ⟨k, by omega⟩).1; dsimp only at hi
            have h2b : 2 * B ≤ n + ((σ ⟨k, by omega⟩).val + 2 * B - n) := by omega
            simp only [h2b, ↓reduceDIte]
            congr 1; ext; dsimp only; omega
          rw [hwin_k]; rfl
        · by_cases hge1 : n - B ≤ k + 1
          · simp only [hge, hge1, ↓reduceDIte, ↓reduceIte]
            exact crk4_runPrefix_congr P (fun i => x (σ i)) (by omega) hk (by omega)
          · simp only [hge, hge1, ↓reduceDIte, ↓reduceIte]
  unfold ROBP.eval robpk_permEval
  rw [← crk4_runPrefix_eq_run Q x, hinv n (Nat.le_refl n)]
  dsimp only [Q, crk4_bandCompileROBP]
  simp only [fstFin_pairFin, sndFin_pairFin, decodeBits_encodeBits]
  rw [htail_eq n (Nat.le_refl n)]
  have hnb : n - B ≤ n := Nat.sub_le n B
  simp only [hnb, ↓reduceIte]
  rw [crk4_runPrefix_eq_run P (fun i => x (σ i))]
  rfl

/-- **Bounded-Bandwidth `4`-Forrelation Exact Collapse (`crk4_bounded_bandwidth_4forr_exact`)**:
    whenever all four permuted ROBPs have bandwidth at most `B` relative to a common sweep
    bijection `(τ, τ_inv)` (meaning `|τ_inv (π_a i) - i| ≤ B`), `robpk_fourForrSum` equals
    the exact `n`-step `((w1 * 2^{2B}) * (w2 * 2^{2B})) * ((w3 * 2^{2B}) * (w4 * 2^{2B}))`
    integer transfer-matrix contraction (`∈ L / GapL ⊆ P` for constant `B` and widths). -/
theorem crk4_bounded_bandwidth_4forr_exact {n w1 w2 w3 w4 B : Nat}
    (P1 : ROBP n w1) (P2 : ROBP n w2) (P3 : ROBP n w3) (P4 : ROBP n w4)
    (τ τ_inv : Fin n → Fin n)
    (hτL : ∀ i, τ_inv (τ i) = i) (hτR : ∀ i, τ (τ_inv i) = i)
    (π1 π2 π3 π4 : Fin n → Fin n)
    (hB1 : ∀ i : Fin n, i.val ≤ (τ_inv (π1 i)).val + B ∧ (τ_inv (π1 i)).val ≤ i.val + B)
    (hB2 : ∀ i : Fin n, i.val ≤ (τ_inv (π2 i)).val + B ∧ (τ_inv (π2 i)).val ≤ i.val + B)
    (hB3 : ∀ i : Fin n, i.val ≤ (τ_inv (π3 i)).val + B ∧ (τ_inv (π3 i)).val ≤ i.val + B)
    (hB4 : ∀ i : Fin n, i.val ≤ (τ_inv (π4 i)).val + B ∧ (τ_inv (π4 i)).val ≤ i.val + B) :
    let Q1 := crk4_bandCompileROBP P1 (fun i => τ_inv (π1 i)) hB1
    let Q2 := crk4_bandCompileROBP P2 (fun i => τ_inv (π2 i)) hB2
    let Q3 := crk4_bandCompileROBP P3 (fun i => τ_inv (π3 i)) hB3
    let Q4 := crk4_bandCompileROBP P4 (fun i => τ_inv (π4 i)) hB4
    robpk_fourForrSum (robpk_permEval P1 π1) (robpk_permEval P2 π2)
                      (robpk_permEval P3 π3) (robpk_permEval P4 π4) =
      finSum (fun c : Fin (((w1 * 2 ^ (2 * B)) * (w2 * 2 ^ (2 * B))) *
                           ((w3 * 2 ^ (2 * B)) * (w4 * 2 ^ (2 * B)))) =>
        crk4_sameOrder4TransferProd Q1 Q2 Q3 Q4
          (pairFin (pairFin Q1.start Q2.start) (pairFin Q3.start Q4.start)) c *
        bsign (xor (xor (xor (Q1.accept (fstFin (fstFin c))) (Q2.accept (sndFin (fstFin c))))
                        (Q3.accept (fstFin (sndFin c))))
                   (Q4.accept (sndFin (sndFin c))))) := by
  intro Q1 Q2 Q3 Q4
  have hQ : ∀ {w : Nat} (P : ROBP n w) (π : Fin n → Fin n)
      (hB : ∀ i : Fin n, i.val ≤ (τ_inv (π i)).val + B ∧ (τ_inv (π i)).val ≤ i.val + B),
      robpk_permEval P π = robpk_permEval (crk4_bandCompileROBP P (fun i => τ_inv (π i)) hB) τ := by
    intro w P π hB; funext x
    unfold robpk_permEval
    rw [crk4_band_perm_robp_compile P (fun i => τ_inv (π i)) hB (fun t => x (τ t))]
    unfold robpk_permEval
    congr 1; funext i; dsimp only; rw [hτR (π i)]
  rw [hQ P1 π1 hB1, hQ P2 π2 hB2, hQ P3 π3 hB3, hQ P4 π4 hB4]
  exact crk4_all_same_order_4forr_transfer Q1 Q2 Q3 Q4 τ τ_inv hτL hτR

-- Same-outer + width-2 inner exact GapL collapse via (n + 1)^2 rank-1 weighted transfer products

/-- Coefficient `c_k` in the `(n + 1)`-term rank-1 sign expansion of `bsign (P.eval x)`
    for any width-2 ROBP `P : ROBP n 2`. -/
def crk4_width2SignCoeff {n : Nat} (P : ROBP n 2) (k : Fin (n + 1)) : Int :=
  if P.accept ⟨0, by decide⟩ = P.accept ⟨1, by decide⟩ then
    if k.val = 0 then bsign (P.accept ⟨0, by decide⟩) else 0
  else
    let sgn : Int := if P.accept ⟨0, by decide⟩ = false then 1 else -1
    sgn * (if k.val = 0 ∧ n = 0 then width2Sign P.start else 1)

/-- Per-coordinate rank-1 factor `fac_k(j, b)` in the `(n + 1)`-term expansion of `bsign (P.eval x)`. -/
def crk4_width2SignFactor {n : Nat} (P : ROBP n 2) (k : Fin (n + 1)) (j : Fin n) (b : Bool) : Int :=
  if P.accept ⟨0, by decide⟩ = P.accept ⟨1, by decide⟩ then 1
  else width2Rank1Factor P k j b

/-- Exact `(n + 1)`-term rank-1 decomposition of `bsign (P.eval x)` for every width-2 ROBP. -/
theorem crk4_width2_eval_rank1_decomp {n : Nat} (P : ROBP n 2) (x : Fin n → Bool) :
    bsign (P.eval x) =
      finSum (fun k : Fin (n + 1) =>
        crk4_width2SignCoeff P k * finProd (fun j : Fin n => crk4_width2SignFactor P k j (x j))) := by
  have hones : ∀ m : Nat, finProd (fun _ : Fin m => (1 : Int)) = 1 := by
    intro m; induction m with
    | zero => rfl
    | succ m ih => simp only [finProd, ih, Int.mul_one]
  by_cases hconst : P.accept ⟨0, by decide⟩ = P.accept ⟨1, by decide⟩
  · have hev : P.eval x = P.accept ⟨0, by decide⟩ := by
      unfold ROBP.eval
      cases hrun : P.run x with
      | mk v hv =>
          have hv01 : v = 0 ∨ v = 1 := by omega
          rcases hv01 with rfl | rfl
          · rfl
          · exact hconst.symm
    rw [hev]
    have hrew : (fun k : Fin (n + 1) =>
        crk4_width2SignCoeff P k * finProd (fun j : Fin n => crk4_width2SignFactor P k j (x j))) =
        (fun k => if k = ⟨0, Nat.succ_pos n⟩ then bsign (P.accept ⟨0, by decide⟩) else 0) := by
      funext k
      unfold crk4_width2SignCoeff crk4_width2SignFactor
      simp only [hconst, ↓reduceIte, hones, Int.mul_one]
      by_cases hk : k = ⟨0, Nat.succ_pos n⟩
      · subst hk; simp
      · have hkv : k.val ≠ 0 := fun h => hk (Fin.ext h)
        rw [ite_eq_right hkv, ite_eq_right hk]
    rw [hrew, finSum_single]
  · have hsign : bsign (P.eval x) =
        (if P.accept ⟨0, by decide⟩ = false then (1 : Int) else -1) * width2Sign (P.run x) := by
      unfold ROBP.eval width2Sign
      cases ha0 : P.accept ⟨0, by decide⟩ <;> cases ha1 : P.accept ⟨1, by decide⟩
      · rw [ha0, ha1] at hconst; exact absurd rfl hconst
      · cases hrun : P.run x with
        | mk v hv =>
            have hv01 : v = 0 ∨ v = 1 := by omega
            rcases hv01 with rfl | rfl
            · change bsign (P.accept ⟨0, by decide⟩) = _; rw [ha0]; rfl
            · change bsign (P.accept ⟨1, by decide⟩) = _; rw [ha1]; rfl
      · cases hrun : P.run x with
        | mk v hv =>
            have hv01 : v = 0 ∨ v = 1 := by omega
            rcases hv01 with rfl | rfl
            · change bsign (P.accept ⟨0, by decide⟩) = _; rw [ha0]; rfl
            · change bsign (P.accept ⟨1, by decide⟩) = _; rw [ha1]; rfl
      · rw [ha0, ha1] at hconst; exact absurd rfl hconst
    rw [hsign, width2_robp_rank1_decomp P x, ← finSum_mul_left]
    apply finSum_congr; intro k
    unfold crk4_width2SignCoeff crk4_width2SignFactor
    simp only [hconst, ↓reduceIte]
    poly_ring_r

private def crk4_swapFin {n : Nat} (a b x : Fin n) : Fin n :=
  if x = a then b else if x = b then a else x

private theorem crk4_swapFin_involutive {n : Nat} (a b x : Fin n) :
    crk4_swapFin a b (crk4_swapFin a b x) = x := by
  unfold crk4_swapFin
  by_cases hxa : x = a
  · subst hxa; by_cases hab : x = b <;> simp [hab, Ne.symm]
  · by_cases hxb : x = b
    · subst hxb; simp [hxa]
    · simp [hxa, hxb]

private theorem crk4_finProd_replace_mul :
    {n : Nat} → (f : Fin n → Int) → (k : Fin n) → (c d : Int) →
    finProd (fun i => if i = k then c else f i) * d =
    finProd (fun i => if i = k then d else f i) * c
  | 0, _, k, _, _ => k.elim0
  | n + 1, f, k, c, d => by
      simp only [finProd]
      refine Fin.lastCases ?_ (fun j => ?_) k
      · simp only [↓reduceIte]
        have h1 : (fun i : Fin n => if i.castSucc = Fin.last n then c else f i.castSucc) =
            (fun i => f i.castSucc) := funext fun i => by simp [Fin.castSucc_ne_last i]
        have h2 : (fun i : Fin n => if i.castSucc = Fin.last n then d else f i.castSucc) =
            (fun i => f i.castSucc) := funext fun i => by simp [Fin.castSucc_ne_last i]
        rw [h1, h2]; poly_ring_r
      · simp only [(Fin.castSucc_ne_last j).symm, ↓reduceIte]
        have h1 : (fun i : Fin n => if i.castSucc = j.castSucc then c else f i.castSucc) =
            (fun i => if i = j then c else f i.castSucc) := funext fun i => by simp [Fin.castSucc_inj]
        have h2 : (fun i : Fin n => if i.castSucc = j.castSucc then d else f i.castSucc) =
            (fun i => if i = j then d else f i.castSucc) := funext fun i => by simp [Fin.castSucc_inj]
        rw [h1, h2]
        have ih := crk4_finProd_replace_mul (fun i => f i.castSucc) j c d
        calc (finProd (fun i => if i = j then c else f i.castSucc) * f (Fin.last n)) * d
            = (finProd (fun i => if i = j then c else f i.castSucc) * d) * f (Fin.last n) := by poly_ring_r
          _ = (finProd (fun i => if i = j then d else f i.castSucc) * c) * f (Fin.last n) := by rw [ih]
          _ = (finProd (fun i => if i = j then d else f i.castSucc) * f (Fin.last n)) * c := by poly_ring_r

private theorem crk4_finProd_swap_last {n : Nat} (f : Fin (n + 1) → Int) (p : Fin (n + 1)) :
    finProd (fun i => f (crk4_swapFin p (Fin.last n) i)) = finProd f := by
  refine Fin.lastCases ?_ (fun j => ?_) p
  · congr 1; funext i; unfold crk4_swapFin
    by_cases h : i = Fin.last n
    · subst h; simp
    · simp [h]
  · simp only [finProd]
    have hlast : crk4_swapFin j.castSucc (Fin.last n) (Fin.last n) = j.castSucc := by
      unfold crk4_swapFin; simp [(Fin.castSucc_ne_last j).symm]
    have hpre : (fun i : Fin n => f (crk4_swapFin j.castSucc (Fin.last n) i.castSucc)) =
        (fun i => if i = j then f (Fin.last n) else f i.castSucc) := by
      funext i; unfold crk4_swapFin
      by_cases hij : i = j
      · subst hij; simp
      · have hne1 : i.castSucc ≠ j.castSucc := fun h => hij (Fin.castSucc_inj.mp h)
        simp [hij, hne1, Fin.castSucc_ne_last i]
    rw [hlast, hpre]
    have hrep := crk4_finProd_replace_mul (fun i => f i.castSucc) j (f (Fin.last n)) (f j.castSucc)
    have hsame : (fun i : Fin n => if i = j then f j.castSucc else f i.castSucc) =
        (fun i => f i.castSucc) := funext fun i => by by_cases hij : i = j <;> simp [hij]
    rw [hsame] at hrep; exact hrep

private theorem crk4_finProd_bijection :
    {n : Nat} → (π π_inv : Fin n → Fin n) →
    (∀ i, π_inv (π i) = i) → (∀ j, π (π_inv j) = j) →
    (a : Fin n → Int) → finProd (fun i => a (π i)) = finProd a
  | 0, _, _, _, _, _ => rfl
  | n + 1, π, π_inv, hL, hR, a => by
      let p : Fin (n + 1) := π (Fin.last n)
      let σ : Fin (n + 1) → Fin (n + 1) := crk4_swapFin p (Fin.last n)
      let π1 : Fin (n + 1) → Fin (n + 1) := fun i => σ (π i)
      let π1Inv : Fin (n + 1) → Fin (n + 1) := fun j => π_inv (σ j)
      have hπ1_last : π1 (Fin.last n) = Fin.last n := by dsimp [π1, σ, p, crk4_swapFin]; simp
      have hπ1_L : ∀ i, π1Inv (π1 i) = i := fun i => by dsimp [π1, π1Inv, σ]; rw [crk4_swapFin_involutive, hL]
      have hπ1_R : ∀ j, π1 (π1Inv j) = j := fun j => by dsimp [π1, π1Inv, σ]; rw [hR, crk4_swapFin_involutive]
      have hπ1_lt : ∀ i : Fin n, (π1 i.castSucc).val < n := by
        intro i
        have hne : π1 i.castSucc ≠ Fin.last n := fun h => by
          have h1 := congrArg π1Inv h; rw [hπ1_L, ← hπ1_last, hπ1_L] at h1
          exact Fin.castSucc_ne_last i h1
        have hlt := (π1 i.castSucc).isLt
        have hnv : (π1 i.castSucc).val ≠ n := fun hv => hne (Fin.ext hv)
        omega
      have hπ1Inv_lt : ∀ j : Fin n, (π1Inv j.castSucc).val < n := by
        intro j
        have hne : π1Inv j.castSucc ≠ Fin.last n := fun h => by
          have h1 := congrArg π1 h; rw [hπ1_R, hπ1_last] at h1
          exact Fin.castSucc_ne_last j h1
        have hlt := (π1Inv j.castSucc).isLt
        have hnv : (π1Inv j.castSucc).val ≠ n := fun hv => hne (Fin.ext hv)
        omega
      let ρ : Fin n → Fin n := fun i => ⟨(π1 i.castSucc).val, hπ1_lt i⟩
      let ρInv : Fin n → Fin n := fun j => ⟨(π1Inv j.castSucc).val, hπ1Inv_lt j⟩
      have hρ_cast : ∀ i : Fin n, (ρ i).castSucc = π1 i.castSucc := fun _ => Fin.ext rfl
      have hρInv_cast : ∀ j : Fin n, (ρInv j).castSucc = π1Inv j.castSucc := fun _ => Fin.ext rfl
      have hρL : ∀ i, ρInv (ρ i) = i := fun i => Fin.castSucc_inj.mp (by rw [hρInv_cast, hρ_cast, hπ1_L])
      have hρR : ∀ j, ρ (ρInv j) = j := fun j => Fin.castSucc_inj.mp (by rw [hρ_cast, hρInv_cast, hπ1_R])
      let b : Fin (n + 1) → Int := fun j => a (σ j)
      have ha_eq : (fun r => a (π r)) = (fun r => b (π1 r)) :=
        funext fun r => by dsimp [b, π1, σ]; rw [crk4_swapFin_involutive]
      rw [ha_eq]
      simp only [finProd, hπ1_last]
      have hpre : (fun r : Fin n => b (π1 r.castSucc)) = (fun r => b (ρ r).castSucc) :=
        funext fun r => by rw [hρ_cast]
      rw [hpre, crk4_finProd_bijection ρ ρInv hρL hρR (fun j => b j.castSucc)]
      exact crk4_finProd_swap_last a p

/-- Single-layer `(w1 * w4) × (w1 * w4)` rank-1 weighted `4`-Forrelation transfer matrix
    for outer ROBPs `(P1, P4)` and per-coordinate inner rank-1 weights `(α, β)` on `(y, z)`. -/
def crk4_rank1Weighted4LayerMat {n w1 w4 : Nat}
    (P1 : ROBP n w1) (P4 : ROBP n w4)
    (α β : Fin n → Bool → Int) (i : Fin n) : Mat (w1 * w4) (w1 * w4) Int :=
  fun r c =>
    crk4_boolSum (fun a => crk4_boolSum (fun b => crk4_boolSum (fun d => crk4_boolSum (fun e =>
      bsign (xor (xor (a && b) (b && d)) (d && e)) * α i b * β i d *
        robpMatKron (P1.transMat i a) (P4.transMat i e) r c))))

/-- Exact `n`-step `(w1 * w4) × (w1 * w4)` rank-1 weighted transfer product. -/
def crk4_rank1Weighted4TransferProd :
    {n w1 w4 : Nat} → ROBP n w1 → ROBP n w4 →
    (Fin n → Bool → Int) → (Fin n → Bool → Int) → Mat (w1 * w4) (w1 * w4) Int
  | 0, w1, w4, _, _, _, _ => matId (w1 * w4)
  | _ + 1, _, _, P1, P4, α, β =>
      matMul (crk4_rank1Weighted4TransferProd P1.dropLast P4.dropLast
                (fun j => α j.castSucc) (fun j => β j.castSucc))
             (crk4_rank1Weighted4LayerMat P1 P4 α β (Fin.last _))

theorem crk4_rank1Weighted4TransferProd_entry :
    {n w1 w4 : Nat} → (P1 : ROBP n w1) → (P4 : ROBP n w4) →
    (α β : Fin n → Bool → Int) → (s1 t1 : Fin w1) → (s4 t4 : Fin w4) →
    crk4_rank1Weighted4TransferProd P1 P4 α β (pairFin s1 s4) (pairFin t1 t4) =
      cubeSum (fun x : Fin n → Bool => cubeSum (fun y : Fin n → Bool =>
        cubeSum (fun z : Fin n → Bool => cubeSum (fun w : Fin n → Bool =>
          if P1.runFrom s1 x = t1 ∧ P4.runFrom s4 w = t4 then
            bsign (xor (xor (bitVecDot x y) (bitVecDot y z)) (bitVecDot z w)) *
              finProd (fun i => α i (y i)) * finProd (fun i => β i (z i))
          else 0))))
  | 0, w1, w4, P1, P4, α, β, s1, t1, s4, t4 => by
      simp only [crk4_rank1Weighted4TransferProd, matId, cubeSum, ROBP.runFrom, finProd]
      have hd : bitVecDot (fun k : Fin 0 => k.elim0) (fun k : Fin 0 => k.elim0) = false := rfl
      rw [hd]
      by_cases h1 : s1 = t1 <;> by_cases h4 : s4 = t4
      · subst h1; subst h4; simp [bsign]
      · have hne : pairFin s1 s4 ≠ pairFin t1 t4 := fun h => h4 (pairFin_inj h).2
        simp [hne, h4]
      · have hne : pairFin s1 s4 ≠ pairFin t1 t4 := fun h => h1 (pairFin_inj h).1
        simp [hne, h1]
      · have hne : pairFin s1 s4 ≠ pairFin t1 t4 := fun h => h1 (pairFin_inj h).1
        simp [hne, h1]
  | n + 1, w1, w4, P1, P4, α, β, s1, t1, s4, t4 => by
      simp only [crk4_rank1Weighted4TransferProd, matMul]
      let L := crk4_rank1Weighted4LayerMat P1 P4 α β (Fin.last n)
      let T := pairFin t1 t4
      have hih : ∀ m : Fin (w1 * w4),
          crk4_rank1Weighted4TransferProd P1.dropLast P4.dropLast
              (fun j => α j.castSucc) (fun j => β j.castSucc) (pairFin s1 s4) m * L m T =
          cubeSum (fun x : Fin n → Bool => cubeSum (fun y : Fin n → Bool =>
            cubeSum (fun z : Fin n → Bool => cubeSum (fun w : Fin n → Bool =>
              (if P1.dropLast.runFrom s1 x = fstFin m ∧ P4.dropLast.runFrom s4 w = sndFin m then
                bsign (xor (xor (bitVecDot x y) (bitVecDot y z)) (bitVecDot z w)) *
                  finProd (fun j => α j.castSucc (y j)) * finProd (fun j => β j.castSucc (z j))
              else 0) * L m T)))) := by
        intro m
        have hm : m = pairFin (fstFin m) (sndFin m) := (pairFin_fstFin_sndFin m).symm
        conv => lhs; rw [hm]
        rw [crk4_rank1Weighted4TransferProd_entry P1.dropLast P4.dropLast, ← hm]
        rw [← cubeSum_mul_right]; congr 1; funext x
        rw [← cubeSum_mul_right]; congr 1; funext y
        rw [← cubeSum_mul_right]; congr 1; funext z
        rw [← cubeSum_mul_right]
      rw [finSum_congr hih, crk4_cubeSum4_finSum_comm]
      have hcol : ∀ (x y z w : Fin n → Bool),
          finSum (fun m : Fin (w1 * w4) =>
            (if P1.dropLast.runFrom s1 x = fstFin m ∧ P4.dropLast.runFrom s4 w = sndFin m then
              bsign (xor (xor (bitVecDot x y) (bitVecDot y z)) (bitVecDot z w)) *
                finProd (fun j => α j.castSucc (y j)) * finProd (fun j => β j.castSucc (z j))
            else 0) * L m T) =
          bsign (xor (xor (bitVecDot x y) (bitVecDot y z)) (bitVecDot z w)) *
            finProd (fun j => α j.castSucc (y j)) * finProd (fun j => β j.castSucc (z j)) *
            L (pairFin (P1.dropLast.runFrom s1 x) (P4.dropLast.runFrom s4 w)) T := by
        intro x y z w
        let m0 := pairFin (P1.dropLast.runFrom s1 x) (P4.dropLast.runFrom s4 w)
        rw [finSum_eq_single m0 (fun m hm => by
          have hne : ¬ (P1.dropLast.runFrom s1 x = fstFin m ∧ P4.dropLast.runFrom s4 w = sndFin m) := by
            rintro ⟨h1, h4⟩; apply hm; dsimp only [m0]; rw [h1, h4, pairFin_fstFin_sndFin]
          rw [ite_eq_right hne, Int.zero_mul])]
        dsimp only [m0]; simp only [fstFin_pairFin, sndFin_pairFin, and_self, ↓reduceIte]
      simp only [hcol]
      have hcube_step : ∀ (G : (Fin (n + 1) → Bool) → (Fin (n + 1) → Bool) →
            (Fin (n + 1) → Bool) → (Fin (n + 1) → Bool) → Int),
          cubeSum (fun x => cubeSum (fun y => cubeSum (fun z => cubeSum (fun w => G x y z w)))) =
          cubeSum (fun x : Fin n → Bool => cubeSum (fun y : Fin n → Bool =>
            cubeSum (fun z : Fin n → Bool => cubeSum (fun w : Fin n → Bool =>
              crk4_boolSum (fun a => crk4_boolSum (fun b => crk4_boolSum (fun d => crk4_boolSum (fun e =>
                G (bsnoc x a) (bsnoc y b) (bsnoc z d) (bsnoc w e))))))))) := by
        intro G; simp only [cubeSum, crk4_boolSum, ← cubeSum_add]
      rw [hcube_step]
      congr 1; funext x; congr 1; funext y; congr 1; funext z; congr 1; funext w
      dsimp only [L, T, crk4_rank1Weighted4LayerMat]
      rw [crk4_boolSum_mul_left]; apply crk4_boolSum_congr; intro a
      rw [crk4_boolSum_mul_left]; apply crk4_boolSum_congr; intro b
      rw [crk4_boolSum_mul_left]; apply crk4_boolSum_congr; intro d
      rw [crk4_boolSum_mul_left]; apply crk4_boolSum_congr; intro e
      simp only [robpMatKron_pairFin, ROBP.transMat]
      rw [P1.runFrom_bsnoc, P4.runFrom_bsnoc,
          crk4_bitVecDot_bsnoc, crk4_bitVecDot_bsnoc, crk4_bitVecDot_bsnoc]
      have hfp : ∀ (wt : Fin (n + 1) → Bool → Int) (u : Fin n → Bool) (bit : Bool),
          finProd (fun i : Fin (n + 1) => wt i (bsnoc u bit i)) =
            finProd (fun j : Fin n => wt j.castSucc (u j)) * wt (Fin.last n) bit := by
        intro wt u bit; simp only [finProd, bsnoc_last]
        congr 1; congr 1; funext j; rw [bsnoc_castSucc]
      rw [hfp α y b, hfp β z d]
      by_cases h1 : P1.step (Fin.last n) a (P1.dropLast.runFrom s1 x) = t1 <;>
        by_cases h4 : P4.step (Fin.last n) e (P4.dropLast.runFrom s4 w) = t4
      · simp only [h1, h4, and_self, ↓reduceIte, Int.mul_one]
        rw [bsign_xor, bsign_xor, bsign_xor, bsign_xor, bsign_xor, bsign_xor, bsign_xor, bsign_xor, bsign_xor]
        poly_ring_r
      · simp only [h1, h4, and_false, ↓reduceIte, Int.mul_zero]
      · simp only [h1, h4, false_and, ↓reduceIte, Int.zero_mul, Int.mul_zero]
      · simp only [h1, h4, and_false, ↓reduceIte, Int.mul_zero]

/-- **Same-Outer Inner Width-2 Exact `GapL` Collapse (`crk4_width2_inner_same_outer_exact_collapse`)**:
    when the two outer ROBPs `P1 : ROBP n w1`, `P4 : ROBP n w4` share ANY wire bijection `(σ, σ_inv)`
    (e.g. `f1 = f4 = b_m`), and the two inner ROBPs `P2, P3 : ROBP n 2` have width `2` under
    COMPLETELY ARBITRARY independent wire bijections `π2, π3`, `robpk_fourForrSum` collapses
    identically to a sum of `(n + 1)^2` deterministic `(w1 * w4)`-state weighted transfer products
    (`∈ GapL ⊆ P` for constant `w1, w4`), sharply contrasting with inner width `3` (`#P`-hard). -/
theorem crk4_width2_inner_same_outer_exact_collapse {n w1 w4 : Nat}
    (P1 : ROBP n w1) (P4 : ROBP n w4)
    (P2 P3 : ROBP n 2)
    (σ σ_inv π2 π2_inv π3 π3_inv : Fin n → Fin n)
    (hσL : ∀ i, σ_inv (σ i) = i) (hσR : ∀ i, σ (σ_inv i) = i)
    (h2L : ∀ i, π2_inv (π2 i) = i) (h2R : ∀ i, π2 (π2_inv i) = i)
    (h3L : ∀ i, π3_inv (π3 i) = i) (h3R : ∀ i, π3 (π3_inv i) = i) :
    robpk_fourForrSum (robpk_permEval P1 σ) (robpk_permEval P2 π2)
                      (robpk_permEval P3 π3) (robpk_permEval P4 σ) =
      finSum (fun k2 : Fin (n + 1) => finSum (fun k3 : Fin (n + 1) =>
        (crk4_width2SignCoeff P2 k2 * crk4_width2SignCoeff P3 k3) *
        finSum (fun c : Fin (w1 * w4) =>
          crk4_rank1Weighted4TransferProd P1 P4
            (fun i b => crk4_width2SignFactor P2 k2 (π2_inv (σ i)) b)
            (fun i b => crk4_width2SignFactor P3 k3 (π3_inv (σ i)) b)
            (pairFin P1.start P4.start) c *
          bsign (xor (P1.accept (fstFin c)) (P4.accept (sndFin c)))))) := by
  let ρ2 : Fin n → Fin n := fun j => σ_inv (π2 j)
  let ρ2_inv : Fin n → Fin n := fun i => π2_inv (σ i)
  let ρ3 : Fin n → Fin n := fun j => σ_inv (π3 j)
  let ρ3_inv : Fin n → Fin n := fun i => π3_inv (σ i)
  have hρ2L : ∀ j, ρ2_inv (ρ2 j) = j := fun j => by dsimp [ρ2, ρ2_inv]; rw [hσR, h2L]
  have hρ2R : ∀ i, ρ2 (ρ2_inv i) = i := fun i => by dsimp [ρ2, ρ2_inv]; rw [h2R, hσL]
  have hρ3L : ∀ j, ρ3_inv (ρ3 j) = j := fun j => by dsimp [ρ3, ρ3_inv]; rw [hσR, h3L]
  have hρ3R : ∀ i, ρ3 (ρ3_inv i) = i := fun i => by dsimp [ρ3, ρ3_inv]; rw [h3R, hσL]
  -- Change coordinates into σ's native order
  have hperm : robpk_fourForrSum (robpk_permEval P1 σ) (robpk_permEval P2 π2)
                                 (robpk_permEval P3 π3) (robpk_permEval P4 σ) =
      robpk_fourForrSum P1.eval (robpk_permEval P2 ρ2) (robpk_permEval P3 ρ3) P4.eval := by
    unfold robpk_fourForrSum robpk_permEval
    let act : (Fin n → Bool) → (Fin n → Bool) := fun x i => x (σ i)
    let inv : (Fin n → Bool) → (Fin n → Bool) := fun x i => x (σ_inv i)
    have hactL : ∀ x, inv (act x) = x := fun x => funext fun i => by dsimp [act, inv]; rw [hσR i]
    have hactR : ∀ x, act (inv x) = x := fun x => funext fun i => by dsimp [act, inv]; rw [hσL i]
    rw [← cubeSum_bijection inv act hactR hactL]; congr 1; funext x
    rw [← cubeSum_bijection inv act hactR hactL]; congr 1; funext y
    rw [← cubeSum_bijection inv act hactR hactL]; congr 1; funext z
    rw [← cubeSum_bijection inv act hactR hactL]; congr 1; funext w
    have hx : (fun t => inv x (σ t)) = x := hactR x
    have hy : (fun t => inv y (σ t)) = y := hactR y
    have hz : (fun t => inv z (σ t)) = z := hactR z
    have hw : (fun t => inv w (σ t)) = w := hactR w
    have hd1 : bitVecDot (inv x) (inv y) = bitVecDot x y := by
      have h := bitVecDot_perm σ σ_inv hσL hσR (inv x) (inv y); rw [hx, hy] at h; exact h.symm
    have hd2 : bitVecDot (inv y) (inv z) = bitVecDot y z := by
      have h := bitVecDot_perm σ σ_inv hσL hσR (inv y) (inv z); rw [hy, hz] at h; exact h.symm
    have hd3 : bitVecDot (inv z) (inv w) = bitVecDot z w := by
      have h := bitVecDot_perm σ σ_inv hσL hσR (inv z) (inv w); rw [hz, hw] at h; exact h.symm
    have hy2 : (fun t => inv y (π2 t)) = (fun t => y (ρ2 t)) := rfl
    have hz3 : (fun t => inv z (π3 t)) = (fun t => z (ρ3 t)) := rfl
    rw [hx, hw, hd1, hd2, hd3, hy2, hz3]
  rw [hperm]
  -- Evaluate each weighted transfer contraction explicitly
  have hsingle : ∀ (α β : Fin n → Bool → Int),
      finSum (fun c : Fin (w1 * w4) =>
        crk4_rank1Weighted4TransferProd P1 P4 α β (pairFin P1.start P4.start) c *
          bsign (xor (P1.accept (fstFin c)) (P4.accept (sndFin c)))) =
      cubeSum (fun x : Fin n → Bool => cubeSum (fun y : Fin n → Bool =>
        cubeSum (fun z : Fin n → Bool => cubeSum (fun w : Fin n → Bool =>
          bsign (xor (xor (xor (xor (P1.eval x) (bitVecDot x y)) (bitVecDot y z)) (bitVecDot z w)) (P4.eval w)) *
            finProd (fun i => α i (y i)) * finProd (fun i => β i (z i)))))) := by
    intro α β
    have ht : ∀ c : Fin (w1 * w4),
        crk4_rank1Weighted4TransferProd P1 P4 α β (pairFin P1.start P4.start) c *
          bsign (xor (P1.accept (fstFin c)) (P4.accept (sndFin c))) =
        cubeSum (fun x : Fin n → Bool => cubeSum (fun y : Fin n → Bool =>
          cubeSum (fun z : Fin n → Bool => cubeSum (fun w : Fin n → Bool =>
            if P1.run x = fstFin c ∧ P4.run w = sndFin c then
              bsign (xor (xor (xor (xor (P1.eval x) (bitVecDot x y)) (bitVecDot y z)) (bitVecDot z w)) (P4.eval w)) *
                finProd (fun i => α i (y i)) * finProd (fun i => β i (z i))
            else 0)))) := by
      intro c
      have hc : c = pairFin (fstFin c) (sndFin c) := (pairFin_fstFin_sndFin c).symm
      conv => lhs; rw [hc]
      rw [crk4_rank1Weighted4TransferProd_entry P1 P4 α β, ← hc]
      rw [← cubeSum_mul_right]; congr 1; funext x
      rw [← cubeSum_mul_right]; congr 1; funext y
      rw [← cubeSum_mul_right]; congr 1; funext z
      rw [← cubeSum_mul_right]; congr 1; funext w
      by_cases h : P1.run x = fstFin c ∧ P4.run w = sndFin c
      · rcases h with ⟨h1, h4⟩
        simp only [ROBP.run] at h1 h4
        simp only [h1, h4, and_self, ↓reduceIte, ROBP.eval, ROBP.run]
        rw [bsign_xor, bsign_xor, bsign_xor, bsign_xor, bsign_xor, bsign_xor, bsign_xor]
        poly_ring_r
      · have h' : ¬ (P1.runFrom P1.start x = fstFin c ∧ P4.runFrom P4.start w = sndFin c) := h
        rw [ite_eq_right h, ite_eq_right h', Int.zero_mul]
    simp only [ht]
    rw [crk4_cubeSum4_finSum_comm]
    congr 1; funext x; congr 1; funext y; congr 1; funext z; congr 1; funext w
    let c0 := pairFin (P1.run x) (P4.run w)
    rw [finSum_eq_single c0 (fun c hc => by
      have hne : ¬ (P1.run x = fstFin c ∧ P4.run w = sndFin c) := by
        rintro ⟨h1, h4⟩; apply hc; dsimp only [c0]; rw [h1, h4, pairFin_fstFin_sndFin]
      rw [ite_eq_right hne])]
    dsimp only [c0]; simp only [fstFin_pairFin, sndFin_pairFin, and_self, ↓reduceIte]
  simp only [hsingle]
  have hmul : ∀ (k2 k3 : Fin (n + 1)),
      (crk4_width2SignCoeff P2 k2 * crk4_width2SignCoeff P3 k3) *
      cubeSum (fun x : Fin n → Bool => cubeSum (fun y : Fin n → Bool =>
        cubeSum (fun z : Fin n → Bool => cubeSum (fun w : Fin n → Bool =>
          bsign (xor (xor (xor (xor (P1.eval x) (bitVecDot x y)) (bitVecDot y z)) (bitVecDot z w)) (P4.eval w)) *
            finProd (fun i => crk4_width2SignFactor P2 k2 (ρ2_inv i) (y i)) *
            finProd (fun i => crk4_width2SignFactor P3 k3 (ρ3_inv i) (z i)))))) =
      cubeSum (fun x : Fin n → Bool => cubeSum (fun y : Fin n → Bool =>
        cubeSum (fun z : Fin n → Bool => cubeSum (fun w : Fin n → Bool =>
          bsign (xor (xor (xor (xor (P1.eval x) (bitVecDot x y)) (bitVecDot y z)) (bitVecDot z w)) (P4.eval w)) *
            (crk4_width2SignCoeff P2 k2 * finProd (fun j => crk4_width2SignFactor P2 k2 j (y (ρ2 j)))) *
            (crk4_width2SignCoeff P3 k3 * finProd (fun j => crk4_width2SignFactor P3 k3 j (z (ρ3 j)))))))) := by
    intro k2 k3
    rw [← cubeSum_mul_left]; congr 1; funext x
    rw [← cubeSum_mul_left]; congr 1; funext y
    rw [← cubeSum_mul_left]; congr 1; funext z
    rw [← cubeSum_mul_left]; congr 1; funext w
    have hp2 : finProd (fun i : Fin n => crk4_width2SignFactor P2 k2 (ρ2_inv i) (y i)) =
        finProd (fun j : Fin n => crk4_width2SignFactor P2 k2 j (y (ρ2 j))) := by
      have h := crk4_finProd_bijection ρ2 ρ2_inv hρ2L hρ2R
        (fun i => crk4_width2SignFactor P2 k2 (ρ2_inv i) (y i))
      have hrew : (fun j : Fin n => crk4_width2SignFactor P2 k2 (ρ2_inv (ρ2 j)) (y (ρ2 j))) =
          (fun j => crk4_width2SignFactor P2 k2 j (y (ρ2 j))) :=
        funext fun j => by rw [hρ2L j]
      rw [hrew] at h; exact h.symm
    have hp3 : finProd (fun i : Fin n => crk4_width2SignFactor P3 k3 (ρ3_inv i) (z i)) =
        finProd (fun j : Fin n => crk4_width2SignFactor P3 k3 j (z (ρ3 j))) := by
      have h := crk4_finProd_bijection ρ3 ρ3_inv hρ3L hρ3R
        (fun i => crk4_width2SignFactor P3 k3 (ρ3_inv i) (z i))
      have hrew : (fun j : Fin n => crk4_width2SignFactor P3 k3 (ρ3_inv (ρ3 j)) (z (ρ3 j))) =
          (fun j => crk4_width2SignFactor P3 k3 j (z (ρ3 j))) :=
        funext fun j => by rw [hρ3L j]
      rw [hrew] at h; exact h.symm
    rw [hp2, hp3]; poly_ring_r
  change _ = finSum (fun k2 => finSum (fun k3 =>
    (crk4_width2SignCoeff P2 k2 * crk4_width2SignCoeff P3 k3) *
      cubeSum (fun x => cubeSum (fun y => cubeSum (fun z => cubeSum (fun w =>
        bsign (xor (xor (xor (xor (P1.eval x) (bitVecDot x y)) (bitVecDot y z)) (bitVecDot z w)) (P4.eval w)) *
          finProd (fun i => crk4_width2SignFactor P2 k2 (ρ2_inv i) (y i)) *
          finProd (fun i => crk4_width2SignFactor P3 k3 (ρ3_inv i) (z i))))))))
  simp only [hmul]
  have hcomm3 : ∀ k2 : Fin (n + 1),
      finSum (fun k3 : Fin (n + 1) =>
        cubeSum (fun x : Fin n → Bool => cubeSum (fun y : Fin n → Bool =>
          cubeSum (fun z : Fin n → Bool => cubeSum (fun w : Fin n → Bool =>
            bsign (xor (xor (xor (xor (P1.eval x) (bitVecDot x y)) (bitVecDot y z)) (bitVecDot z w)) (P4.eval w)) *
              (crk4_width2SignCoeff P2 k2 * finProd (fun j => crk4_width2SignFactor P2 k2 j (y (ρ2 j)))) *
              (crk4_width2SignCoeff P3 k3 * finProd (fun j => crk4_width2SignFactor P3 k3 j (z (ρ3 j))))))))) =
      cubeSum (fun x : Fin n → Bool => cubeSum (fun y : Fin n → Bool =>
        cubeSum (fun z : Fin n → Bool => cubeSum (fun w : Fin n → Bool =>
          finSum (fun k3 : Fin (n + 1) =>
            bsign (xor (xor (xor (xor (P1.eval x) (bitVecDot x y)) (bitVecDot y z)) (bitVecDot z w)) (P4.eval w)) *
              (crk4_width2SignCoeff P2 k2 * finProd (fun j => crk4_width2SignFactor P2 k2 j (y (ρ2 j)))) *
              (crk4_width2SignCoeff P3 k3 * finProd (fun j => crk4_width2SignFactor P3 k3 j (z (ρ3 j))))))))) :=
    fun k2 => crk4_cubeSum4_finSum_comm _
  simp only [hcomm3]
  rw [crk4_cubeSum4_finSum_comm]
  unfold robpk_fourForrSum robpk_permEval
  congr 1; funext x; congr 1; funext y; congr 1; funext z; congr 1; funext w
  have hfact : finSum (fun k2 : Fin (n + 1) => finSum (fun k3 : Fin (n + 1) =>
      bsign (xor (xor (xor (xor (P1.eval x) (bitVecDot x y)) (bitVecDot y z)) (bitVecDot z w)) (P4.eval w)) *
        (crk4_width2SignCoeff P2 k2 * finProd (fun j => crk4_width2SignFactor P2 k2 j (y (ρ2 j)))) *
        (crk4_width2SignCoeff P3 k3 * finProd (fun j => crk4_width2SignFactor P3 k3 j (z (ρ3 j)))))) =
      bsign (xor (xor (xor (xor (P1.eval x) (bitVecDot x y)) (bitVecDot y z)) (bitVecDot z w)) (P4.eval w)) *
        bsign (P2.eval (fun j => y (ρ2 j))) * bsign (P3.eval (fun j => z (ρ3 j))) := by
    rw [crk4_width2_eval_rank1_decomp P2 (fun j => y (ρ2 j)),
        crk4_width2_eval_rank1_decomp P3 (fun j => z (ρ3 j))]
    rw [finSum_comm, ← finSum_mul_left]
    apply finSum_congr; intro k3
    rw [← finSum_mul_left, ← finSum_mul_right]
  rw [hfact, bsign_xor, bsign_xor, bsign_xor, bsign_xor, bsign_xor, bsign_xor,
      bsign_xor, bsign_xor, bsign_xor, bsign_xor]
  poly_ring_r

-- ============================================================================
-- Section 4: Scale-1 Unitary IQP Embedding, Width-3 #SAT Cliff, & Crossed Wall
-- ============================================================================

/-- Extract even-indexed wires `j ↦ y (2*j)` from a `2 * m`-bit vector. -/
def crk4_evenBits {m : Nat} (y : Fin (2 * m) → Bool) : Fin m → Bool :=
  fun j => y ⟨2 * j.val, by omega⟩

/-- Extract odd-indexed wires `j ↦ y (2*j + 1)` from a `2 * m`-bit vector. -/
def crk4_oddBits {m : Nat} (y : Fin (2 * m) → Bool) : Fin m → Bool :=
  fun j => y ⟨2 * j.val + 1, by omega⟩

/-- Lift a permutation `τ : Fin m → Fin m` to pairs `(2*j, 2*j + 1)` on `Fin (2 * m)`. -/
def crk4_liftPairPerm {m : Nat} (τ : Fin m → Fin m) (i : Fin (2 * m)) : Fin (2 * m) :=
  if i.val % 2 = 0 then ⟨2 * (τ ⟨i.val / 2, by omega⟩).val, by omega⟩
  else ⟨2 * (τ ⟨i.val / 2, by omega⟩).val + 1, by omega⟩

theorem crk4_liftPairPerm_left_inv {m : Nat} (τ τ_inv : Fin m → Fin m)
    (hL : ∀ j, τ_inv (τ j) = j) (i : Fin (2 * m)) :
    crk4_liftPairPerm τ_inv (crk4_liftPairPerm τ i) = i := by
  unfold crk4_liftPairPerm
  by_cases hev : i.val % 2 = 0
  · simp only [hev, ↓reduceIte]
    have h2 : (2 * (τ ⟨i.val / 2, by omega⟩).val) % 2 = 0 := by omega
    simp only [h2, ↓reduceIte]
    have hdiv : (⟨(2 * (τ ⟨i.val / 2, by omega⟩).val) / 2, by omega⟩ : Fin m) = τ ⟨i.val / 2, by omega⟩ := by
      ext; dsimp only; omega
    ext; dsimp only; rw [hdiv, hL]; dsimp only; omega
  · simp only [hev, ↓reduceIte]
    have h2 : ¬ ((2 * (τ ⟨i.val / 2, by omega⟩).val + 1) % 2 = 0) := by omega
    simp only [h2, ↓reduceIte]
    have hdiv : (⟨(2 * (τ ⟨i.val / 2, by omega⟩).val + 1) / 2, by omega⟩ : Fin m) = τ ⟨i.val / 2, by omega⟩ := by
      ext; dsimp only; omega
    ext; dsimp only; rw [hdiv, hL]; dsimp only; omega

theorem crk4_liftPairPerm_right_inv {m : Nat} (τ τ_inv : Fin m → Fin m)
    (hR : ∀ j, τ (τ_inv j) = j) (i : Fin (2 * m)) :
    crk4_liftPairPerm τ (crk4_liftPairPerm τ_inv i) = i :=
  crk4_liftPairPerm_left_inv τ_inv τ hR i

/-- Width-preserving lift of `Q : ROBP m w` onto the even coordinates `2*j` of `Fin (2 * m)`. -/
def crk4_liftEvenROBP {m w : Nat} (Q : ROBP m w) : ROBP (2 * m) w where
  start := Q.start
  step i b s := if i.val % 2 = 0 then Q.step ⟨i.val / 2, by omega⟩ b s else s
  accept := Q.accept

/-- Width-preserving lift of `Q : ROBP m w` onto the odd coordinates `2*j + 1` of `Fin (2 * m)`. -/
def crk4_liftOddROBP {m w : Nat} (Q : ROBP m w) : ROBP (2 * m) w where
  start := Q.start
  step i b s := if i.val % 2 = 1 then Q.step ⟨i.val / 2, by omega⟩ b s else s
  accept := Q.accept

theorem crk4_liftEvenROBP_eval {m w : Nat} (Q : ROBP m w) (y : Fin (2 * m) → Bool) :
    (crk4_liftEvenROBP Q).eval y = Q.eval (crk4_evenBits y) := by
  have hrun : ∀ (k : Nat) (hk : k ≤ m),
      crk4_runPrefix (crk4_liftEvenROBP Q) y (2 * k) (by omega) =
        crk4_runPrefix Q (crk4_evenBits y) k hk := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
        intro hk
        have hstep2 : crk4_runPrefix (crk4_liftEvenROBP Q) y (2 * (k + 1)) (by omega) =
            (crk4_liftEvenROBP Q).step ⟨2 * k + 1, by omega⟩ (y ⟨2 * k + 1, by omega⟩)
              ((crk4_liftEvenROBP Q).step ⟨2 * k, by omega⟩ (y ⟨2 * k, by omega⟩)
                (crk4_runPrefix (crk4_liftEvenROBP Q) y (2 * k) (by omega))) := rfl
        rw [hstep2, ih (by omega)]
        unfold crk4_liftEvenROBP crk4_evenBits
        have hodd : ¬ ((2 * k + 1) % 2 = 0) := by omega
        have hev : (2 * k) % 2 = 0 := by omega
        simp only [hodd, hev, ↓reduceIte]
        have hdiv : (⟨(2 * k) / 2, by omega⟩ : Fin m) = ⟨k, by omega⟩ := by ext; dsimp only; omega
        rw [hdiv]; rfl
  unfold ROBP.eval
  rw [← crk4_runPrefix_eq_run (crk4_liftEvenROBP Q) y, hrun m (Nat.le_refl m),
      crk4_runPrefix_eq_run Q (crk4_evenBits y)]
  rfl

theorem crk4_liftOddROBP_eval {m w : Nat} (Q : ROBP m w) (z : Fin (2 * m) → Bool) :
    (crk4_liftOddROBP Q).eval z = Q.eval (crk4_oddBits z) := by
  have hrun : ∀ (k : Nat) (hk : k ≤ m),
      crk4_runPrefix (crk4_liftOddROBP Q) z (2 * k) (by omega) =
        crk4_runPrefix Q (crk4_oddBits z) k hk := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
        intro hk
        have hstep2 : crk4_runPrefix (crk4_liftOddROBP Q) z (2 * (k + 1)) (by omega) =
            (crk4_liftOddROBP Q).step ⟨2 * k + 1, by omega⟩ (z ⟨2 * k + 1, by omega⟩)
              ((crk4_liftOddROBP Q).step ⟨2 * k, by omega⟩ (z ⟨2 * k, by omega⟩)
                (crk4_runPrefix (crk4_liftOddROBP Q) z (2 * k) (by omega))) := rfl
        rw [hstep2, ih (by omega)]
        unfold crk4_liftOddROBP crk4_oddBits
        have hodd : (2 * k + 1) % 2 = 1 := by omega
        have hev : ¬ ((2 * k) % 2 = 1) := by omega
        simp only [hodd, hev, ↓reduceIte]
        have hdiv : (⟨(2 * k + 1) / 2, by omega⟩ : Fin m) = ⟨k, by omega⟩ := by ext; dsimp only; omega
        rw [hdiv]; rfl
  unfold ROBP.eval
  rw [← crk4_runPrefix_eq_run (crk4_liftOddROBP Q) z, hrun m (Nat.le_refl m),
      crk4_runPrefix_eq_run Q (crk4_oddBits z)]
  rfl

theorem crk4_permEval_liftEven {m w : Nat} (Q : ROBP m w) (τ : Fin m → Fin m) (y : Fin (2 * m) → Bool) :
    robpk_permEval (crk4_liftEvenROBP Q) (crk4_liftPairPerm τ) y =
      robpk_permEval Q τ (crk4_evenBits y) := by
  unfold robpk_permEval
  rw [crk4_liftEvenROBP_eval]
  congr 1; funext j
  unfold crk4_evenBits crk4_liftPairPerm
  have hev : (2 * j.val) % 2 = 0 := by omega
  simp only [hev, ↓reduceIte]
  have hdiv : (⟨(2 * j.val) / 2, by omega⟩ : Fin m) = j := by ext; dsimp only; omega
  congr 1; ext; dsimp only; rw [hdiv]

theorem crk4_permEval_liftOdd {m w : Nat} (Q : ROBP m w) (τ : Fin m → Fin m) (z : Fin (2 * m) → Bool) :
    robpk_permEval (crk4_liftOddROBP Q) (crk4_liftPairPerm τ) z =
      robpk_permEval Q τ (crk4_oddBits z) := by
  unfold robpk_permEval
  rw [crk4_liftOddROBP_eval]
  congr 1; funext j
  unfold crk4_oddBits crk4_liftPairPerm
  have hodd : ¬ ((2 * j.val + 1) % 2 = 0) := by omega
  simp only [hodd, ↓reduceIte]
  have hdiv : (⟨(2 * j.val + 1) / 2, by omega⟩ : Fin m) = j := by ext; dsimp only; omega
  congr 1; ext; dsimp only; rw [hdiv]

-- Exact 4-bit even-odd bent decoupling lemma and scale-1 unitary IQP embedding

private theorem crk4_even_odd_pair_kernel (u q : Bool) :
    crk4_boolSum (fun p => crk4_boolSum (fun v =>
      bsign (xor (xor (xor (u && p) (u && v)) (p && q)) (v && q)))) =
    if u = q then (4 : Int) else 0 := by
  unfold crk4_boolSum
  cases u <;> cases q <;> rfl

/-- Exact inductive `2`-Forrelation decoupling of even-supported `g2` and odd-supported `g3`
    through the bent matching `b_m`:
    `phaseSum (forrelationPhase (b_m ⊕ g2 ∘ even) (b_m ⊕ g3 ∘ odd)) = 2^{2m} * phaseSum (g2 ⊕ g3)`. -/
theorem crk4_even_odd_2forr_decoupling :
    (m : Nat) → (g2 g3 : (Fin m → Bool) → Bool) →
    phaseSum (forrelationPhase
      (fun y : Fin (2 * m) → Bool => xor (bentMatching m y) (g2 (crk4_evenBits y)))
      (fun z : Fin (2 * m) → Bool => xor (bentMatching m z) (g3 (crk4_oddBits z)))) =
    ((2 ^ (2 * m) : Nat) : Int) * phaseSum (fun u : Fin m → Bool => xor (g2 u) (g3 u))
  | 0, g2, g3 => by
      unfold phaseSum forrelationPhase
      rw [cubeSum_appendVec (fun y z =>
        bsign (xor (xor (xor (bentMatching 0 y) (g2 (crk4_evenBits y))) (bitVecDot y z))
                   (xor (bentMatching 0 z) (g3 (crk4_oddBits z)))))]
      simp only [cubeSum, Nat.mul_zero, Nat.pow_zero]
      change _ = (1 : Int) * _
      rw [Int.one_mul]
      have h0 : bentMatching 0 (fun k : Fin 0 => k.elim0) = false := rfl
      have hd : bitVecDot (fun k : Fin 0 => k.elim0) (fun k : Fin 0 => k.elim0) = false := rfl
      have he : crk4_evenBits (fun k : Fin 0 => k.elim0) = (fun k : Fin 0 => k.elim0) := funext (fun k => k.elim0)
      have ho : crk4_oddBits (fun k : Fin 0 => k.elim0) = (fun k : Fin 0 => k.elim0) := funext (fun k => k.elim0)
      rw [h0, hd, he, ho]; simp
  | m + 1, g2, g3 => by
      unfold phaseSum forrelationPhase
      rw [cubeSum_appendVec (fun y z =>
        bsign (xor (xor (xor (bentMatching (m + 1) y) (g2 (crk4_evenBits y))) (bitVecDot y z))
                   (xor (bentMatching (m + 1) z) (g3 (crk4_oddBits z)))))]
      -- Expand last two bits `(u, p)` of `y` and `(v, q)` of `z`
      have hstep : ∀ (F : (Fin (2 * (m + 1)) → Bool) → (Fin (2 * (m + 1)) → Bool) → Int),
          cubeSum (fun y => cubeSum (fun z => F y z)) =
          crk4_boolSum (fun u => crk4_boolSum (fun q =>
            cubeSum (fun y0 : Fin (2 * m) → Bool => cubeSum (fun z0 : Fin (2 * m) → Bool =>
              crk4_boolSum (fun p => crk4_boolSum (fun v =>
                F (bsnoc (bsnoc y0 u) p) (bsnoc (bsnoc z0 v) q))))))) := by
        intro F
        have hexp : ∀ (G : (Fin (2 * (m + 1)) → Bool) → Int),
            cubeSum G = crk4_boolSum (fun a => crk4_boolSum (fun b =>
              cubeSum (fun x0 : Fin (2 * m) → Bool => G (bsnoc (bsnoc x0 a) b)))) := by
          intro G
          change cubeSum (fun y1 : Fin (2 * m + 1) → Bool => G (bsnoc y1 false)) +
                 cubeSum (fun y1 : Fin (2 * m + 1) → Bool => G (bsnoc y1 true)) = _
          simp only [cubeSum, crk4_boolSum]
          poly_ring_r
        rw [hexp]
        have hin : ∀ (a b : Bool),
            cubeSum (fun x0 : Fin (2 * m) → Bool => cubeSum (fun z => F (bsnoc (bsnoc x0 a) b) z)) =
            crk4_boolSum (fun v => crk4_boolSum (fun q =>
              cubeSum (fun x0 : Fin (2 * m) → Bool => cubeSum (fun z0 : Fin (2 * m) → Bool =>
                F (bsnoc (bsnoc x0 a) b) (bsnoc (bsnoc z0 v) q))))) := by
          intro a b
          simp only [hexp (fun z => F (bsnoc (bsnoc _ a) b) z), crk4_boolSum, cubeSum_add]
        simp only [hin, crk4_boolSum, cubeSum_add]
        poly_ring_r
      rw [hstep]
      have hpt : ∀ (u q : Bool) (y0 z0 : Fin (2 * m) → Bool),
          crk4_boolSum (fun p => crk4_boolSum (fun v =>
            bsign (xor (xor (xor (bentMatching (m + 1) (bsnoc (bsnoc y0 u) p))
                                 (g2 (crk4_evenBits (bsnoc (bsnoc y0 u) p))))
                            (bitVecDot (bsnoc (bsnoc y0 u) p) (bsnoc (bsnoc z0 v) q)))
                       (xor (bentMatching (m + 1) (bsnoc (bsnoc z0 v) q))
                            (g3 (crk4_oddBits (bsnoc (bsnoc z0 v) q))))))) =
          (if u = q then (4 : Int) else 0) *
            bsign (xor (xor (xor (bentMatching m y0) (g2 (bsnoc (crk4_evenBits y0) u)))
                            (bitVecDot y0 z0))
                       (xor (bentMatching m z0) (g3 (bsnoc (crk4_oddBits z0) q)))) := by
        intro u q y0 z0
        have heven : ∀ p : Bool, crk4_evenBits (bsnoc (bsnoc y0 u) p) = bsnoc (crk4_evenBits y0) u := by
          intro p; funext j; unfold crk4_evenBits bsnoc
          refine Fin.lastCases ?_ (fun i => ?_) j
          · have h1 : (2 * (Fin.last m).val) < 2 * m + 1 := by simp [Fin.val_last]
            have h2 : ¬ ((2 * (Fin.last m).val) < 2 * m) := by simp [Fin.val_last]
            have h3 : ¬ ((Fin.last m).val < m) := by simp [Fin.val_last]
            simp only [h1, h2, h3, ↓reduceDIte]
          · have h1 : (2 * i.castSucc.val) < 2 * m + 1 := by have := i.isLt; simp only [Fin.val_castSucc]; omega
            have h2 : (2 * i.castSucc.val) < 2 * m := by have := i.isLt; simp only [Fin.val_castSucc]; omega
            have h3 : i.castSucc.val < m := i.isLt
            simp only [h1, h2, h3, ↓reduceDIte]
        have hodd : ∀ v : Bool, crk4_oddBits (bsnoc (bsnoc z0 v) q) = bsnoc (crk4_oddBits z0) q := by
          intro v; funext j; unfold crk4_oddBits bsnoc
          refine Fin.lastCases ?_ (fun i => ?_) j
          · have h1 : ¬ ((2 * (Fin.last m).val + 1) < 2 * m + 1) := by simp [Fin.val_last]
            have h3 : ¬ ((Fin.last m).val < m) := by simp [Fin.val_last]
            simp only [h1, h3, ↓reduceDIte]
          · have h1 : (2 * i.castSucc.val + 1) < 2 * m + 1 := by have := i.isLt; simp only [Fin.val_castSucc]; omega
            have h2 : (2 * i.castSucc.val + 1) < 2 * m := by have := i.isLt; simp only [Fin.val_castSucc]; omega
            have h3 : i.castSucc.val < m := i.isLt
            simp only [h1, h2, h3, ↓reduceDIte]
        have hbent : ∀ (x0 : Fin (2 * m) → Bool) (a b : Bool),
            bentMatching (m + 1) (bsnoc (bsnoc x0 a) b) = xor (bentMatching m x0) (a && b) := by
          intro x0 a b
          change xor (bentMatching m (fun j : Fin (2 * m) => bsnoc (bsnoc x0 a) b ⟨j.val, by omega⟩))
                     (bsnoc (bsnoc x0 a) b ⟨2 * m, by omega⟩ && bsnoc (bsnoc x0 a) b ⟨2 * m + 1, by omega⟩) = _
          have hpre : (fun j : Fin (2 * m) => bsnoc (bsnoc x0 a) b ⟨j.val, by omega⟩) = x0 := by
            funext j; unfold bsnoc; have hj := j.isLt
            have h1 : j.val < 2 * m + 1 := by omega
            simp [h1, hj]
          have ha : bsnoc (bsnoc x0 a) b ⟨2 * m, by omega⟩ = a := by unfold bsnoc; simp
          have hb : bsnoc (bsnoc x0 a) b ⟨2 * m + 1, by omega⟩ = b := by unfold bsnoc; simp
          rw [hpre, ha, hb]
        rw [← crk4_even_odd_pair_kernel u q, Int.mul_comm, crk4_boolSum_mul_left]
        apply crk4_boolSum_congr; intro p
        rw [crk4_boolSum_mul_left]
        apply crk4_boolSum_congr; intro v
        rw [hbent y0 u p, hbent z0 v q, heven p, hodd v,
            crk4_bitVecDot_bsnoc, crk4_bitVecDot_bsnoc]
        simp only [bsign_xor]
        poly_ring_r
      simp only [hpt]
      have hcoll : ∀ u q : Bool,
          cubeSum (fun y0 : Fin (2 * m) → Bool => cubeSum (fun z0 : Fin (2 * m) → Bool =>
            (if u = q then (4 : Int) else 0) *
              bsign (xor (xor (xor (bentMatching m y0) (g2 (bsnoc (crk4_evenBits y0) u)))
                              (bitVecDot y0 z0))
                         (xor (bentMatching m z0) (g3 (bsnoc (crk4_oddBits z0) q)))))) =
          (if u = q then (4 : Int) else 0) *
            (((2 ^ (2 * m) : Nat) : Int) *
              cubeSum (fun u0 : Fin m → Bool => bsign (xor (g2 (bsnoc u0 u)) (g3 (bsnoc u0 q))))) := by
        intro u q
        simp only [cubeSum_mul_left]
        congr 1
        have hih := crk4_even_odd_2forr_decoupling m (fun u0 => g2 (bsnoc u0 u)) (fun u0 => g3 (bsnoc u0 q))
        unfold phaseSum forrelationPhase at hih
        rw [cubeSum_appendVec (fun y z =>
          bsign (xor (xor (xor (bentMatching m y) (g2 (bsnoc (crk4_evenBits y) u))) (bitVecDot y z))
                     (xor (bentMatching m z) (g3 (bsnoc (crk4_oddBits z) q)))))] at hih
        exact hih
      simp only [hcoll]
      unfold crk4_boolSum
      simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, Int.zero_mul, Int.add_zero, Int.zero_add]
      have hpow : ((2 ^ (2 * (m + 1)) : Nat) : Int) = 4 * ((2 ^ (2 * m) : Nat) : Int) := by
        have h1 : 2 * (m + 1) = 2 * m + 2 := by omega
        rw [h1, Nat.pow_add, Int.natCast_mul]
        change ((2 ^ (2 * m) : Nat) : Int) * 4 = 4 * ((2 ^ (2 * m) : Nat) : Int)
        poly_ring_r
      simp only [cubeSum, hpow]
      poly_ring_r

/-- **Exact Scale-1 Unitary `IQP` Embedding inside `4`-Forrelation (`crk4_iqp_amplitude_eq_4forr_exact`)**:
    for ANY `m`, ANY two Boolean functions `g2, g3 : (Fin m → Bool) → Bool`, and ANY output
    string `a : Fin m → Bool`, lifting `g2 ⊕ ⟨a, ·⟩` to even wires and `g3` to odd wires
    between `f1 = f4 = bentMatchingROBP m` reproduces the exact scale-1 unitary `IQP` output
    amplitude `⟨a | H^{⊗ m} U_{g2 ⊕ g3} H^{⊗ m} | 0^m⟩ = 2^{-m} * W(g2 ⊕ g3, a)` identically. -/
theorem crk4_iqp_amplitude_eq_4forr_exact (m : Nat)
    (g2 g3 : (Fin m → Bool) → Bool) (a : Fin m → Bool) :
    let f2 : (Fin (2 * m) → Bool) → Bool := fun y => xor (g2 (crk4_evenBits y)) (bitVecDot a (crk4_evenBits y))
    let f3 : (Fin (2 * m) → Bool) → Bool := fun z => g3 (crk4_oddBits z)
    robpk_fourForrSum (bentMatchingROBP m).eval f2 f3 (bentMatchingROBP m).eval =
      ((2 ^ (4 * m) : Nat) : Int) * boolWalshInt (fun u => xor (g2 u) (g3 u)) a ∧
    robpk_fourForrAmplitude (bentMatchingROBP m).eval f2 f3 (bentMatchingROBP m).eval =
      npow halfQ m * intCast (boolWalshInt (fun u => xor (g2 u) (g3 u)) a) := by
  intro f2 f3
  have hred := robpk_4forr_bent_reduction m f2 f3
  have hdec := crk4_even_odd_2forr_decoupling m (fun u => xor (g2 u) (bitVecDot a u)) g3
  have hwalsh : phaseSum (fun u : Fin m → Bool => xor (xor (g2 u) (bitVecDot a u)) (g3 u)) =
      boolWalshInt (fun u => xor (g2 u) (g3 u)) a := by
    unfold phaseSum boolWalshInt
    congr 1; funext u; dsimp only
    rw [bitVecDot_comm a u]
    cases g2 u <;> cases g3 u <;> cases bitVecDot u a <;> rfl
  have hint : robpk_fourForrSum (bentMatchingROBP m).eval f2 f3 (bentMatchingROBP m).eval =
      ((2 ^ (4 * m) : Nat) : Int) * boolWalshInt (fun u => xor (g2 u) (g3 u)) a := by
    rw [hred.1, hdec, hwalsh, ← Int.mul_assoc, ← Int.natCast_mul, ← Nat.pow_add]
    congr 2; congr 1; omega
  refine ⟨hint, ?_⟩
  unfold robpk_fourForrAmplitude
  rw [hint, intCast_mul]
  have h5m : 5 * (2 * m) = (4 * m + 4 * m) + (m + m) := by omega
  rw [h5m, npow_add, npow_add, npow_add, invSqrt2Q_npow_sq, invSqrt2Q_npow_sq]
  calc (npow halfQ (4 * m) * npow halfQ m) *
        (intCast ((2 ^ (4 * m) : Nat) : Int) * intCast (boolWalshInt (fun u => xor (g2 u) (g3 u)) a))
      = (intCast ((2 ^ (4 * m) : Nat) : Int) * npow halfQ (4 * m)) *
        (npow halfQ m * intCast (boolWalshInt (fun u => xor (g2 u) (g3 u)) a)) := by poly_ring_r
    _ = npow halfQ m * intCast (boolWalshInt (fun u => xor (g2 u) (g3 u)) a) := by
        rw [crk4_two_pow_mul_halfQ_pow (4 * m), one_mul]

-- Width-4 disjoint CCZ (+ linear shift) ROBP and scale-1 bipartite degree-3 IQP theorem

/-- Disjoint layer of `r` 3-qubit `CCZ` gates on `3 * r` wires:
    `⨁_{j=0}^{r-1} (u_{3j} ∧ u_{3j+1} ∧ u_{3j+2})`. -/
def crk4_disjointCCZFn : (r : Nat) → (Fin (3 * r) → Bool) → Bool
  | 0, _ => false
  | r + 1, u =>
      xor (crk4_disjointCCZFn r (fun i => u ⟨i.val, by omega⟩))
          (u ⟨3 * r, by omega⟩ && u ⟨3 * r + 1, by omega⟩ && u ⟨3 * r + 2, by omega⟩)

private def crk4_cczStep (pos : Nat) (ai b : Bool) (s : Fin 4) : Fin 4 :=
  let par : Bool := decide (s.val / 2 = 1)
  let acc : Bool := decide (s.val % 2 = 1)
  if b = false then
    if par then ⟨2, by decide⟩ else ⟨0, by decide⟩
  else
    let par' : Bool := xor par ai
    if pos = 0 then (if par' then ⟨3, by decide⟩ else ⟨1, by decide⟩)
    else if pos = 1 then
      match par', acc with
      | false, false => ⟨0, by decide⟩
      | false, true => ⟨1, by decide⟩
      | true, false => ⟨2, by decide⟩
      | true, true => ⟨3, by decide⟩
    else
      if xor par' acc then ⟨2, by decide⟩ else ⟨0, by decide⟩

private def crk4_cczStateOf (par : Bool) : Fin 4 :=
  if par then ⟨2, by decide⟩ else ⟨0, by decide⟩

private theorem crk4_cczStep_triple (p0 a0 a1 a2 u0 u1 u2 : Bool) :
    crk4_cczStep 2 a2 u2 (crk4_cczStep 1 a1 u1 (crk4_cczStep 0 a0 u0 (crk4_cczStateOf p0))) =
      crk4_cczStateOf (xor (xor (xor (xor p0 (a0 && u0)) (a1 && u1)) (a2 && u2)) (u0 && u1 && u2)) := by
  have h0 : crk4_cczStep 0 a0 u0 (crk4_cczStateOf p0) =
      match xor p0 (a0 && u0), u0 with
      | false, false => ⟨0, by decide⟩
      | false, true => ⟨1, by decide⟩
      | true, false => ⟨2, by decide⟩
      | true, true => ⟨3, by decide⟩ := by
    cases p0 <;> cases a0 <;> cases u0 <;> rfl
  rw [h0]
  have h1 : ∀ (p1 acc1 : Bool),
      crk4_cczStep 1 a1 u1
        (match p1, acc1 with
         | false, false => ⟨0, by decide⟩
         | false, true => ⟨1, by decide⟩
         | true, false => ⟨2, by decide⟩
         | true, true => ⟨3, by decide⟩) =
      match xor p1 (a1 && u1), acc1 && u1 with
      | false, false => ⟨0, by decide⟩
      | false, true => ⟨1, by decide⟩
      | true, false => ⟨2, by decide⟩
      | true, true => ⟨3, by decide⟩ := by
    intro p1 acc1; cases p1 <;> cases acc1 <;> cases a1 <;> cases u1 <;> rfl
  rw [h1]
  have h2 : ∀ (p2 acc2 : Bool),
      crk4_cczStep 2 a2 u2
        (match p2, acc2 with
         | false, false => ⟨0, by decide⟩
         | false, true => ⟨1, by decide⟩
         | true, false => ⟨2, by decide⟩
         | true, true => ⟨3, by decide⟩) =
      crk4_cczStateOf (xor (xor p2 (a2 && u2)) (acc2 && u2)) := by
    intro p2 acc2; cases p2 <;> cases acc2 <;> cases a2 <;> cases u2 <;> rfl
  rw [h2]

/-- Explicit width-4 ROBP computing `crk4_disjointCCZFn r u ⊕ (a · u)` for any linear shift `a`. -/
def crk4_disjointCCZShiftedROBP4 (r : Nat) (a : Fin (3 * r) → Bool) : ROBP (3 * r) 4 where
  start := ⟨0, by decide⟩
  step i b s := crk4_cczStep (i.val % 3) (a i) b s
  accept s := decide (s.val / 2 = 1)

theorem crk4_disjointCCZShiftedROBP4_eval (r : Nat) (a u : Fin (3 * r) → Bool) :
    (crk4_disjointCCZShiftedROBP4 r a).eval u = xor (crk4_disjointCCZFn r u) (bitVecDot a u) := by
  have hrun : ∀ (k : Nat) (hk : k ≤ r),
      crk4_runPrefix (crk4_disjointCCZShiftedROBP4 r a) u (3 * k) (by omega) =
        crk4_cczStateOf (xor (crk4_disjointCCZFn k (fun i => u ⟨i.val, by omega⟩))
                             (bitVecDot (fun i : Fin (3 * k) => a ⟨i.val, by omega⟩)
                                        (fun i : Fin (3 * k) => u ⟨i.val, by omega⟩))) := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
        intro hk
        let Q := crk4_disjointCCZShiftedROBP4 r a
        have h3 : crk4_runPrefix Q u (3 * (k + 1)) (by omega) =
            Q.step ⟨3 * k + 2, by omega⟩ (u ⟨3 * k + 2, by omega⟩)
              (Q.step ⟨3 * k + 1, by omega⟩ (u ⟨3 * k + 1, by omega⟩)
                (Q.step ⟨3 * k, by omega⟩ (u ⟨3 * k, by omega⟩)
                  (crk4_runPrefix Q u (3 * k) (by omega)))) := rfl
        rw [h3, ih (by omega)]
        have hm0 : (3 * k) % 3 = 0 := by omega
        have hm1 : (3 * k + 1) % 3 = 1 := by omega
        have hm2 : (3 * k + 2) % 3 = 2 := by omega
        dsimp only [Q, crk4_disjointCCZShiftedROBP4]
        rw [hm0, hm1, hm2, crk4_cczStep_triple]
        congr 1
        have hdot3 : bitVecDot (fun i : Fin (3 * (k + 1)) => a ⟨i.val, by omega⟩)
                               (fun i : Fin (3 * (k + 1)) => u ⟨i.val, by omega⟩) =
            xor (xor (xor (bitVecDot (fun i : Fin (3 * k) => a ⟨i.val, by omega⟩)
                                     (fun i : Fin (3 * k) => u ⟨i.val, by omega⟩))
                          (a ⟨3 * k, by omega⟩ && u ⟨3 * k, by omega⟩))
                     (a ⟨3 * k + 1, by omega⟩ && u ⟨3 * k + 1, by omega⟩))
                (a ⟨3 * k + 2, by omega⟩ && u ⟨3 * k + 2, by omega⟩) := rfl
        have hccz : crk4_disjointCCZFn (k + 1) (fun i => u ⟨i.val, by omega⟩) =
            xor (crk4_disjointCCZFn k (fun i => u ⟨i.val, by omega⟩))
                (u ⟨3 * k, by omega⟩ && u ⟨3 * k + 1, by omega⟩ && u ⟨3 * k + 2, by omega⟩) := rfl
        rw [hdot3, hccz]
        generalize crk4_disjointCCZFn k (fun i => u ⟨i.val, by omega⟩) = c0
        generalize bitVecDot (fun i : Fin (3 * k) => a ⟨i.val, by omega⟩)
                             (fun i : Fin (3 * k) => u ⟨i.val, by omega⟩) = d0
        generalize (a ⟨3 * k, by omega⟩ && u ⟨3 * k, by omega⟩) = t0
        generalize (a ⟨3 * k + 1, by omega⟩ && u ⟨3 * k + 1, by omega⟩) = t1
        generalize (a ⟨3 * k + 2, by omega⟩ && u ⟨3 * k + 2, by omega⟩) = t2
        generalize (u ⟨3 * k, by omega⟩ && u ⟨3 * k + 1, by omega⟩ && u ⟨3 * k + 2, by omega⟩) = g
        cases c0 <;> cases d0 <;> cases t0 <;> cases t1 <;> cases t2 <;> cases g <;> rfl
  unfold ROBP.eval
  rw [← crk4_runPrefix_eq_run (crk4_disjointCCZShiftedROBP4 r a) u, hrun r (Nat.le_refl r)]
  have hu : (fun i : Fin (3 * r) => u ⟨i.val, by omega⟩) = u := rfl
  have ha : (fun i : Fin (3 * r) => a ⟨i.val, by omega⟩) = a := rfl
  rw [hu, ha]
  cases xor (crk4_disjointCCZFn r u) (bitVecDot a u) <;> rfl

/-- **Scale-1 Unitary Bipartite Degree-3 `IQP` Embedding at Width 4 (`crk4_bipartite_iqp_eq_width4_4forr`)**:
    for ANY `r`, ANY two wire bijections `(τ2, τ2_inv)` and `(τ3, τ3_inv)` on `Fin (3 * r)`, and
    ANY output string `a : Fin (3 * r) → Bool`, let `C2(u) = crk4_disjointCCZFn r (u ∘ τ2)` and
    `C3(u) = crk4_disjointCCZFn r (u ∘ τ3)`. Then the exact scale-1 unitary `IQP` output amplitude
    `⟨a | H^{⊗ 3r} U_{C2 ⊕ C3} H^{⊗ 3r} | 0^{3r}⟩ = 2^{-3r} * W(C2 ⊕ C3, a)` equals the exact
    `4`-Forrelation amplitude of four width-4 permuted ROBPs on `N = 6 * r` wires (no `RingCopy` needed). -/
theorem crk4_bipartite_iqp_eq_width4_4forr (r : Nat)
    (τ2 τ2_inv τ3 τ3_inv : Fin (3 * r) → Fin (3 * r))
    (h2L : ∀ j, τ2_inv (τ2 j) = j) (h2R : ∀ j, τ2 (τ2_inv j) = j)
    (_h3L : ∀ j, τ3_inv (τ3 j) = j) (_h3R : ∀ j, τ3 (τ3_inv j) = j)
    (a : Fin (3 * r) → Bool) :
    let P2 : ROBP (2 * (3 * r)) 4 := crk4_liftEvenROBP (crk4_disjointCCZShiftedROBP4 r (fun j => a (τ2 j)))
    let P3 : ROBP (2 * (3 * r)) 4 := crk4_liftOddROBP (crk4_disjointCCZShiftedROBP4 r (fun _ => false))
    let f2 := robpk_permEval P2 (crk4_liftPairPerm τ2)
    let f3 := robpk_permEval P3 (crk4_liftPairPerm τ3)
    let C2 : (Fin (3 * r) → Bool) → Bool := fun u => crk4_disjointCCZFn r (fun j => u (τ2 j))
    let C3 : (Fin (3 * r) → Bool) → Bool := fun u => crk4_disjointCCZFn r (fun j => u (τ3 j))
    robpk_fourForrAmplitude (bentMatchingROBP (3 * r)).eval f2 f3 (bentMatchingROBP (3 * r)).eval =
      npow halfQ (3 * r) * intCast (boolWalshInt (fun u => xor (C2 u) (C3 u)) a) := by
  intro P2 P3 f2 f3 C2 C3
  have hf2 : f2 = fun y => xor (C2 (crk4_evenBits y)) (bitVecDot a (crk4_evenBits y)) := by
    funext y
    dsimp only [f2, P2, C2]
    rw [crk4_permEval_liftEven]
    unfold robpk_permEval
    rw [crk4_disjointCCZShiftedROBP4_eval]
    congr 1
    exact bitVecDot_perm τ2 τ2_inv h2L h2R a (crk4_evenBits y)
  have hf3 : f3 = fun z => C3 (crk4_oddBits z) := by
    funext z
    dsimp only [f3, P3, C3]
    rw [crk4_permEval_liftOdd]
    unfold robpk_permEval
    rw [crk4_disjointCCZShiftedROBP4_eval]
    have h0 : bitVecDot (fun _ : Fin (3 * r) => false) (fun j => crk4_oddBits z (τ3 j)) = false := by
      rw [bitVecDot_comm]; exact bitVecDot_zero_right _
    rw [h0, Bool.xor_false]
  rw [hf2, hf3]
  exact (crk4_iqp_amplitude_eq_4forr_exact (3 * r) C2 C3 a).2

-- Width-3 Inner #SAT / #P Cliff: Read-Once CNF (width 3) x Copy Blocks (width 3)

/-- Explicit width-3 ROBP computing an arbitrary read-once CNF specified by clause-start
    markers `isClauseStart : Fin m → Bool` (coordinate `0` always starts the first clause)
    and literal polarities `neg : Fin m → Bool`.
    States: `0` = failed prior clause, `1` = current clause unsatisfied, `2` = current clause satisfied. -/
def crk4_readOnceCNFROBP3 {m : Nat} (isClauseStart neg : Fin m → Bool) : ROBP m 3 where
  start := ⟨2, by decide⟩
  step i b s :=
    let lit := xor (neg i) b
    if i.val = 0 || isClauseStart i then
      if s.val = 2 then (if lit then ⟨2, by decide⟩ else ⟨1, by decide⟩)
      else ⟨0, by decide⟩
    else
      if s.val = 0 then ⟨0, by decide⟩
      else if s.val = 1 then (if lit then ⟨2, by decide⟩ else ⟨1, by decide⟩)
      else ⟨2, by decide⟩
  accept s := decide (s.val = 2)

/-- Exact semantic characterization of `crk4_readOnceCNFROBP3`: accepts `u` iff every
    maximal clause interval `[a, b]` (starting at `a = 0` or `isClauseStart a = true`, with
    `isClauseStart = false` on `(a, b]`, ending at `b + 1 = m` or `isClauseStart (b + 1) = true`)
    contains at least one satisfied literal `xor (neg j) (u j) = true`. -/
theorem crk4_readOnceCNFROBP3_eval {m : Nat} (isClauseStart neg u : Fin m → Bool) :
    (crk4_readOnceCNFROBP3 isClauseStart neg).eval u = true ↔
      ∀ (a b : Fin m),
        (a.val = 0 ∨ isClauseStart a = true) →
        a.val ≤ b.val →
        (∀ t : Fin m, a.val < t.val → t.val ≤ b.val → isClauseStart t = false) →
        (b.val + 1 = m ∨ ∃ h : b.val + 1 < m, isClauseStart ⟨b.val + 1, h⟩ = true) →
        ∃ j : Fin m, a.val ≤ j.val ∧ j.val ≤ b.val ∧ xor (neg j) (u j) = true := by
  let Q := crk4_readOnceCNFROBP3 isClauseStart neg
  let isStart : Fin m → Prop := fun a => a.val = 0 ∨ isClauseStart a = true
  let noStartBetween : Nat → Nat → Prop := fun lo hi =>
    ∀ t : Fin m, lo < t.val → t.val ≤ hi → isClauseStart t = false
  let closedSat : Nat → Prop := fun k =>
    ∀ (a b : Fin m) (hbm : b.val + 1 < m), isStart a → a.val ≤ b.val → b.val + 1 < k →
      noStartBetween a.val b.val →
      isClauseStart ⟨b.val + 1, hbm⟩ = true →
      ∃ j : Fin m, a.val ≤ j.val ∧ j.val ≤ b.val ∧ xor (neg j) (u j) = true
  let tailSat : Nat → Prop := fun k =>
    ∀ (a : Fin m), isStart a → a.val < k →
      noStartBetween a.val (k - 1) →
      ∃ j : Fin m, a.val ≤ j.val ∧ j.val < k ∧ xor (neg j) (u j) = true
  have hinv : ∀ (k : Nat) (hk : k ≤ m),
      ((crk4_runPrefix Q u k hk).val ≠ 0 ↔ closedSat k) ∧
      ((crk4_runPrefix Q u k hk).val = 2 ↔ closedSat k ∧ tailSat k) := by
    intro k; induction k with
    | zero =>
        intro hk
        have h0 : crk4_runPrefix Q u 0 hk = ⟨2, by decide⟩ := rfl
        rw [h0]
        refine ⟨⟨fun _ a b _ _ _ hb => by omega, fun _ => by decide⟩,
                ⟨fun _ => ⟨fun a b _ _ _ hb => by omega, fun a _ ha => by omega⟩, fun _ => rfl⟩⟩
    | succ k ih =>
        intro hk
        obtain ⟨ih_ne0, ih_eq2⟩ := ih (by omega)
        let prev := crk4_runPrefix Q u k (by omega)
        let cur := crk4_runPrefix Q u (k + 1) hk
        change (cur.val ≠ 0 ↔ closedSat (k + 1)) ∧ (cur.val = 2 ↔ closedSat (k + 1) ∧ tailSat (k + 1))
        have hstep : cur = Q.step ⟨k, by omega⟩ (u ⟨k, by omega⟩) prev := rfl
        have hprev_lt : prev.val < 3 := prev.isLt
        by_cases hst : k = 0 ∨ isClauseStart ⟨k, by omega⟩ = true
        · have hcond : (decide (k = 0) || isClauseStart ⟨k, by omega⟩) = true := by
            rcases hst with rfl | hs
            · simp
            · simp [hs]
          have hclosed_succ : closedSat (k + 1) ↔ closedSat k ∧ tailSat k := by
            constructor
            · intro hcs
              refine ⟨fun a b hbm ha hab hb => hcs a b hbm ha hab (by omega), fun a ha hak hns => ?_⟩
              rcases hst with rfl | hsk
              · omega
              · have hsk' : isClauseStart ⟨(⟨k - 1, by omega⟩ : Fin m).val + 1, by dsimp only; omega⟩ = true := by
                  have heq : (⟨(⟨k - 1, by omega⟩ : Fin m).val + 1, by dsimp only; omega⟩ : Fin m) = ⟨k, by omega⟩ :=
                    Fin.ext (by dsimp only; omega)
                  rw [heq]; exact hsk
                obtain ⟨j, hj1, hj2, hjs⟩ := hcs a ⟨k - 1, by omega⟩ (by dsimp only; omega) ha
                  (by dsimp only; omega) (by dsimp only; omega) hns hsk'
                exact ⟨j, hj1, by dsimp only at hj2; omega, hjs⟩
            · rintro ⟨hck, htk⟩ a b hbm ha hab hb hns hbs
              by_cases hblt : b.val + 1 < k
              · exact hck a b hbm ha hab hblt hns hbs
              · have hbk : b.val = k - 1 := by omega
                have hns' : noStartBetween a.val (k - 1) := by rw [← hbk]; exact hns
                obtain ⟨j, hj1, hj2, hjs⟩ := htk a ha (by omega) hns'
                exact ⟨j, hj1, by omega, hjs⟩
          have htail_succ : tailSat (k + 1) ↔ xor (neg ⟨k, by omega⟩) (u ⟨k, by omega⟩) = true := by
            constructor
            · intro hts
              obtain ⟨j, hj1, hj2, hjs⟩ := hts ⟨k, by omega⟩ hst (by dsimp only; omega)
                (fun t ht1 ht2 => by dsimp only at ht1; omega)
              have hjk : j = ⟨k, by omega⟩ := Fin.ext (by dsimp only at hj1 ⊢; omega)
              rwa [← hjk]
            · intro hlit a ha hak hns
              by_cases hak_eq : a.val = k
              · exact ⟨⟨k, by omega⟩, by dsimp only; omega, by dsimp only; omega, hlit⟩
              · have hst_k : isClauseStart ⟨k, by omega⟩ = true := by
                  rcases hst with rfl | hsk
                  · omega
                  · exact hsk
                have hf := hns ⟨k, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
                rw [hst_k] at hf; cases hf
          have hcur_eq : cur = if prev.val = 2 then
              (if xor (neg ⟨k, by omega⟩) (u ⟨k, by omega⟩) then ⟨2, by decide⟩ else ⟨1, by decide⟩)
              else ⟨0, by decide⟩ := by
            rw [hstep]; dsimp only [Q, crk4_readOnceCNFROBP3]; simp [hcond]
          rw [hclosed_succ, htail_succ]
          by_cases hp2 : prev.val = 2
          · have hck_tk := ih_eq2.mp hp2
            cases hlit : xor (neg ⟨k, by omega⟩) (u ⟨k, by omega⟩)
            · have hc1 : cur = ⟨1, by decide⟩ := by rw [hcur_eq]; simp [hp2, hlit]
              rw [hc1]
              exact ⟨⟨fun _ => hck_tk, fun _ => by decide⟩,
                     ⟨fun h => (by cases h), fun h => (by cases h.2)⟩⟩
            · have hc2 : cur = ⟨2, by decide⟩ := by rw [hcur_eq]; simp [hp2, hlit]
              rw [hc2]
              exact ⟨⟨fun _ => hck_tk, fun _ => by decide⟩,
                     ⟨fun _ => ⟨hck_tk, rfl⟩, fun _ => rfl⟩⟩
          · have hc0 : cur = ⟨0, by decide⟩ := by rw [hcur_eq]; simp [hp2]
            rw [hc0]
            exact ⟨⟨fun h => absurd rfl h, fun h => absurd (ih_eq2.mpr h) hp2⟩,
                   ⟨fun h => (by cases h), fun h => absurd (ih_eq2.mpr h.1) hp2⟩⟩
        · have hk_pos : 0 < k := by omega
          have hsk_f : isClauseStart ⟨k, by omega⟩ = false := by
            cases h : isClauseStart ⟨k, by omega⟩
            · rfl
            · exfalso; exact hst (Or.inr h)
          have hcond : (decide (k = 0) || isClauseStart ⟨k, by omega⟩) = false := by
            have hkne : k ≠ 0 := by omega
            simp [hkne, hsk_f]
          have hclosed_succ : closedSat (k + 1) ↔ closedSat k := by
            constructor
            · intro hcs a b hbm ha hab hb; exact hcs a b hbm ha hab (by omega)
            · intro hck a b hbm ha hab hb hns hbs
              by_cases hblt : b.val + 1 < k
              · exact hck a b hbm ha hab hblt hns hbs
              · have heq : (⟨b.val + 1, hbm⟩ : Fin m) = ⟨k, by omega⟩ := Fin.ext (by dsimp only; omega)
                rw [heq, hsk_f] at hbs; cases hbs
          have htail_succ : tailSat (k + 1) ↔ tailSat k ∨ xor (neg ⟨k, by omega⟩) (u ⟨k, by omega⟩) = true := by
            constructor
            · intro hts
              by_cases hlit : xor (neg ⟨k, by omega⟩) (u ⟨k, by omega⟩) = true
              · exact Or.inr hlit
              · left; intro a ha hak hns
                have hns' : noStartBetween a.val k := by
                  intro t ht1 ht2
                  by_cases htk : t.val < k
                  · exact hns t ht1 (by omega)
                  · have heq : t = ⟨k, by omega⟩ := Fin.ext (by dsimp only; omega)
                    rw [heq]; exact hsk_f
                obtain ⟨j, hj1, hj2, hjs⟩ := hts a ha (by omega) hns'
                by_cases hjk : j.val < k
                · exact ⟨j, hj1, hjk, hjs⟩
                · have heq : j = ⟨k, by omega⟩ := Fin.ext (by dsimp only; omega)
                  rw [heq] at hjs; exact absurd hjs hlit
            · intro hor a ha hak hns
              have hak_lt : a.val < k := by
                by_cases heq : a.val = k
                · exfalso
                  have ha_eq : a = ⟨k, by omega⟩ := Fin.ext heq
                  rw [ha_eq] at ha
                  rcases ha with h0 | hs
                  · dsimp only at h0; omega
                  · rw [hsk_f] at hs; cases hs
                · omega
              rcases hor with htk | hlit
              · have hns' : noStartBetween a.val (k - 1) := fun t ht1 ht2 => hns t ht1 (by omega)
                obtain ⟨j, hj1, hj2, hjs⟩ := htk a ha hak_lt hns'
                exact ⟨j, hj1, by omega, hjs⟩
              · exact ⟨⟨k, by omega⟩, by dsimp only; omega, by dsimp only; omega, hlit⟩
          have hcur_eq : cur =
              if prev.val = 0 then ⟨0, by decide⟩
              else if prev.val = 1 then
                (if xor (neg ⟨k, by omega⟩) (u ⟨k, by omega⟩) then ⟨2, by decide⟩ else ⟨1, by decide⟩)
              else ⟨2, by decide⟩ := by
            rw [hstep]; dsimp only [Q, crk4_readOnceCNFROBP3]; simp [hcond]
          rw [hclosed_succ, htail_succ]
          by_cases hp0 : prev.val = 0
          · have hc0 : cur = ⟨0, by decide⟩ := by rw [hcur_eq]; simp [hp0]
            rw [hc0]
            exact ⟨⟨fun h => absurd rfl h, fun hck => absurd hp0 (ih_ne0.mpr hck)⟩,
                   ⟨fun h => (by cases h), fun h => absurd hp0 (ih_ne0.mpr h.1)⟩⟩
          · have hck := ih_ne0.mp hp0
            by_cases hp1 : prev.val = 1
            · have hntk : ¬ tailSat k := fun htk => by
                have hp2 := ih_eq2.mpr ⟨hck, htk⟩; omega
              cases hlit : xor (neg ⟨k, by omega⟩) (u ⟨k, by omega⟩)
              · have hc1 : cur = ⟨1, by decide⟩ := by rw [hcur_eq]; simp [hp1, hlit]
                rw [hc1]
                exact ⟨⟨fun _ => hck, fun _ => by decide⟩,
                       ⟨fun h => (by cases h),
                        fun h => Or.elim h.2 (fun htk => absurd htk hntk) (fun hl => by cases hl)⟩⟩
              · have hc2 : cur = ⟨2, by decide⟩ := by rw [hcur_eq]; simp [hp1, hlit]
                rw [hc2]
                exact ⟨⟨fun _ => hck, fun _ => by decide⟩,
                       ⟨fun _ => ⟨hck, Or.inr rfl⟩, fun _ => rfl⟩⟩
            · have hp2 : prev.val = 2 := by omega
              have htk := (ih_eq2.mp hp2).2
              have hc2 : cur = ⟨2, by decide⟩ := by rw [hcur_eq]; simp [hp0, hp1]
              rw [hc2]
              exact ⟨⟨fun _ => hck, fun _ => by decide⟩,
                     ⟨fun _ => ⟨hck, Or.inl htk⟩, fun _ => rfl⟩⟩
  unfold ROBP.eval
  rw [← crk4_runPrefix_eq_run Q u]
  have hacc : ∀ s : Fin 3, Q.accept s = true ↔ s.val = 2 := by
    intro s; dsimp only [Q, crk4_readOnceCNFROBP3]; simp
  rw [hacc, (hinv m (Nat.le_refl m)).2]
  constructor
  · rintro ⟨hcm, htm⟩ a b ha hab hns hbend
    rcases hbend with hlast | ⟨hlt, hbs⟩
    · have hbm : b.val = m - 1 := by omega
      have hns' : noStartBetween a.val (m - 1) := by rw [← hbm]; exact hns
      obtain ⟨j, hj1, hj2, hjs⟩ := htm a ha a.isLt hns'
      exact ⟨j, hj1, by omega, hjs⟩
    · exact hcm a b hlt ha hab hlt hns hbs
  · intro hall
    refine ⟨fun a b hbm ha hab hlt hns hbs => hall a b ha hab hns (Or.inr ⟨hbm, hbs⟩),
            fun a ha ham hns => ?_⟩
    obtain ⟨j, hj1, hj2, hjs⟩ := hall a ⟨m - 1, by omega⟩ ha (by dsimp only; omega) hns (Or.inl (by dsimp only; omega))
    exact ⟨j, hj1, by dsimp only at hj2; omega, hjs⟩

/-- Explicit width-3 ROBP computing the `COPY` conjunction of disjoint equality blocks marked
    by `isBlockStart : Fin m → Bool` (coordinate `0` always starts the first block).
    States: `0` = mismatch, `1` = alive seeing `false`, `2` = alive seeing `true`. -/
def crk4_copyBlocksROBP3 {m : Nat} (isBlockStart : Fin m → Bool) : ROBP m 3 where
  start := ⟨1, by decide⟩
  step i b s :=
    if s.val = 0 then ⟨0, by decide⟩
    else if i.val = 0 || isBlockStart i then (if b then ⟨2, by decide⟩ else ⟨1, by decide⟩)
    else if s.val = 1 then (if b then ⟨0, by decide⟩ else ⟨1, by decide⟩)
    else (if b then ⟨2, by decide⟩ else ⟨0, by decide⟩)
  accept s := decide (s.val ≠ 0)

/-- Exact characterization of `crk4_copyBlocksROBP3`: accepts `u` iff every non-start
    coordinate `i > 0` equals its immediate predecessor `u (i - 1)`. -/
theorem crk4_copyBlocksROBP3_eval {m : Nat} (isBlockStart : Fin m → Bool) (u : Fin m → Bool) :
    (crk4_copyBlocksROBP3 isBlockStart).eval u = true ↔
      ∀ (i : Fin m) (h0 : 0 < i.val), isBlockStart i = false → u i = u ⟨i.val - 1, by omega⟩ := by
  let Q := crk4_copyBlocksROBP3 isBlockStart
  have hinv : ∀ (k : Nat) (hk : k ≤ m),
      ((crk4_runPrefix Q u k hk).val ≠ 0 ↔
        ∀ (i : Fin m) (hi : i.val < k) (h0 : 0 < i.val),
          isBlockStart i = false → u i = u ⟨i.val - 1, by omega⟩) ∧
      (∀ (hkpos : 0 < k), (crk4_runPrefix Q u k hk).val ≠ 0 →
        crk4_runPrefix Q u k hk = if u ⟨k - 1, by omega⟩ then ⟨2, by decide⟩ else ⟨1, by decide⟩) := by
    intro k; induction k with
    | zero =>
        intro hk
        refine ⟨⟨fun _ i hi => by omega, fun _ => by simp [Q, crk4_runPrefix, crk4_copyBlocksROBP3]⟩,
                fun h0 => by omega⟩
    | succ k ih =>
        intro hk
        obtain ⟨ih_iff, ih_val⟩ := ih (by omega)
        let prev := crk4_runPrefix Q u k (by omega)
        let cur := crk4_runPrefix Q u (k + 1) hk
        have hstep : cur = Q.step ⟨k, by omega⟩ (u ⟨k, by omega⟩) prev := rfl
        have hcases :
            (cur.val ≠ 0 ↔
              ∀ (i : Fin m) (hi : i.val < k + 1) (h0 : 0 < i.val),
                isBlockStart i = false → u i = u ⟨i.val - 1, by omega⟩) ∧
            (cur.val ≠ 0 → cur = if u ⟨k, by omega⟩ then ⟨2, by decide⟩ else ⟨1, by decide⟩) := by
          by_cases hprev0 : prev.val = 0
          · have hcur0 : cur = ⟨0, by decide⟩ := by
              rw [hstep]; dsimp only [Q, crk4_copyBlocksROBP3]; simp [hprev0]
            refine ⟨⟨fun h => by rw [hcur0] at h; exact absurd rfl h, fun hall => by
              have hp : prev.val ≠ 0 := ih_iff.mpr (fun i hi => hall i (by omega))
              exact absurd hprev0 hp⟩, fun h => by rw [hcur0] at h; exact absurd rfl h⟩
          · have hall_prev := ih_iff.mp hprev0
            by_cases hstart : k = 0 ∨ isBlockStart ⟨k, by omega⟩ = true
            · have hcond : (decide (k = 0) || isBlockStart ⟨k, by omega⟩) = true := by
                rcases hstart with rfl | hs
                · simp
                · simp [hs]
              have hcur_eq : cur = if u ⟨k, by omega⟩ then ⟨2, by decide⟩ else ⟨1, by decide⟩ := by
                rw [hstep]; dsimp only [Q, crk4_copyBlocksROBP3]
                simp [hprev0, hcond]
              have hcur_ne : cur.val ≠ 0 := by
                rw [hcur_eq]; cases u ⟨k, by omega⟩ <;> decide
              refine ⟨⟨fun _ i hi h0 hbs => ?_, fun _ => hcur_ne⟩, fun _ => hcur_eq⟩
              by_cases hilt : i.val < k
              · exact hall_prev i hilt h0 hbs
              · have hik : i = ⟨k, by omega⟩ := Fin.ext (by dsimp only; omega)
                rw [hik] at h0 hbs
                rcases hstart with h0k | hs
                · omega
                · rw [hs] at hbs; cases hbs
            · have hk_pos : 0 < k := by omega
              have hbs_false : isBlockStart ⟨k, by omega⟩ = false := by
                cases h : isBlockStart ⟨k, by omega⟩
                · rfl
                · exfalso; exact hstart (Or.inr h)
              have hcond_f : (decide (k = 0) || isBlockStart ⟨k, by omega⟩) = false := by
                have hk_ne : k ≠ 0 := by omega
                simp [hk_ne, hbs_false]
              have hp_val : prev = if u ⟨k - 1, by omega⟩ then ⟨2, by decide⟩ else ⟨1, by decide⟩ :=
                ih_val hk_pos hprev0
              by_cases heq_bit : u ⟨k, by omega⟩ = u ⟨k - 1, by omega⟩
              · have hcur_eq : cur = if u ⟨k, by omega⟩ then ⟨2, by decide⟩ else ⟨1, by decide⟩ := by
                  rw [hstep, hp_val]; dsimp only [Q, crk4_copyBlocksROBP3]
                  rw [heq_bit]
                  cases hu : u ⟨k - 1, by omega⟩ <;> simp [hcond_f]
                have hcur_ne : cur.val ≠ 0 := by
                  rw [hcur_eq]; cases u ⟨k, by omega⟩ <;> decide
                refine ⟨⟨fun _ i hi h0 hbs => ?_, fun _ => hcur_ne⟩, fun _ => hcur_eq⟩
                by_cases hilt : i.val < k
                · exact hall_prev i hilt h0 hbs
                · have hik : i = ⟨k, by omega⟩ := Fin.ext (by dsimp only; omega)
                  have hprev_eq : (⟨i.val - 1, by omega⟩ : Fin m) = ⟨k - 1, by omega⟩ := by
                    ext; dsimp only; rw [congrArg Fin.val hik]
                  exact (congrArg u hik).trans (heq_bit.trans (congrArg u hprev_eq).symm)
              · have hcur0 : cur = ⟨0, by decide⟩ := by
                  rw [hstep, hp_val]; dsimp only [Q, crk4_copyBlocksROBP3]
                  cases h1 : u ⟨k, by omega⟩ <;> cases h2 : u ⟨k - 1, by omega⟩
                  · exact absurd (h1.trans h2.symm) heq_bit
                  · simp [hcond_f]
                  · simp [hcond_f]
                  · exact absurd (h1.trans h2.symm) heq_bit
                refine ⟨⟨fun h => by rw [hcur0] at h; exact absurd rfl h, fun hall => by
                  have hbad := hall ⟨k, by omega⟩ (show k < k + 1 by omega) hk_pos hbs_false
                  exact absurd hbad heq_bit⟩, fun h => by rw [hcur0] at h; exact absurd rfl h⟩
        refine ⟨hcases.1, fun _ hne => ?_⟩
        have hsub : k + 1 - 1 = k := by omega
        have heq_fin : (⟨k + 1 - 1, by omega⟩ : Fin m) = ⟨k, by omega⟩ := Fin.ext hsub
        rw [heq_fin]; exact hcases.2 hne
  unfold ROBP.eval
  rw [← crk4_runPrefix_eq_run Q u]
  have hacc : ∀ s : Fin 3, Q.accept s = true ↔ s.val ≠ 0 := by
    intro s; dsimp only [Q, crk4_copyBlocksROBP3]; simp
  rw [hacc, (hinv m (Nat.le_refl m)).1]
  constructor
  · intro h i h0 hbs; exact h i i.isLt h0 hbs
  · intro h i _ h0 hbs; exact h i h0 hbs

/-- Contiguous interval-constancy helper: if `u (π k) = u (π (k - 1))` on `(a, b]`,
    then `u (π b) = u (π a)`. -/
private theorem crk4_interval_const {m : Nat} (f : Fin m → Bool) (isBlockStart : Fin m → Bool)
    (hstep : ∀ (i : Fin m) (h0 : 0 < i.val), isBlockStart i = false → f i = f ⟨i.val - 1, by omega⟩) :
    ∀ (d : Nat) (a b : Fin m), a.val + d = b.val →
    (∀ k : Fin m, a.val < k.val → k.val ≤ b.val → isBlockStart k = false) →
    f b = f a
  | 0, a, b, h, _ => by
      have hab : b = a := Fin.ext (by omega)
      rw [hab]
  | d + 1, a, b, h, hblk => by
      have hb0 : 0 < b.val := by omega
      let b' : Fin m := ⟨b.val - 1, by omega⟩
      have hfb : f b = f b' := hstep b hb0 (hblk b (by omega) (Nat.le_refl _))
      have ih := crk4_interval_const f isBlockStart hstep d a b' (by dsimp only [b']; omega)
        (fun k hk1 hk2 => hblk k hk1 (by dsimp only [b'] at hk2; omega))
      rw [hfb, ih]

private def crk4_findMinFin {D : Nat} (p : Fin D → Bool) : (k : Nat) → k ≤ D → Option (Fin D)
  | 0, _ => none
  | k + 1, hk =>
      match crk4_findMinFin p k (Nat.le_of_succ_le hk) with
      | some r => some r
      | none => if p ⟨k, by omega⟩ then some ⟨k, by omega⟩ else none

private theorem crk4_findMinFin_some {D : Nat} (p : Fin D → Bool) :
    (k : Nat) → (hk : k ≤ D) → (r : Fin D) → crk4_findMinFin p k hk = some r → p r = true
  | 0, _, _, h => by simp [crk4_findMinFin] at h
  | k + 1, hk, r, h => by
      simp only [crk4_findMinFin] at h
      cases hm : crk4_findMinFin p k (Nat.le_of_succ_le hk) with
      | some r0 =>
          rw [hm] at h; injection h with heq; subst heq
          exact crk4_findMinFin_some p k (Nat.le_of_succ_le hk) r0 hm
      | none =>
          rw [hm] at h
          cases hp : p ⟨k, by omega⟩
          · simp [hp] at h
          · simp only [hp, ↓reduceIte] at h; injection h with heq; rw [← heq, hp]

private theorem crk4_findMinFin_none {D : Nat} (p : Fin D → Bool) :
    (k : Nat) → (hk : k ≤ D) → crk4_findMinFin p k hk = none → ∀ j : Fin D, j.val < k → p j = false
  | 0, _, _, j, hj => by omega
  | k + 1, hk, h, j, hj => by
      simp only [crk4_findMinFin] at h
      cases hm : crk4_findMinFin p k (Nat.le_of_succ_le hk) with
      | some r0 => rw [hm] at h; simp at h
      | none =>
          rw [hm] at h
          cases hp : p ⟨k, by omega⟩
          · by_cases hlt : j.val < k
            · exact crk4_findMinFin_none p k (Nat.le_of_succ_le hk) hm j hlt
            · have heq : j = ⟨k, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [heq, hp]
          · simp [hp] at h

/-- **Width-3 Inner `#SAT` / `#P` Reduction inside `4`-Forrelation (`crk4_width3_inner_4forr_sat_identity`)**:
    for ANY CNF read-once layout `(isClauseStart, neg)` on `m` literal occurrences over `v`
    variables (`varOf : Fin m → Fin v`, every variable occurring at least once) and ANY wire
    bijection `(π_var, π_var_inv)` grouping each variable's occurrences into a contiguous block
    marked by `isBlockStart`:
    - `P2 := crk4_liftEvenROBP (crk4_readOnceCNFROBP3 isClauseStart neg)` has width `3`,
    - `P3 := crk4_liftOddROBP (crk4_copyBlocksROBP3 isBlockStart)` has width `3`,
    and the exact integer `4`-Forrelation sum satisfies
    `S_4(b_m, P2, P3 ∘ liftPairPerm π_var, b_m) = 2^{4m} * (2^m - 2 * #g2 - 2 * #g3 + 4 * #SAT)`,
    where `#SAT = cubeSum (fun x : Fin v → Bool => if g2 (fun e => x (varOf e)) then 1 else 0)`.
    Thus raising inner ROBP width from `2` (`crk4_width2_inner_same_outer_exact_collapse`, in `GapL`)
    to `3` jumps exact `4`-Forrelation directly to `#P`-hard (`#SAT`). -/
theorem crk4_width3_inner_4forr_sat_identity {v m : Nat}
    (varOf : Fin m → Fin v)
    (hocc : ∀ j : Fin v, ∃ e : Fin m, varOf e = j)
    (isClauseStart neg isBlockStart : Fin m → Bool)
    (π_var π_var_inv : Fin m → Fin m)
    (_hπL : ∀ i, π_var_inv (π_var i) = i) (hπR : ∀ i, π_var (π_var_inv i) = i)
    (hAdj : ∀ (k : Fin m) (h0 : 0 < k.val), isBlockStart k = false →
      varOf (π_var k) = varOf (π_var ⟨k.val - 1, by omega⟩))
    (hFiber : ∀ (e1 e2 k : Fin m), varOf e1 = varOf e2 →
      (π_var_inv e1).val < k.val → k.val ≤ (π_var_inv e2).val → isBlockStart k = false) :
    let g2 : (Fin m → Bool) → Bool := (crk4_readOnceCNFROBP3 isClauseStart neg).eval
    let g3 : (Fin m → Bool) → Bool := robpk_permEval (crk4_copyBlocksROBP3 isBlockStart) π_var
    let f2 : (Fin (2 * m) → Bool) → Bool := (crk4_liftEvenROBP (crk4_readOnceCNFROBP3 isClauseStart neg)).eval
    let f3 : (Fin (2 * m) → Bool) → Bool :=
      robpk_permEval (crk4_liftOddROBP (crk4_copyBlocksROBP3 isBlockStart)) (crk4_liftPairPerm π_var)
    let cntG2 : Int := cubeSum (fun u : Fin m → Bool => if g2 u then (1 : Int) else 0)
    let cntG3 : Int := cubeSum (fun u : Fin m → Bool => if g3 u then (1 : Int) else 0)
    let sharpSAT : Int := cubeSum (fun x : Fin v → Bool => if g2 (fun e => x (varOf e)) then (1 : Int) else 0)
    robpk_fourForrSum (bentMatchingROBP m).eval f2 f3 (bentMatchingROBP m).eval =
      ((2 ^ (4 * m) : Nat) : Int) * (((2 ^ m : Nat) : Int) - 2 * cntG2 - 2 * cntG3 + 4 * sharpSAT) := by
  intro g2 g3 f2 f3 cntG2 cntG3 sharpSAT
  have hf2 : f2 = fun y => xor (g2 (crk4_evenBits y)) (bitVecDot (fun _ => false) (crk4_evenBits y)) := by
    funext y; dsimp only [f2, g2]
    rw [crk4_liftEvenROBP_eval]
    have h0 : bitVecDot (fun _ : Fin m => false) (crk4_evenBits y) = false := by
      rw [bitVecDot_comm]; exact bitVecDot_zero_right _
    rw [h0, Bool.xor_false]
  have hf3 : f3 = fun z => g3 (crk4_oddBits z) := by
    funext z; dsimp only [f3, g3]; exact crk4_permEval_liftOdd _ _ z
  rw [hf2, hf3, (crk4_iqp_amplitude_eq_4forr_exact m g2 g3 (fun _ => false)).1]
  congr 1
  -- Step 1: Inclusion-exclusion `∑_u (-1)^{g2(u) ⊕ g3(u)} = 2^m - 2*#g2 - 2*#g3 + 4*#{g2 ∧ g3}`
  have hie : boolWalshInt (fun u => xor (g2 u) (g3 u)) (fun _ => false) =
      ((2 ^ m : Nat) : Int) - 2 * cntG2 - 2 * cntG3 +
        4 * cubeSum (fun u : Fin m → Bool => if g2 u && g3 u then (1 : Int) else 0) := by
    unfold boolWalshInt
    have hpt : ∀ u : Fin m → Bool,
        bsign (xor (xor (g2 u) (g3 u)) (bitVecDot u (fun _ => false))) =
          (1 : Int) + (-(2 * (if g2 u then (1 : Int) else 0))) +
          (-(2 * (if g3 u then (1 : Int) else 0))) +
          4 * (if g2 u && g3 u then (1 : Int) else 0) := by
      intro u
      have hdz : bitVecDot u (fun _ => false) = false := bitVecDot_zero_right u
      rw [hdz, Bool.xor_false]
      cases g2 u <;> cases g3 u <;> rfl
    have hfun := funext hpt
    rw [hfun, cubeSum_add, cubeSum_add, cubeSum_add, cubeSum_neg, cubeSum_neg,
        cubeSum_mul_left, cubeSum_mul_left, cubeSum_mul_left]
    have h1 : cubeSum (fun _ : Fin m → Bool => (1 : Int)) = ((2 ^ m : Nat) : Int) := by
      have h := cubeSum_const_int (v := m) (1 : Int); rw [Int.mul_one] at h; norm_cast at h ⊢
    rw [h1]; dsimp only [cntG2, cntG3]; poly_ring_r
  rw [hie]
  -- Step 2: Constructive bijection between `{u : g3 u = true}` and `x : Fin v → Bool`
  have hg3_iff : ∀ u : Fin m → Bool, g3 u = true ↔ ∃ x : Fin v → Bool, u = fun e => x (varOf e) := by
    intro u
    dsimp only [g3, robpk_permEval]
    rw [crk4_copyBlocksROBP3_eval]
    constructor
    · intro hconst
      have hfiber_eq : ∀ e1 e2 : Fin m, varOf e1 = varOf e2 → u e1 = u e2 := by
        intro e1 e2 hv
        by_cases hle : (π_var_inv e1).val ≤ (π_var_inv e2).val
        · have heq := crk4_interval_const (fun k => u (π_var k)) isBlockStart hconst
            ((π_var_inv e2).val - (π_var_inv e1).val) (π_var_inv e1) (π_var_inv e2)
            (by omega) (fun k hk1 hk2 => hFiber e1 e2 k hv hk1 hk2)
          rw [hπR e1, hπR e2] at heq; exact heq.symm
        · have heq := crk4_interval_const (fun k => u (π_var k)) isBlockStart hconst
            ((π_var_inv e1).val - (π_var_inv e2).val) (π_var_inv e2) (π_var_inv e1)
            (by omega) (fun k hk1 hk2 => hFiber e2 e1 k hv.symm hk1 hk2)
          rw [hπR e1, hπR e2] at heq; exact heq
      -- Construct `x` without `Classical.choice` via `crk4_findMinFin`
      let x0 : Fin v → Bool := fun j =>
        match crk4_findMinFin (fun e : Fin m => decide (varOf e = j)) m (Nat.le_refl m) with
        | some e0 => u e0
        | none => false
      refine ⟨x0, funext fun e => ?_⟩
      dsimp only [x0]
      cases hm : crk4_findMinFin (fun e' : Fin m => decide (varOf e' = varOf e)) m (Nat.le_refl m) with
      | none =>
          exfalso
          have hf := crk4_findMinFin_none _ m (Nat.le_refl m) hm e e.isLt
          simp at hf
      | some e0 =>
          have hp := crk4_findMinFin_some _ m (Nat.le_refl m) e0 hm
          simp only [decide_eq_true_eq] at hp
          exact hfiber_eq e e0 hp.symm
    · rintro ⟨x, rfl⟩ k h0 hbs
      dsimp only; rw [hAdj k h0 hbs]
  have hsat_eq : cubeSum (fun u : Fin m → Bool => if g2 u && g3 u then (1 : Int) else 0) = sharpSAT := by
    dsimp only [sharpSAT]
    have h1 : cubeSum (fun x : Fin v → Bool => if g2 (fun e => x (varOf e)) then (1 : Int) else 0) =
        cubeSum (fun x : Fin v → Bool => cubeSum (fun u : Fin m → Bool =>
          if u = (fun e => x (varOf e)) then (if g2 u then (1 : Int) else 0) else 0)) := by
      congr 1; funext x
      have hpt : (fun u : Fin m → Bool =>
          if u = (fun e => x (varOf e)) then (if g2 u then (1 : Int) else 0) else 0) =
          (fun u => if u = (fun e => x (varOf e)) then (if g2 (fun e => x (varOf e)) then (1 : Int) else 0) else 0) := by
        funext u; by_cases hu : u = fun e => x (varOf e)
        · rw [hu, ite_eq_left rfl]
        · rw [ite_eq_right hu, ite_eq_right hu]
      rw [hpt, cubeSum_single]
    rw [h1, cubeSum_comm]
    congr 1; funext u
    cases hg3 : g3 u
    · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      have hall0 : (fun x : Fin v → Bool =>
          if u = (fun e => x (varOf e)) then (if g2 u then (1 : Int) else 0) else 0) = (fun _ => 0) := by
        funext x
        have hne : u ≠ fun e => x (varOf e) := fun heq => by
          have ht := (hg3_iff u).mpr ⟨x, heq⟩
          rw [hg3] at ht; cases ht
        rw [ite_eq_right hne]
      rw [hall0, cubeSum_zero_const]
    · simp only [Bool.and_true]
      -- Construct unique `x0 : Fin v → Bool` from `u` without `Classical.choice`
      let x0 : Fin v → Bool := fun j =>
        match crk4_findMinFin (fun e : Fin m => decide (varOf e = j)) m (Nat.le_refl m) with
        | some e0 => u e0
        | none => false
      have hx0 : u = fun e => x0 (varOf e) := by
        obtain ⟨x, hx⟩ := (hg3_iff u).mp hg3
        have hxeq : x0 = x := by
          funext j; dsimp only [x0]
          cases hm : crk4_findMinFin (fun e' : Fin m => decide (varOf e' = j)) m (Nat.le_refl m) with
          | none =>
              exfalso
              obtain ⟨e, he⟩ := hocc j
              have hf := crk4_findMinFin_none _ m (Nat.le_refl m) hm e e.isLt
              simp [he] at hf
          | some e0 =>
              have hp := crk4_findMinFin_some _ m (Nat.le_refl m) e0 hm
              simp only [decide_eq_true_eq] at hp
              rw [hx]; dsimp only; rw [hp]
        rw [hxeq]; exact hx
      have huniq : ∀ x : Fin v → Bool, (u = fun e => x (varOf e)) ↔ x = x0 := by
        intro x; constructor
        · intro hux; funext j
          obtain ⟨e, he⟩ := hocc j
          have h1 := congrFun hux e
          have h2 := congrFun hx0 e
          rw [he] at h1 h2; rw [← h1, h2]
        · intro hxx; subst hxx; exact hx0
      have hrew : (fun x : Fin v → Bool =>
          if u = (fun e => x (varOf e)) then (if g2 u then (1 : Int) else 0) else 0) =
          (fun x => if x = x0 then (if g2 u then (1 : Int) else 0) else 0) := by
        funext x; by_cases hx : x = x0
        · rw [ite_eq_left hx, ite_eq_left ((huniq x).mpr hx)]
        · have hne : u ≠ fun e => x (varOf e) := fun h => hx ((huniq x).mp h)
          rw [ite_eq_right hx, ite_eq_right hne]
      rw [hrew, cubeSum_single]
  rw [hsat_eq]

-- Universal Cubic Hypergraph and Echo-Circuit Completeness inside Width-4 4-Forrelation

/-- **Universal Cubic Hypergraph Embedding into Width-4 `4`-Forrelation
    (`crk4_crossed_4forr_embeds_cubic_iqp`)**:
    for ANY `H : CubicHypergraph v`, letting `ms := hypergraphToMonos H`, `D := polyArity ms`,
    `N := 8 * D`, lifting `P_row : ROBP (4 * D) 4` to even wires and the permuted bent matching
    `b_{2D} ∘ ringCopyPerm ms` to odd wires between `f1 = f4 = bentMatchingROBP (4 * D)` yields
    `robpk_fourForrSum = 2^{18 * D} * phaseSum H.eval` identically (`GapP`-complete exact evaluation). -/
theorem crk4_crossed_4forr_embeds_cubic_iqp {v : Nat} (H : CubicHypergraph v) :
    let ms := hypergraphToMonos H
    let D := polyArity ms
    let P_row : ROBP (4 * D) 4 := (ringCopyRowROBP ms).xorConst H.c0
    let f2 : (Fin (2 * (4 * D)) → Bool) → Bool := (crk4_liftEvenROBP P_row).eval
    let f3 : (Fin (2 * (4 * D)) → Bool) → Bool :=
      fun z => (bentMatchingROBP (2 * D)).eval (fun k => (crk4_oddBits z) (ringCopyPerm ms ⟨k.val, by omega⟩))
    robpk_fourForrSum (bentMatchingROBP (4 * D)).eval f2 f3 (bentMatchingROBP (4 * D)).eval =
      ((2 ^ (18 * D) : Nat) : Int) * phaseSum H.eval := by
  intro ms D P_row f2 f3
  let g3 : (Fin (4 * D) → Bool) → Bool :=
    fun u => (bentMatchingROBP (2 * D)).eval (fun k => u (ringCopyPerm ms ⟨k.val, by omega⟩))
  -- Step 1: Extract `phaseSum (P_row ⊕ g3) = 2^{2D} * phaseSum H.eval` from `cubicHypergraph_to_width4_ringCopy_2forr`
  have hrc := cubicHypergraph_to_width4_ringCopy_2forr H
  have h4D : 2 * (2 * D) = 4 * D := by omega
  let cast4 : Fin (2 * (2 * D)) → Fin (4 * D) := fun k => ⟨k.val, h4D ▸ k.isLt⟩
  let cast4_inv : Fin (4 * D) → Fin (2 * (2 * D)) := fun k => ⟨k.val, h4D.symm ▸ k.isLt⟩
  let π2 : Fin (2 * (2 * D)) → Fin (2 * (2 * D)) := fun k => cast4_inv (ringCopyPerm ms (cast4 k))
  let π2_inv : Fin (2 * (2 * D)) → Fin (2 * (2 * D)) := fun k => cast4_inv (ringCopyPermInv ms (cast4 k))
  have hπL : ∀ k, π2_inv (π2 k) = k := fun k => by
    ext; dsimp [π2, π2_inv, cast4, cast4_inv]
    exact congrArg Fin.val (ringCopyPerm_left_inv ms (cast4 k))
  have hπR : ∀ k, π2 (π2_inv k) = k := fun k => by
    ext; dsimp [π2, π2_inv, cast4, cast4_inv]
    exact congrArg Fin.val (ringCopyPerm_right_inv ms (cast4 k))
  have hstep1 : phaseSum (forrelationPhase P_row.eval g3) =
      (2 ^ (2 * D) : Int) * phaseSum (fun u : Fin (4 * D) → Bool => xor (P_row.eval u) (g3 u)) := by
    let f2' : (Fin (2 * (2 * D)) → Bool) → Bool := fun x => P_row.eval (fun k => x (cast4_inv k))
    have hforr := forrelation_with_permuted_bent π2 π2_inv hπL hπR f2'
    have hcast_cube : ∀ (n1 n2 : Nat) (h : n1 = n2) (F : (Fin n2 → Bool) → Int),
        cubeSum (fun x : Fin n1 → Bool => F (fun k => x ⟨k.val, h.symm ▸ k.isLt⟩)) = cubeSum F := by
      intro n1 n2 h F; subst h; rfl
    have hlhs : phaseSum (forrelationPhase f2' (fun y => bentMatching (2 * D) (fun k => y (π2 k)))) =
        phaseSum (forrelationPhase P_row.eval g3) := by
      unfold phaseSum forrelationPhase
      rw [cubeSum_appendVec (fun x y => bsign (xor (xor (f2' x) (bitVecDot x y))
            (bentMatching (2 * D) (fun k => y (π2 k))))),
          cubeSum_appendVec (fun x y => bsign (xor (xor (P_row.eval x) (bitVecDot x y)) (g3 y)))]
      rw [← hcast_cube (2 * (2 * D)) (4 * D) h4D
        (fun x : Fin (4 * D) → Bool => cubeSum (fun y : Fin (4 * D) → Bool =>
          bsign (xor (xor (P_row.eval x) (bitVecDot x y)) (g3 y))))]
      congr 1; funext x
      rw [← hcast_cube (2 * (2 * D)) (4 * D) h4D]
      congr 1; funext y
      have hg3_y : g3 (fun k => y ⟨k.val, h4D.symm ▸ k.isLt⟩) = bentMatching (2 * D) (fun k => y (π2 k)) := by
        dsimp only [g3, π2, cast4, cast4_inv]
        rw [bentMatchingROBP_eval]
      have hdot : bitVecDot x y =
          bitVecDot (fun k : Fin (4 * D) => x (cast4_inv k)) (fun k : Fin (4 * D) => y (cast4_inv k)) := by
        unfold bitVecDot
        have hxor : ∀ (a b : Nat) (h : a = b) (p : Fin a → Bool),
            finXor p = finXor (fun k : Fin b => p ⟨k.val, h.symm ▸ k.isLt⟩) := by
          intro a b h p; subst h; rfl
        exact hxor (2 * (2 * D)) (4 * D) h4D _
      rw [hg3_y, hdot]
    have hrhs : phaseSum (fun x => xor (f2' x) (bentMatching (2 * D) (fun k => x (π2 k)))) =
        phaseSum (fun u : Fin (4 * D) → Bool => xor (P_row.eval u) (g3 u)) := by
      unfold phaseSum
      rw [← hcast_cube (2 * (2 * D)) (4 * D) h4D (fun u => bsign (xor (P_row.eval u) (g3 u)))]
      congr 1; funext x
      have hg3_x : g3 (fun k => x ⟨k.val, h4D.symm ▸ k.isLt⟩) = bentMatching (2 * D) (fun k => x (π2 k)) := by
        dsimp only [g3, π2, cast4, cast4_inv]; rw [bentMatchingROBP_eval]
      rw [hg3_x]
    rw [← hlhs, hforr, hrhs]
  have hxor_sum : phaseSum (fun u : Fin (4 * D) → Bool => xor (P_row.eval u) (g3 u)) =
      ((2 ^ (2 * D) : Nat) : Int) * phaseSum H.eval := by
    have hmul : (2 ^ (2 * D) : Int) * phaseSum (fun u : Fin (4 * D) → Bool => xor (P_row.eval u) (g3 u)) =
        (2 ^ (2 * D) : Int) * (((2 ^ (2 * D) : Nat) : Int) * phaseSum H.eval) := by
      rw [← hstep1, hrc]
      have hsplit : (2 ^ (4 * D) : Int) = (2 ^ (2 * D) : Int) * ((2 ^ (2 * D) : Nat) : Int) := by
        have hc : ((2 ^ (2 * D) : Nat) : Int) = (2 ^ (2 * D) : Int) := by norm_cast
        rw [hc, ← Int.pow_add]; congr 1; omega
      rw [hsplit, Int.mul_assoc]
    have hne : (2 ^ (2 * D) : Int) ≠ 0 := Int.ne_of_gt (Int.pow_pos (by decide))
    exact Int.eq_of_mul_eq_mul_left hne hmul
  -- Step 2: Apply `crk4_iqp_amplitude_eq_4forr_exact` at `a = 0`
  have hf2 : f2 = fun y => xor (P_row.eval (crk4_evenBits y)) (bitVecDot (fun _ => false) (crk4_evenBits y)) := by
    funext y; dsimp only [f2]
    rw [crk4_liftEvenROBP_eval]
    have h0 : bitVecDot (fun _ : Fin (4 * D) => false) (crk4_evenBits y) = false := by
      rw [bitVecDot_comm]; exact bitVecDot_zero_right _
    rw [h0, Bool.xor_false]
  have hf3 : f3 = fun z => g3 (crk4_oddBits z) := rfl
  rw [hf2, hf3, (crk4_iqp_amplitude_eq_4forr_exact (4 * D) P_row.eval g3 (fun _ => false)).1]
  have hw0 : boolWalshInt (fun u => xor (P_row.eval u) (g3 u)) (fun _ => false) =
      phaseSum (fun u => xor (P_row.eval u) (g3 u)) := by
    unfold boolWalshInt phaseSum; congr 1; funext u
    have hdz : bitVecDot u (fun _ => false) = false := bitVecDot_zero_right u
    rw [hdz, Bool.xor_false]
  rw [hw0, hxor_sum, ← Int.mul_assoc, ← Int.natCast_mul, ← Nat.pow_add]
  congr 2; congr 1; omega

/-- **Universal `{H, X, Z, CNOT, Toffoli}` Echo-Circuit Reduction to Width-4 `4`-Forrelation
    (`crk4_crossed_4forr_embeds_echo_circuit`)**:
    every quantum circuit `c : CircuitCode n` and readout wire `q : Fin n` compiles explicitly
    to four width-4 permuted ROBPs on `8 * D` wires whose integer `4`-Forrelation sum `S4`
    reproduces `bornAcceptProb c q ≥ 2/3` / `≤ 1/3` identically. -/
theorem crk4_crossed_4forr_embeds_echo_circuit {n : Nat} (c : CircuitCode n) (q : Fin n) :
    let H := compileCircuitToCubic (echoCircuit c q)
    let ms := hypergraphToMonos H
    let D := polyArity ms
    let K := hDiagHCount (rewriteCircuitToHDiag c) + n
    let P_row : ROBP (4 * D) 4 := (ringCopyRowROBP ms).xorConst H.c0
    let f2 : (Fin (2 * (4 * D)) → Bool) → Bool := (crk4_liftEvenROBP P_row).eval
    let f3 : (Fin (2 * (4 * D)) → Bool) → Bool :=
      fun z => (bentMatchingROBP (2 * D)).eval (fun k => (crk4_oddBits z) (ringCopyPerm ms ⟨k.val, by omega⟩))
    let S4 := robpk_fourForrSum (bentMatchingROBP (4 * D)).eval f2 f3 (bentMatchingROBP (4 * D)).eval
    S4 = ((2 ^ (18 * D) : Nat) : Int) * phaseSum H.eval ∧
    (le (intCast 2 : DyadicQ) (intCast 3 * bornAcceptProb c q) ↔
      3 * S4 ≤ -((2 ^ (18 * D + K) : Nat) : Int)) ∧
    (le (intCast 3 * bornAcceptProb c q) (1 : DyadicQ) ↔
      ((2 ^ (18 * D + K) : Nat) : Int) ≤ 3 * S4) := by
  intro H ms D K P_row f2 f3 S4
  have hS : S4 = ((2 ^ (18 * D) : Nat) : Int) * phaseSum H.eval :=
    crk4_crossed_4forr_embeds_cubic_iqp H
  have hgap := promiseBQP_iff_cubic_phase_gap c q
  have h2pos : (0 : Int) < ((2 ^ (18 * D) : Nat) : Int) := Int.natCast_pos.mpr (Nat.two_pow_pos (18 * D))
  have h2pow : ((2 ^ (18 * D + K) : Nat) : Int) = ((2 ^ (18 * D) : Nat) : Int) * ((2 ^ K : Nat) : Int) := by
    rw [Nat.pow_add, Int.natCast_mul]
  refine ⟨hS, ?_, ?_⟩
  · rw [hgap.1, hS, h2pow]
    constructor
    · intro h
      have hm := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt h2pos)
      have hl : ((2 ^ (18 * D) : Nat) : Int) * (3 * phaseSum H.eval) =
          3 * (((2 ^ (18 * D) : Nat) : Int) * phaseSum H.eval) := by poly_ring_r
      have hr : ((2 ^ (18 * D) : Nat) : Int) * -((2 ^ K : Nat) : Int) =
          -(((2 ^ (18 * D) : Nat) : Int) * ((2 ^ K : Nat) : Int)) := by poly_ring_r
      rw [hl, hr] at hm; exact hm
    · intro h
      have h' : ((2 ^ (18 * D) : Nat) : Int) * (3 * phaseSum H.eval) ≤
          ((2 ^ (18 * D) : Nat) : Int) * -((2 ^ K : Nat) : Int) := by
        have hl : ((2 ^ (18 * D) : Nat) : Int) * (3 * phaseSum H.eval) =
            3 * (((2 ^ (18 * D) : Nat) : Int) * phaseSum H.eval) := by poly_ring_r
        have hr : ((2 ^ (18 * D) : Nat) : Int) * -((2 ^ K : Nat) : Int) =
            -(((2 ^ (18 * D) : Nat) : Int) * ((2 ^ K : Nat) : Int)) := by poly_ring_r
        rw [hl, hr]; exact h
      exact Int.le_of_mul_le_mul_left h' h2pos
  · rw [hgap.2, hS, h2pow]
    constructor
    · intro h
      have hm := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt h2pos)
      have hr : ((2 ^ (18 * D) : Nat) : Int) * (3 * phaseSum H.eval) =
          3 * (((2 ^ (18 * D) : Nat) : Int) * phaseSum H.eval) := by poly_ring_r
      rw [hr] at hm; exact hm
    · intro h
      have h' : ((2 ^ (18 * D) : Nat) : Int) * ((2 ^ K : Nat) : Int) ≤
          ((2 ^ (18 * D) : Nat) : Int) * (3 * phaseSum H.eval) := by
        have hr : ((2 ^ (18 * D) : Nat) : Int) * (3 * phaseSum H.eval) =
            3 * (((2 ^ (18 * D) : Nat) : Int) * phaseSum H.eval) := by poly_ring_r
        rw [hr]; exact h
      exact Int.le_of_mul_le_mul_left h' h2pos

-- Simultaneously Crossed Two-Sided Exponential ROBP Width + 2^N Sign-Problem Cliff

/-- Cross-half matching wire permutation on `2 * (2 * r)` bits pairing left half `j` with
    right half `2 * r + j` (`2*j ↦ j`, `2*j + 1 ↦ 2*r + j`). -/
def crk4_crossHalfPerm (r : Nat) (k : Fin (2 * (2 * r))) : Fin (2 * (2 * r)) :=
  if k.val % 2 = 0 then ⟨k.val / 2, by omega⟩
  else ⟨2 * r + k.val / 2, by omega⟩

private theorem crk4_bentMatching_crossHalfPerm (r : Nat) (u v : Fin (2 * r) → Bool) :
    let z : Fin (2 * (2 * r)) → Bool := fun k => appendVec u v ⟨k.val, by omega⟩
    bentMatching (2 * r) (fun k => z (crk4_crossHalfPerm r k)) = bitVecDot u v := by
  intro z
  have hgen : ∀ (m : Nat) (y : Fin (2 * m) → Bool),
      bentMatching m y = finXor (fun j : Fin m => y ⟨2 * j.val, by omega⟩ && y ⟨2 * j.val + 1, by omega⟩) := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ m ih =>
        intro y; simp only [bentMatching, finXor]
        rw [ih (fun j => y ⟨j.val, by omega⟩)]; rfl
  rw [hgen (2 * r)]
  unfold bitVecDot
  apply finXor_congr; intro j
  have h0 : crk4_crossHalfPerm r ⟨2 * j.val, by omega⟩ = ⟨j.val, by omega⟩ := by
    unfold crk4_crossHalfPerm
    have hm : (2 * j.val) % 2 = 0 := by omega
    ext; simp only [hm, ↓reduceIte]; omega
  have h1 : crk4_crossHalfPerm r ⟨2 * j.val + 1, by omega⟩ = ⟨2 * r + j.val, by omega⟩ := by
    unfold crk4_crossHalfPerm
    have hm : ¬ ((2 * j.val + 1) % 2 = 0) := by omega
    ext; simp only [hm, ↓reduceIte]; omega
  rw [h0, h1]
  dsimp only [z, appendVec]
  have hlt : j.val < 2 * r := j.isLt
  have hge : ¬ (2 * r + j.val < 2 * r) := by omega
  simp only [hlt, hge, ↓reduceDIte]
  have heq1 : (⟨2 * r + j.val - 2 * r, by omega⟩ : Fin (2 * r)) = j := by ext; dsimp only; omega
  rw [heq1]

private theorem crk4_bentMatching_zero (k : Nat) : bentMatching k vecZero = false := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [bentMatching]
      have hsub : (fun j : Fin (2 * k) => vecZero (v := 2 * (k + 1)) ⟨j.val, by omega⟩) = vecZero := rfl
      rw [hsub, ih]; rfl

private theorem crk4_bentMatching_singleMask (k : Nat) (j : Fin (2 * k)) :
    bentMatching k (singleMask j) = false := by
  have hgen : ∀ (m : Nat) (y : Fin (2 * m) → Bool),
      bentMatching m y = finXor (fun t : Fin m => y ⟨2 * t.val, by omega⟩ && y ⟨2 * t.val + 1, by omega⟩) := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ m ih =>
        intro y; simp only [bentMatching, finXor]
        rw [ih (fun t => y ⟨t.val, by omega⟩)]; rfl
  rw [hgen k]
  have hzero : ∀ (m : Nat) (p : Fin m → Bool), (∀ t, p t = false) → finXor p = false := by
    intro m p hp; induction m with
    | zero => rfl
    | succ m ih => simp only [finXor, hp (Fin.last m), ih (fun t => p t.castSucc) (fun t => hp t.castSucc)]; rfl
  apply hzero; intro t
  unfold singleMask
  by_cases h1 : (⟨2 * t.val, by omega⟩ : Fin (2 * k)) = j
  · have h2 : (⟨2 * t.val + 1, by omega⟩ : Fin (2 * k)) ≠ j := fun h => by
      have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h; dsimp only at hv1 hv2; omega
    simp [h1, h2]
  · simp [h1]

private theorem crk4_bentMatching_appendVec (r : Nat) (u v : Fin (2 * r) → Bool) :
    bentMatching (2 * r) (fun k => appendVec u v ⟨k.val, by omega⟩) =
      xor (bentMatching r u) (bentMatching r v) := by
  have hgen : ∀ (m : Nat) (y : Fin (2 * m) → Bool),
      bentMatching m y = finXor (fun t : Fin m => y ⟨2 * t.val, by omega⟩ && y ⟨2 * t.val + 1, by omega⟩) := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ m ih =>
        intro y; simp only [bentMatching, finXor]
        rw [ih (fun t => y ⟨t.val, by omega⟩)]; rfl
  rw [hgen (2 * r), hgen r, hgen r]
  have hsplit : ∀ (a b : Nat) (p : Fin (a + b) → Bool),
      finXor p = xor (finXor (fun i : Fin a => p ⟨i.val, by omega⟩))
                     (finXor (fun j : Fin b => p ⟨a + j.val, by omega⟩)) := by
    intro a b; induction b with
    | zero =>
        intro p
        have h0 : finXor (fun j : Fin 0 => p ⟨a + j.val, by omega⟩) = false := rfl
        rw [h0, Bool.xor_false]; rfl
    | succ b ih =>
        intro p
        have hl : finXor p = xor (finXor (fun i : Fin (a + b) => p ⟨i.val, by omega⟩))
                                 (p ⟨a + b, by omega⟩) := rfl
        rw [hl, ih (fun i => p ⟨i.val, by omega⟩)]
        simp only [finXor, Fin.val_last, Fin.val_castSucc]
        cases finXor (fun i : Fin a => p ⟨i.val, by omega⟩) <;>
          cases finXor (fun j : Fin b => p ⟨a + j.val, by omega⟩) <;>
          cases p ⟨a + b, by omega⟩ <;> rfl
  have h2r : 2 * r = r + r := by omega
  have hcast : ∀ (m1 m2 : Nat) (h : m1 = m2) (p : Fin m1 → Bool),
      finXor p = finXor (fun t : Fin m2 => p ⟨t.val, h ▸ t.isLt⟩) := by
    intro m1 m2 h p; subst h; rfl
  rw [hcast (2 * r) (r + r) h2r, hsplit r r]
  congr 1
  · apply finXor_congr; intro i
    unfold appendVec
    have h1 : 2 * i.val < 2 * r := by omega
    have h2 : 2 * i.val + 1 < 2 * r := by omega
    simp [h1, h2]
  · apply finXor_congr; intro j
    unfold appendVec
    have h1 : ¬ (2 * (r + j.val) < 2 * r) := by omega
    have h2 : ¬ (2 * (r + j.val) + 1 < 2 * r) := by omega
    simp only [h1, h2, ↓reduceDIte]
    have ha : (⟨2 * (r + j.val) - 2 * r, by omega⟩ : Fin (2 * r)) = ⟨2 * j.val, by omega⟩ := by ext; dsimp only; omega
    have hb : (⟨2 * (r + j.val) + 1 - 2 * r, by omega⟩ : Fin (2 * r)) = ⟨2 * j.val + 1, by omega⟩ := by ext; dsimp only; omega
    rw [ha, hb]

/-- **Simultaneously Crossed Two-Sided ROBP Width + `2^N` Sign-Problem Cliff
    (`crk4_simultaneously_crossed_both_halves_cliff`)**:
    on `N = 2 * (2 * r)` wires, let `f1 = f4 = (bentMatchingROBP (2 * r)).eval` (width 4, pairing
    within each half) and `f2 = f3 = robpk_permEval (bentMatchingROBP (2 * r)) (crk4_crossHalfPerm r)`
    (width 4, pairing across the cut `Fin (2 * r) | Fin (2 * r)`). Then:
    1. Exact bent reduction `Phi_4(f1, f2, f3, f4) = Phi_2(f1 ⊕ f2, f3 ⊕ f4)`;
    2. **Both** outer-pair XORs `f1 ⊕ f2` and `f3 ⊕ f4` require ROBP width `w ≥ 2^{2r} = 2^{N/2}`
       across the cut `Fin (2 * r) + Fin (2 * r)`;
    3. Every strictly positive joint `(y, z)` importance distribution `Q(y, z)` over
       `{0, 1}^{4r} × {0, 1}^{4r}` incurs unbiased second moment at least `2^{4r} = 2^N`. -/
theorem crk4_simultaneously_crossed_both_halves_cliff (r : Nat) :
    let f1 := (bentMatchingROBP (2 * r)).eval
    let f2 := robpk_permEval (bentMatchingROBP (2 * r)) (crk4_crossHalfPerm r)
    let f3 := f2
    let f4 := f1
    robpk_fourForrAmplitude f1 f2 f3 f4 =
      twoForrAmplitude (fun y => xor (bentMatching (2 * r) y) (f2 y))
                       (fun z => xor (bentMatching (2 * r) z) (f3 z)) ∧
    (∀ (w : Nat) (P : ROBP (2 * r + 2 * r) w),
      (∀ z, P.eval z = xor (f1 (fun k => z ⟨k.val, by omega⟩)) (f2 (fun k => z ⟨k.val, by omega⟩))) →
      2 ^ (2 * r) ≤ w) ∧
    (∀ (w : Nat) (P : ROBP (2 * r + 2 * r) w),
      (∀ z, P.eval z = xor (f3 (fun k => z ⟨k.val, by omega⟩)) (f4 (fun k => z ⟨k.val, by omega⟩))) →
      2 ^ (2 * r) ≤ w) ∧
    (∀ (Q : (Fin (2 * (2 * r)) → Bool) → (Fin (2 * (2 * r)) → Bool) → robpk_Rat),
      (∀ y z, (0 : robpk_Rat) < Q y z) →
      cubeSum (fun y => cubeSum (fun z => Q y z)) = (1 : robpk_Rat) →
      le (robpk_ratOfInt ((2 ^ (2 * (2 * r)) : Nat) : Int))
         (robpk_ratInv (robpk_ratOfInt ((2 ^ (6 * (2 * r)) : Nat) : Int)) *
           cubeSum (fun y => cubeSum (fun z => robpk_ratInv (Q y z))))) := by
  intro f1 f2 f3 f4
  have hmatch : ∀ (u : Fin (2 * r) → Bool) (j : Fin (2 * r)),
      xor (xor (f1 (fun k => appendVec u (singleMask j) ⟨k.val, by omega⟩))
               (f2 (fun k => appendVec u (singleMask j) ⟨k.val, by omega⟩)))
          (xor (f1 (fun k => appendVec u (vecZero (v := 2 * r)) ⟨k.val, by omega⟩))
               (f2 (fun k => appendVec u (vecZero (v := 2 * r)) ⟨k.val, by omega⟩))) = u j := by
    intro u j
    dsimp only [f1, f2, robpk_permEval]
    rw [bentMatchingROBP_eval, bentMatchingROBP_eval, bentMatchingROBP_eval, bentMatchingROBP_eval,
        crk4_bentMatching_appendVec, crk4_bentMatching_appendVec,
        crk4_bentMatching_crossHalfPerm, crk4_bentMatching_crossHalfPerm,
        crk4_bentMatching_singleMask, crk4_bentMatching_zero,
        bitVecDot_zero_right]
    have hdot_s : bitVecDot u (singleMask j) = u j := by
      unfold bitVecDot singleMask
      have hrew : (fun i : Fin (2 * r) => u i && decide (i = j)) =
          (fun i => if i = j then u j else false) := by
        funext i; by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      rw [hrew, finXor_single]
    rw [hdot_s]
    cases bentMatching r u <;> cases u j <;> rfl
  refine ⟨(robpk_4forr_bent_reduction (2 * r) f2 f3).2, ?_, ?_, ?_⟩
  · intro w P heval
    exact robpk_induced_matching_width_lb P
      (fun z => xor (f1 (fun k => z ⟨k.val, by omega⟩)) (f2 (fun k => z ⟨k.val, by omega⟩)))
      heval (fun u => u) vecZero singleMask hmatch
  · intro w P heval
    have heval' : ∀ z, P.eval z = xor (f1 (fun k => z ⟨k.val, by omega⟩)) (f2 (fun k => z ⟨k.val, by omega⟩)) := by
      intro z; rw [heval z]; exact Bool.xor_comm _ _
    exact robpk_induced_matching_width_lb P
      (fun z => xor (f1 (fun k => z ⟨k.val, by omega⟩)) (f2 (fun k => z ⟨k.val, by omega⟩)))
      heval' (fun u => u) vecZero singleMask hmatch
  · intro Q hpos hsum
    exact robpk_4forr_bent_l1_sign_problem (2 * r) Q hpos hsum

end PvPCore
