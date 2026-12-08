/-
  PvPCore/ShallowSupremacyBGK.lean
  Unconditional, unrelativized, oracle-free quantum-over-classical shallow circuit
  separation (`QNC^0` vs. `NC^0` / `RNC^0`), formalizing Bravyi–Gosset–König
  (*Science* 2018, "Quantum advantage with shallow circuits") from first principles.

  100% `Classical.choice`-free, `sorryAx`-free, and `Lean.ofReduceBool`-free over
  `CommRingOps R`, `LinearOrderedCommRing R`, `DyadicQ = Z[1/sqrt(2)]`, and
  `ComplexPair DyadicQ = Z[1/sqrt(2), i]`.

  Architecture:
  - Part 1: Exact 3-Partite GHZ / Mermin Non-Local Parity Game over `ComplexPair DyadicQ`
            (`100%` exact constant-depth Clifford success vs. `≤ 3/4` classical local bound
            for both deterministic and shared-randomness strategies).
  - Part 2: General `n`-Qubit Hidden Linear Function (`HLF`) Problem & Exact `100%`
            `H^{⊗n} U_q H^{⊗n} |0^n⟩` Quantum Solver for ALL `n`, ALL symmetric `A`, ALL `b`.
  - Part 3: 2D `L × L` Grid Geometry & Explicit Depth-6 Nearest-Neighbor `QNC^0` Factorization
            (1 single-qubit `S/Z·H` layer + 4 disjoint 2D edge-colored `CZ` matchings + 1 `H` layer).
  - Part 4: 3-Quadrant Subdivided-Star Embedding of GHZ into `2D-HLF` on `(4m + 1) × (4m + 1)`.
  - Part 5: Concrete Fan-In-2 Depth-`d` Classical `NC^0` Circuits, Constructive Light-Cone
            Counting (`≤ 24 K m^5 + 3 K m^4` bad triples out of `m^6`), & Unconditional
            Worst-Case, Shared-Randomness (`≤ 3/4`), and Average-Case (`< 7/8`) Separations.
-/

import PvPCore.F2
import PvPCore.Syntax
import PvPCore.MetaCAPP
import PvPCore.WAYCatalytic
import PvPCore.QuantumKolmogorovEFI

namespace PvPCore

open CommRingOps LinearOrderedCommRing ComplexPair

/-! ### Part 0: Constructive Natural-Number Sums, Complex Unitary Algebra, & `DyadicQ` Helpers -/

section Helpers

/-- Constructive (Choice-free, `BEq`-free) list membership predicate over any `[DecidableEq α]`. -/
def listHas {α : Type} [DecidableEq α] (L : List α) (a : α) : Bool :=
  L.any (fun x => decide (x = a))

theorem listHas_cons {α : Type} [DecidableEq α] (a b : α) (tl : List α) :
    listHas (a :: tl) b = (decide (a = b) || listHas tl b) := rfl

theorem listHas_eq_true_of_mem {α : Type} [DecidableEq α] {L : List α} {a : α}
    (h : a ∈ L) : listHas L a = true := by
  induction L with
  | nil => cases h
  | cons x tl ih =>
      simp only [listHas_cons, List.mem_cons] at h ⊢
      rcases h with rfl | htl
      · simp
      · rw [ih htl, Bool.or_true]

theorem not_mem_of_listHas_false {α : Type} [DecidableEq α] {L : List α} {a : α}
    (h : listHas L a = false) : a ∉ L := by
  intro hmem
  have := listHas_eq_true_of_mem hmem
  rw [h] at this; cases this

/-- Indicator cast `Bool → Nat`. -/
def bNat (b : Bool) : Nat := if b then 1 else 0

theorem bNat_le_one (b : Bool) : bNat b ≤ 1 := by cases b <;> decide

theorem finNatSum_eq_sum_lt_eq_gt {n : Nat} (f : Fin n → Fin n → Nat) :
    finSum (fun i => finSum (fun j => f i j)) =
      finSum (fun i => f i i) +
      finSum (fun i => finSum (fun j => if i.val < j.val then f i j else 0)) +
      finSum (fun i => finSum (fun j => if j.val < i.val then f i j else 0)) := by
  have hpt : ∀ i j : Fin n, f i j =
      (if i = j then f i j else 0) +
      (if i.val < j.val then f i j else 0) +
      (if j.val < i.val then f i j else 0) := by
    intro i j
    by_cases hlt : i.val < j.val
    · have hne : i ≠ j := fun e => by subst e; omega
      have hgt : ¬ j.val < i.val := by omega
      simp [hne, hlt, hgt]
    · by_cases hgt : j.val < i.val
      · have hne : i ≠ j := fun e => by subst e; omega
        simp [hne, hlt, hgt]
      · have heq : i = j := Fin.ext (by omega)
        simp [heq]
  rw [finSum_nat_congr (fun i => finSum_nat_congr (fun j => hpt i j))]
  simp only [finSum_nat_add]
  have hdiag : finSum (fun i : Fin n => finSum (fun j : Fin n => if i = j then f i j else 0)) =
      finSum (fun i => f i i) := by
    refine finSum_nat_congr (fun i => ?_)
    rw [finSum_nat_congr (g := fun j => if j = i then f i i else 0) (fun j => by
      by_cases h : j = i
      · subst h; simp
      · simp [h, Ne.symm h])]
    exact finSum_nat_single i (f i i)
  rw [hdiag]

theorem bgkFinXor_eq_finNatSum_mod2 {n : Nat} (f : Fin n → Bool) :
    bNat (finXor f) = finSum (fun i => bNat (f i)) % 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [finXor, finSum]
      have h1 := ih (fun i => f i.castSucc)
      generalize finSum (fun i : Fin n => bNat (f i.castSucc)) = S at h1 ⊢
      cases hfx : finXor (fun i : Fin n => f i.castSucc) <;>
      cases hfl : f (Fin.last n) <;> rw [hfx] at h1 <;>
      simp only [bNat, Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false,
        ↓reduceIte, Bool.false_eq_true] at h1 ⊢ <;> omega

/-- Complex standard basis ket `|k⟩ ∈ CState D R`. -/
def cStdKet {D : Nat} {R : Type} [CommRingOps R] (k : Fin D) : CState D R :=
  fun i => if i = k then 1 else 0

/-- Action of a matrix on a standard basis ket extracts column `k`. -/
theorem cMatVec_cStdKet {D : Nat} {R : Type} [CommRingOps R]
    (A : Mat D D (ComplexPair R)) (k : Fin D) :
    cMatVec A (cStdKet k) = fun i => A i k := by
  funext i; unfold cMatVec cStdKet
  rw [finSum_eq_single k (fun j hne => by simp [hne, mul_zero])]; simp [mul_one]

/-- Every standard basis ket has unit norm squared. -/
theorem cNormSq_cStdKet {D : Nat} {R : Type} [CommRingOps R] (k : Fin D) :
    cNormSq (cStdKet k : CState D R) = 1 := by
  unfold cNormSq cStdKet
  rw [finSum_eq_single k (fun i hne => by simp [hne, normSq, zero_mul, add_zero])]
  simp only [↓reduceIte, normSq, one_re, one_im]; poly_ring_r

/-- Complex sign cancellation: if `z = -z` in `ComplexPair R` over any ordered ring `R`, then `z = 0`. -/
theorem complexPair_eq_zero_of_eq_neg {R : Type} [LinearOrderedCommRing R]
    (z : ComplexPair R) (h : z = -z) : z = 0 := by
  have hre : z.re + z.re = 0 := by
    have h1 : z.re = -z.re := congrArg ComplexPair.re h
    calc z.re + z.re = z.re + -z.re := by conv => lhs; rhs; rw [h1]
      _ = 0 := add_neg z.re
  have him : z.im + z.im = 0 := by
    have h1 : z.im = -z.im := congrArg ComplexPair.im h
    calc z.im + z.im = z.im + -z.im := by conv => lhs; rhs; rw [h1]
      _ = 0 := add_neg z.im
  ext
  · exact eq_zero_of_add_self_eq_zero hre
  · exact eq_zero_of_add_self_eq_zero him

/-- `natCast` distributes over `finSum`. -/
theorem natCast_finNatSum {n : Nat} {R : Type} [CommRingOps R] (f : Fin n → Nat) :
    (natCast (finSum f) : R) = finSum (fun i => (natCast (f i) : R)) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSum, finSum, natCast_add, ih]

end Helpers

/-! ### Part 1: Exact 3-Partite GHZ / Mermin Non-Local Parity Game (`100%` Quantum vs. `≤ 3/4` Classical) -/

section GHZGame

/-- Promise on 3-bit GHZ inputs: even parity `x0 ⊕ x1 ⊕ x2 = false` (`4` valid inputs). -/
def ValidGHZInput (x0 x1 x2 : Bool) : Prop :=
  Bool.xor (Bool.xor x0 x1) x2 = false

/-- Winning condition for the 3-partite GHZ / Mermin parity game:
    `z0 ⊕ z1 ⊕ z2 = x0 ∨ x1 ∨ x2` (`0` on `(0,0,0)` and `1` on `(0,1,1), (1,0,1), (1,1,0)`). -/
def WinsGHZ (x0 x1 x2 z0 z1 z2 : Bool) : Prop :=
  Bool.xor (Bool.xor z0 z1) z2 = (x0 || x1 || x2)

/-- Decidable Boolean version of `WinsGHZ`. -/
def winsGHZBool (x0 x1 x2 z0 z1 z2 : Bool) : Bool :=
  Bool.xor (Bool.xor z0 z1) z2 == (x0 || x1 || x2)

theorem winsGHZBool_eq_true_iff (x0 x1 x2 z0 z1 z2 : Bool) :
    winsGHZBool x0 x1 x2 z0 z1 z2 = true ↔ WinsGHZ x0 x1 x2 z0 z1 z2 := by
  unfold winsGHZBool WinsGHZ; simp

/-- Pack 3 bits `(b0, b1, b2)` into big-endian `Fin 8` index `4*b0 + 2*b1 + b2`. -/
def ghzIdx (b0 b1 b2 : Bool) : Fin 8 :=
  ⟨4 * bNat b0 + 2 * bNat b1 + bNat b2, by cases b0 <;> cases b1 <;> cases b2 <;> decide⟩

/-- Unpack big-endian 3 bits from `Fin 8`. -/
def ghzBit0 (idx : Fin 8) : Bool := decide (4 ≤ idx.val)
def ghzBit1 (idx : Fin 8) : Bool := decide ((idx.val / 2) % 2 = 1)
def ghzBit2 (idx : Fin 8) : Bool := decide (idx.val % 2 = 1)

theorem ghzBits_ghzIdx (b0 b1 b2 : Bool) :
    ghzBit0 (ghzIdx b0 b1 b2) = b0 ∧ ghzBit1 (ghzIdx b0 b1 b2) = b1 ∧
      ghzBit2 (ghzIdx b0 b1 b2) = b2 := by
  cases b0 <;> cases b1 <;> cases b2 <;> decide

theorem ghzIdx_ghzBits (idx : Fin 8) :
    ghzIdx (ghzBit0 idx) (ghzBit1 idx) (ghzBit2 idx) = idx := by
  revert idx; decide

/-- 1-qubit Hadamard gate over `ComplexPair DyadicQ`. -/
def cHad2 : Mat 2 2 (ComplexPair DyadicQ) := fun i j =>
  let s : ComplexPair DyadicQ := ofReal DyadicQ.invSqrt2
  if i.val = 1 ∧ j.val = 1 then -s else s

/-- 1-qubit `S† = diag(1, -i)` gate over `ComplexPair DyadicQ`. -/
def cSdag2 : Mat 2 2 (ComplexPair DyadicQ) := fun i j =>
  if i = j then (if i.val = 0 then 1 else -cImag) else 0

/-- Input-controlled local GHZ measurement unitary: `U(false) = H`, `U(true) = H · S†`. -/
def cLocalGHZGate (x : Bool) : Mat 2 2 (ComplexPair DyadicQ) :=
  if x then matMul cHad2 cSdag2 else cHad2

theorem cHad2_unitary : IsUnitaryMat cHad2 := by
  refine ⟨?_, ?_⟩ <;> (funext i j; revert i j; decide)

theorem cSdag2_unitary : IsUnitaryMat cSdag2 := by
  refine ⟨?_, ?_⟩ <;> (funext i j; revert i j; decide)

theorem cLocalGHZGate_unitary (x : Bool) : IsUnitaryMat (cLocalGHZGate x) := by
  cases x
  · exact cHad2_unitary
  · exact isUnitaryMat_mul cHad2_unitary cSdag2_unitary

/-- 3-qubit `H_0 = H ⊗ I_4` over `ComplexPair DyadicQ` (`2 * 4 = 8`). -/
def ghzH0 : Mat 8 8 (ComplexPair DyadicQ) :=
  rectMatKron cHad2 (matId 4)

/-- 3-qubit `CNOT_{0 → 1}` permutation unitary over `ComplexPair DyadicQ`. -/
def ghzCnot01 : Mat 8 8 (ComplexPair DyadicQ) := fun i j =>
  if i = ghzIdx (ghzBit0 j) (Bool.xor (ghzBit1 j) (ghzBit0 j)) (ghzBit2 j) then 1 else 0

/-- 3-qubit `CNOT_{0 → 2}` permutation unitary over `ComplexPair DyadicQ`. -/
def ghzCnot02 : Mat 8 8 (ComplexPair DyadicQ) := fun i j =>
  if i = ghzIdx (ghzBit0 j) (ghzBit1 j) (Bool.xor (ghzBit2 j) (ghzBit0 j)) then 1 else 0

theorem ghzH0_unitary : IsUnitaryMat ghzH0 :=
  isUnitaryMat_rectMatKron cHad2_unitary (isUnitaryMat_id 4)

theorem ghzCnot01_unitary : IsUnitaryMat ghzCnot01 := by
  refine ⟨?_, ?_⟩ <;> (funext i j; revert i j; decide)

theorem ghzCnot02_unitary : IsUnitaryMat ghzCnot02 := by
  refine ⟨?_, ?_⟩ <;> (funext i j; revert i j; decide)

/-- Depth-3 GHZ preparation state `CNOT_{0→2} · CNOT_{0→1} · H_0 |000⟩ = (|000⟩ + |111⟩) / √2`. -/
def ghzPrepState : CState 8 DyadicQ :=
  cMatVec ghzCnot02 (cMatVec ghzCnot01 (cMatVec ghzH0 (cStdKet (0 : Fin 8))))

theorem ghzPrepState_closed_form (idx : Fin 8) :
    ghzPrepState idx =
      if idx.val = 0 ∨ idx.val = 7 then ofReal DyadicQ.invSqrt2 else 0 := by
  revert idx; decide

theorem ghzPrepState_unit : cNormSq ghzPrepState = 1 := by
  unfold ghzPrepState
  rw [cNormSq_cMatVec_of_unitary ghzCnot02_unitary,
      cNormSq_cMatVec_of_unitary ghzCnot01_unitary,
      cNormSq_cMatVec_of_unitary ghzH0_unitary,
      cNormSq_cStdKet]

/-- Local depth-1 input-controlled measurement layer `U(x0) ⊗ (U(x1) ⊗ U(x2))` on `Fin 8`. -/
def ghzMeasureLayer (x0 x1 x2 : Bool) : Mat 8 8 (ComplexPair DyadicQ) :=
  rectMatKron (cLocalGHZGate x0) (rectMatKron (cLocalGHZGate x1) (cLocalGHZGate x2))

theorem ghzMeasureLayer_unitary (x0 x1 x2 : Bool) :
    IsUnitaryMat (ghzMeasureLayer x0 x1 x2) :=
  isUnitaryMat_rectMatKron (cLocalGHZGate_unitary x0)
    (isUnitaryMat_rectMatKron (cLocalGHZGate_unitary x1) (cLocalGHZGate_unitary x2))

/-- Final 3-qubit output state of the constant-depth Clifford GHZ circuit on input `(x0, x1, x2)`. -/
def ghzOutState (x0 x1 x2 : Bool) : CState 8 DyadicQ :=
  cMatVec (ghzMeasureLayer x0 x1 x2) ghzPrepState

theorem ghzOutState_unit (x0 x1 x2 : Bool) : cNormSq (ghzOutState x0 x1 x2) = 1 := by
  unfold ghzOutState
  rw [cNormSq_cMatVec_of_unitary (ghzMeasureLayer_unitary x0 x1 x2), ghzPrepState_unit]

/-- **Part 1 Flagship Quantum Theorem (`ghz_quantum_circuit_wins_every_valid_input_with_certainty`)**:
    For every valid GHZ input `(x0, x1, x2)` (`x0 ⊕ x1 ⊕ x2 = false`), the constant-depth
    Clifford circuit `[H_0, CNOT_{0→1}, CNOT_{0→2}, U(x0) ⊗ U(x1) ⊗ U(x2)]` assigns
    amplitude **identically `0`** to every losing outcome `(z0, z1, z2)`, and total Born
    probability **identically `1`** to winning outcomes. -/
theorem ghz_quantum_circuit_wins_every_valid_input_with_certainty
    (x0 x1 x2 : Bool) (hvalid : ValidGHZInput x0 x1 x2) :
    (∀ z0 z1 z2 : Bool, ¬ WinsGHZ x0 x1 x2 z0 z1 z2 →
      ghzOutState x0 x1 x2 (ghzIdx z0 z1 z2) = 0) ∧
    finSum (fun idx : Fin 8 =>
      if winsGHZBool x0 x1 x2 (ghzBit0 idx) (ghzBit1 idx) (ghzBit2 idx) then
        normSq (ghzOutState x0 x1 x2 idx)
      else (0 : DyadicQ)) = 1 := by
  have hzero : ∀ z0 z1 z2 : Bool, ¬ WinsGHZ x0 x1 x2 z0 z1 z2 →
      ghzOutState x0 x1 x2 (ghzIdx z0 z1 z2) = 0 := by
    intro z0 z1 z2 hnot
    unfold ValidGHZInput at hvalid
    unfold WinsGHZ at hnot
    cases x0 <;> cases x1 <;> cases x2 <;> cases z0 <;> cases z1 <;> cases z2 <;>
      first | exact absurd hvalid (by decide) | (exfalso; apply hnot; decide) | decide
  refine ⟨hzero, ?_⟩
  have hsum : finSum (fun idx : Fin 8 =>
      if winsGHZBool x0 x1 x2 (ghzBit0 idx) (ghzBit1 idx) (ghzBit2 idx) then
        normSq (ghzOutState x0 x1 x2 idx)
      else (0 : DyadicQ)) = cNormSq (ghzOutState x0 x1 x2) := by
    unfold cNormSq
    refine finSum_congr (fun idx => ?_)
    cases hw : winsGHZBool x0 x1 x2 (ghzBit0 idx) (ghzBit1 idx) (ghzBit2 idx) with
    | true => rfl
    | false =>
        have hnot : ¬ WinsGHZ x0 x1 x2 (ghzBit0 idx) (ghzBit1 idx) (ghzBit2 idx) := by
          intro h; have := (winsGHZBool_eq_true_iff _ _ _ _ _ _).mpr h; rw [hw] at this; cases this
        have hamp := hzero (ghzBit0 idx) (ghzBit1 idx) (ghzBit2 idx) hnot
        rw [ghzIdx_ghzBits] at hamp
        rw [hamp]; simp only [normSq, zero_re, zero_im, mul_zero, add_zero]; rfl
  rw [hsum, ghzOutState_unit]

/-- **Part 1 Classical Local Impossibility (`no_local_classical_strategy_wins_all_ghz`)**:
    No triple of local deterministic functions `f0, f1, f2 : Bool → Bool` can win the GHZ
    parity game on all 4 valid inputs: XORing the 4 winning equations yields `0 = 1`. -/
theorem no_local_classical_strategy_wins_all_ghz (f0 f1 f2 : Bool → Bool) :
    ¬ (∀ x0 x1 x2 : Bool, ValidGHZInput x0 x1 x2 →
      WinsGHZ x0 x1 x2 (f0 x0) (f1 x1) (f2 x2)) := by
  intro hall
  have h000 := hall false false false rfl
  have h011 := hall false true true rfl
  have h101 := hall true false true rfl
  have h110 := hall true true false rfl
  unfold WinsGHZ at h000 h011 h101 h110
  cases h00 : f0 false <;> cases h01 : f0 true <;>
  cases h10 : f1 false <;> cases h11 : f1 true <;>
  cases h20 : f2 false <;> cases h21 : f2 true <;>
  simp_all

/-- Canonical enumeration of the 4 valid GHZ input triples `(x0, x1, x2)`. -/
def ghzValidTriple : Fin 4 → Bool × Bool × Bool
  | ⟨0, _⟩ => (false, false, false)
  | ⟨1, _⟩ => (false, true, true)
  | ⟨2, _⟩ => (true, false, true)
  | ⟨3, _⟩ => (true, true, false)

theorem ghzValidTriple_valid (k : Fin 4) :
    ValidGHZInput (ghzValidTriple k).1 (ghzValidTriple k).2.1 (ghzValidTriple k).2.2 := by
  unfold ValidGHZInput; revert k; decide

/-- Number of the 4 valid GHZ inputs won by a local deterministic strategy `(f0, f1, f2)`. -/
def localGHZWinCount (f0 f1 f2 : Bool → Bool) : Nat :=
  finSum (fun k : Fin 4 =>
    let t := ghzValidTriple k
    bNat (winsGHZBool t.1 t.2.1 t.2.2 (f0 t.1) (f1 t.2.1) (f2 t.2.2)))

/-- Every local deterministic strategy wins at most `3` of the `4` valid GHZ inputs. -/
theorem local_deterministic_strategy_wins_at_most_three (f0 f1 f2 : Bool → Bool) :
    localGHZWinCount f0 f1 f2 ≤ 3 := by
  unfold localGHZWinCount
  cases h00 : f0 false <;> cases h01 : f0 true <;>
  cases h10 : f1 false <;> cases h11 : f1 true <;>
  cases h20 : f2 false <;> cases h21 : f2 true <;>
  simp [finSum, ghzValidTriple, winsGHZBool, bNat, h00, h01, h10, h11, h20, h21]

/-- **Shared-Randomness Classical Local Bound (`local_probabilistic_strategy_max_three_quarters`)**:
    Over any `LinearOrderedCommRing R`, any finite probability distribution (nonnegative weights
    `w : Fin S → R`) over local deterministic strategies achieves total weighted wins across the
    4 uniform valid GHZ inputs at most `3 * ∑ w_s` (i.e. success probability `≤ 3/4 < 1`). -/
theorem local_probabilistic_strategy_max_three_quarters {R : Type} [LinearOrderedCommRing R]
    {S : Nat} (w : Fin S → R) (hw : ∀ s : Fin S, le 0 (w s))
    (f0 f1 f2 : Fin S → Bool → Bool) :
    le (finSum (fun s : Fin S => w s * natCast (localGHZWinCount (f0 s) (f1 s) (f2 s))))
      (natCast 3 * finSum w) := by
  rw [← finSum_mul_left]
  refine finSum_le_finSum (fun s => ?_)
  rw [mul_comm (natCast 3) (w s)]
  exact mul_le_mul_of_nonneg_left (hw s)
    (natCast_le (local_deterministic_strategy_wins_at_most_three (f0 s) (f1 s) (f2 s)))

end GHZGame

/-! ### Part 2: General `n`-Qubit Hidden Linear Function (`HLF`) & Exact `100%` Quantum Solver -/

section GeneralHLF

/-- An `n`-qubit Hidden Linear Function (`HLF`) instance `(A, b)` where `A ∈ F_2^{n × n}`
    is symmetric (`A i j = A j i`) and `b ∈ F_2^n`. -/
structure HLFInstance (n : Nat) where
  A : Fin n → Fin n → Bool
  symm : ∀ i j : Fin n, A i j = A j i
  b : Fin n → Bool

/-- Kernel predicate `y ∈ ker_{F_2}(A)` (`∀ i, A_i · y = 0 (mod 2)`). -/
def InHLFKernel {n : Nat} (inst : HLFInstance n) (y : Fin n → Bool) : Prop :=
  ∀ i : Fin n, bitVecDot (inst.A i) y = false

/-- Decidable Boolean check for `InHLFKernel` (100% Choice-free via `decide`). -/
def inHLFKernelBool {n : Nat} (inst : HLFInstance n) (y : Fin n → Bool) : Bool :=
  decide (finSum (fun i : Fin n => bNat (bitVecDot (inst.A i) y)) = 0)

theorem inHLFKernelBool_eq_true_iff {n : Nat} (inst : HLFInstance n) (y : Fin n → Bool) :
    inHLFKernelBool inst y = true ↔ InHLFKernel inst y := by
  unfold inHLFKernelBool InHLFKernel
  simp only [decide_eq_true_eq]
  constructor
  · intro hsum i
    have hle : bNat (bitVecDot (inst.A i) y) ≤ finSum (fun j => bNat (bitVecDot (inst.A j) y)) := by
      have h1 : bNat (bitVecDot (inst.A i) y) =
          finSum (fun j => if j = i then bNat (bitVecDot (inst.A i) y) else 0) :=
        (finSum_nat_single i _).symm
      rw [h1]
      exact finSum_nat_le (fun j => by by_cases hji : j = i <;> simp [hji])
    rw [hsum] at hle
    cases hf : bitVecDot (inst.A i) y
    · rfl
    · rw [hf] at hle; simp [bNat] at hle
  · intro hall
    exact finSum_nat_eq_zero (fun i => by rw [hall i]; rfl)

/-- Mod-4 binary quadratic form `q(x) = (∑_i A_{ii} x_i + 2 ∑_{i < j} A_{ij} x_i x_j + 2 ∑_i b_i x_i) mod 4`. -/
def hlfQuadRaw {n : Nat} (inst : HLFInstance n) (x : Fin n → Bool) : Nat :=
  finSum (fun i : Fin n => bNat (inst.A i i && x i)) +
  2 * finSum (fun i : Fin n => finSum (fun j : Fin n =>
    if i.val < j.val then bNat (inst.A i j && x i && x j) else 0)) +
  2 * finSum (fun i : Fin n => bNat (inst.b i && x i))

def hlfQuadMod4 {n : Nat} (inst : HLFInstance n) (x : Fin n → Bool) : Nat :=
  hlfQuadRaw inst x % 4

/-- Bilinear cross-sum `∑_{i, j} A_{ij} x_i y_j` in `Nat`. -/
def hlfBilinSum {n : Nat} (inst : HLFInstance n) (x y : Fin n → Bool) : Nat :=
  finSum (fun i : Fin n => finSum (fun j : Fin n => bNat (inst.A i j && x i && y j)))

/-- Symmetry identity for `hlfBilinSum`:
    `∑_{i, j} A_{ij} x_i y_j = ∑_i A_{ii} x_i y_i + ∑_{i < j} A_{ij} (x_i y_j + y_i x_j)`. -/
theorem hlfBilinSum_eq_diag_add_upper {n : Nat} (inst : HLFInstance n) (x y : Fin n → Bool) :
    hlfBilinSum inst x y =
      finSum (fun i => bNat (inst.A i i && x i && y i)) +
      finSum (fun i => finSum (fun j =>
        if i.val < j.val then
          bNat (inst.A i j && x i && y j) + bNat (inst.A i j && y i && x j)
        else 0)) := by
  unfold hlfBilinSum
  rw [finNatSum_eq_sum_lt_eq_gt (fun i j => bNat (inst.A i j && x i && y j))]
  have hswap :
      finSum (fun i : Fin n => finSum (fun j : Fin n =>
        if j.val < i.val then bNat (inst.A i j && x i && y j) else 0)) =
      finSum (fun i : Fin n => finSum (fun j : Fin n =>
        if i.val < j.val then bNat (inst.A i j && y i && x j) else 0)) := by
    rw [finSum_nat_comm]
    refine finSum_nat_congr (fun i => finSum_nat_congr (fun j => ?_))
    by_cases h : i.val < j.val
    · simp only [h, ↓reduceIte, inst.symm j i]
      cases inst.A i j <;> cases x j <;> cases y i <;> rfl
    · simp [h]
  rw [hswap, Nat.add_assoc]
  congr 1
  rw [← finSum_nat_add]
  refine finSum_nat_congr (fun i => ?_)
  rw [← finSum_nat_add]
  refine finSum_nat_congr (fun j => ?_)
  by_cases h : i.val < j.val <;> simp [h]

/-- Exact mod-4 quadratic polarization identity for ALL `n`, ALL symmetric `A`, ALL `b`, ALL `x, y`:
    `q(x ⊕ y) ≡ q(x) + q(y) + 2 · (∑_{i, j} A_{ij} x_i y_j) (mod 4)`. -/
theorem hlfQuadMod4_xor {n : Nat} (inst : HLFInstance n) (x y : Fin n → Bool) :
    hlfQuadMod4 inst (vecXor x y) =
      (hlfQuadMod4 inst x + hlfQuadMod4 inst y + 2 * hlfBilinSum inst x y) % 4 := by
  have hdiag :
      finSum (fun i : Fin n => bNat (inst.A i i && Bool.xor (x i) (y i))) % 4 =
      (finSum (fun i : Fin n => bNat (inst.A i i && x i)) +
       finSum (fun i : Fin n => bNat (inst.A i i && y i)) +
       2 * finSum (fun i : Fin n => bNat (inst.A i i && x i && y i))) % 4 := by
    rw [← finSum_nat_mul_left, ← finSum_nat_add, ← finSum_nat_add]
    refine finSum_nat_mod_congr (fun i => ?_)
    cases inst.A i i <;> cases x i <;> cases y i <;> decide
  have hlin :
      (2 * finSum (fun i : Fin n => bNat (inst.b i && Bool.xor (x i) (y i)))) % 4 =
      (2 * finSum (fun i : Fin n => bNat (inst.b i && x i)) +
       2 * finSum (fun i : Fin n => bNat (inst.b i && y i))) % 4 := by
    rw [← finSum_nat_mul_left, ← finSum_nat_mul_left, ← finSum_nat_mul_left, ← finSum_nat_add]
    refine finSum_nat_mod_congr (fun i => ?_)
    cases inst.b i <;> cases x i <;> cases y i <;> decide
  have hedge :
      (2 * finSum (fun i : Fin n => finSum (fun j : Fin n =>
        if i.val < j.val then bNat (inst.A i j && Bool.xor (x i) (y i) && Bool.xor (x j) (y j))
        else 0))) % 4 =
      (2 * finSum (fun i : Fin n => finSum (fun j : Fin n =>
          if i.val < j.val then bNat (inst.A i j && x i && x j) else 0)) +
       2 * finSum (fun i : Fin n => finSum (fun j : Fin n =>
          if i.val < j.val then bNat (inst.A i j && y i && y j) else 0)) +
       2 * finSum (fun i : Fin n => finSum (fun j : Fin n =>
          if i.val < j.val then
            bNat (inst.A i j && x i && y j) + bNat (inst.A i j && y i && x j)
          else 0))) % 4 := by
    simp only [← finSum_nat_mul_left, ← finSum_nat_add]
    refine finSum_nat_mod_congr (fun i => finSum_nat_mod_congr (fun j => ?_))
    by_cases hlt : i.val < j.val
    · simp only [hlt, ↓reduceIte]
      cases inst.A i j <;> cases x i <;> cases y i <;> cases x j <;> cases y j <;> decide
    · simp only [hlt, ↓reduceIte, Nat.mul_zero, Nat.add_zero]
  unfold hlfQuadMod4 hlfQuadRaw vecXor
  rw [hlfBilinSum_eq_diag_add_upper, Nat.mul_add]
  omega

/-- When `y ∈ ker_{F_2}(A)`, `hlfBilinSum inst x y` is EVEN for every `x : Fin n → Bool`. -/
theorem hlfBilinSum_even_of_kernel {n : Nat} (inst : HLFInstance n)
    (x y : Fin n → Bool) (hy : InHLFKernel inst y) :
    hlfBilinSum inst x y % 2 = 0 := by
  unfold hlfBilinSum
  have hrow : ∀ i : Fin n,
      finSum (fun j : Fin n => bNat (inst.A i j && x i && y j)) % 2 = 0 % 2 := by
    intro i
    have hker := hy i
    have hmod := bgkFinXor_eq_finNatSum_mod2 (fun j : Fin n => inst.A i j && y j)
    change bNat (bitVecDot (inst.A i) y) = _ at hmod
    rw [hker] at hmod
    have hmod0 : finSum (fun j : Fin n => bNat (inst.A i j && y j)) % 2 = 0 := hmod.symm
    cases hxi : x i with
    | false =>
        rw [finSum_nat_eq_zero (fun j => by cases inst.A i j <;> cases y j <;> rfl)]
    | true =>
        have hcongr : finSum (fun j : Fin n => bNat (inst.A i j && true && y j)) =
            finSum (fun j : Fin n => bNat (inst.A i j && y j)) :=
          finSum_nat_congr (fun j => by cases inst.A i j <;> cases y j <;> rfl)
        rw [hcongr, hmod0]
  rw [finSum_nat_mod_congr (g := fun _ => 0) hrow, finSum_nat_zero]

/-- On `ker_{F_2}(A)`, `q(x ⊕ y) ≡ q(x) + q(y) (mod 4)` for every `x : Fin n → Bool`. -/
theorem hlfQuadMod4_xor_kernel {n : Nat} (inst : HLFInstance n)
    (x y : Fin n → Bool) (hy : InHLFKernel inst y) :
    hlfQuadMod4 inst (vecXor x y) = (hlfQuadMod4 inst x + hlfQuadMod4 inst y) % 4 := by
  rw [hlfQuadMod4_xor]
  have hev := hlfBilinSum_even_of_kernel inst x y hy
  omega

/-- On `ker_{F_2}(A)`, `q(y)` is always EVEN (`0` or `2` mod `4`). -/
theorem hlfQuadMod4_even_on_kernel {n : Nat} (inst : HLFInstance n)
    (y : Fin n → Bool) (hy : InHLFKernel inst y) :
    hlfQuadMod4 inst y % 2 = 0 := by
  have hev := hlfBilinSum_even_of_kernel inst y y hy
  rw [hlfBilinSum_eq_diag_add_upper] at hev
  have hdiag_eq :
      finSum (fun i : Fin n => bNat (inst.A i i && y i && y i)) =
      finSum (fun i : Fin n => bNat (inst.A i i && y i)) :=
    finSum_nat_congr (fun i => by cases inst.A i i <;> cases y i <;> rfl)
  have hup_even :
      finSum (fun i : Fin n => finSum (fun j : Fin n =>
        if i.val < j.val then
          bNat (inst.A i j && y i && y j) + bNat (inst.A i j && y i && y j)
        else 0)) % 2 = 0 := by
    have hpt : ∀ i : Fin n,
        finSum (fun j : Fin n =>
          if i.val < j.val then
            bNat (inst.A i j && y i && y j) + bNat (inst.A i j && y i && y j)
          else 0) % 2 = 0 % 2 := by
      intro i
      rw [finSum_nat_mod_congr (g := fun _ => 0) (fun j => by by_cases h : i.val < j.val <;> simp [h]; omega)]
      rw [finSum_nat_zero]
    rw [finSum_nat_mod_congr (g := fun _ => 0) hpt, finSum_nat_zero]
  rw [hdiag_eq] at hev
  unfold hlfQuadMod4 hlfQuadRaw
  omega

/-- The hidden linear functional `ℓ(y) = (q(y) / 2) mod 2` on `ker_{F_2}(A)`. -/
def hlfHiddenLinear {n : Nat} (inst : HLFInstance n) (y : Fin n → Bool) : Bool :=
  decide ((hlfQuadMod4 inst y / 2) % 2 = 1)

/-- `hlfHiddenLinear` is genuinely `F_2`-linear on `ker_{F_2}(A)`. -/
theorem hlfHiddenLinear_xor {n : Nat} (inst : HLFInstance n)
    (x y : Fin n → Bool) (hx : InHLFKernel inst x) (hy : InHLFKernel inst y) :
    hlfHiddenLinear inst (vecXor x y) =
      Bool.xor (hlfHiddenLinear inst x) (hlfHiddenLinear inst y) := by
  have hadd := hlfQuadMod4_xor_kernel inst x y hy
  have hxe := hlfQuadMod4_even_on_kernel inst x hx
  have hye := hlfQuadMod4_even_on_kernel inst y hy
  have hxb : hlfQuadMod4 inst x < 4 := Nat.mod_lt _ (by decide)
  have hyb : hlfQuadMod4 inst y < 4 := Nat.mod_lt _ (by decide)
  have hxc : hlfQuadMod4 inst x = 0 ∨ hlfQuadMod4 inst x = 2 := by omega
  have hyc : hlfQuadMod4 inst y = 0 ∨ hlfQuadMod4 inst y = 2 := by omega
  unfold hlfHiddenLinear
  rw [hadd]
  rcases hxc with h1 | h1 <;> rcases hyc with h2 | h2 <;> rw [h1, h2] <;> rfl

/-- The Hidden Linear Function (`HLF`) output relation:
    `z ∈ {0, 1}^n` solves `(A, b)` iff `z · y = ℓ(y)` for every `y ∈ ker_{F_2}(A)`. -/
def SolvesHLF {n : Nat} (inst : HLFInstance n) (z : Fin n → Bool) : Prop :=
  ∀ y : Fin n → Bool, InHLFKernel inst y → bitVecDot z y = hlfHiddenLinear inst y

/-- Constructive (Choice-free) Boolean checker for `SolvesHLF inst z`. -/
def solvesHLFBool {n : Nat} (inst : HLFInstance n) (z : Fin n → Bool) : Bool :=
  decide (finSum (fun idx : Fin (2 ^ n) =>
    let y := basisBits idx
    if inHLFKernelBool inst y && Bool.xor (bitVecDot z y) (hlfHiddenLinear inst y) then 1 else 0) = 0)

theorem solvesHLFBool_eq_true_iff {n : Nat} (inst : HLFInstance n) (z : Fin n → Bool) :
    solvesHLFBool inst z = true ↔ SolvesHLF inst z := by
  unfold solvesHLFBool SolvesHLF
  simp only [decide_eq_true_eq]
  constructor
  · intro hsum y hy
    let idx := basisIndex y
    have hle :
        (if inHLFKernelBool inst (basisBits idx) &&
            Bool.xor (bitVecDot z (basisBits idx)) (hlfHiddenLinear inst (basisBits idx)) then 1 else 0) ≤
        finSum (fun k : Fin (2 ^ n) =>
          if inHLFKernelBool inst (basisBits k) &&
            Bool.xor (bitVecDot z (basisBits k)) (hlfHiddenLinear inst (basisBits k)) then 1 else 0) := by
      have h1 := (finSum_nat_single idx
        (if inHLFKernelBool inst (basisBits idx) &&
          Bool.xor (bitVecDot z (basisBits idx)) (hlfHiddenLinear inst (basisBits idx)) then 1 else 0)).symm
      rw [h1]
      exact finSum_nat_le (fun k => by by_cases hk : k = idx <;> simp [hk])
    rw [hsum] at hle
    have hyb : basisBits idx = y := basisBits_basisIndex y
    rw [hyb, (inHLFKernelBool_eq_true_iff inst y).mpr hy] at hle
    cases hd : bitVecDot z y <;> cases hl : hlfHiddenLinear inst y <;> rw [hd, hl] at hle <;> simp at hle ⊢
  · intro hall
    refine finSum_nat_eq_zero (fun idx => ?_)
    cases hk : inHLFKernelBool inst (basisBits idx) with
    | false => rfl
    | true =>
        have hy := (inHLFKernelBool_eq_true_iff inst (basisBits idx)).mp hk
        rw [hall (basisBits idx) hy]; simp

/-- Exact fourth roots of unity `i^k` (`k mod 4`) in `ComplexPair DyadicQ`. -/
def iPow4 (k : Nat) : ComplexPair DyadicQ :=
  match k % 4 with
  | 0 => 1
  | 1 => cImag
  | 2 => -1
  | _ => -cImag

theorem iPow4_mod4 (k : Nat) : iPow4 (k % 4) = iPow4 k := by
  unfold iPow4; rw [Nat.mod_mod]

theorem iPow4_add (a b : Nat) : iPow4 (a + b) = iPow4 a * iPow4 b := by
  have ha : a % 4 < 4 := Nat.mod_lt a (by decide)
  have hb : b % 4 < 4 := Nat.mod_lt b (by decide)
  have hab : (a + b) % 4 = (a % 4 + b % 4) % 4 := Nat.add_mod a b 4
  unfold iPow4
  rw [hab]
  rcases (show a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 by omega) with ha' | ha' | ha' | ha' <;>
  rcases (show b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 by omega) with hb' | hb' | hb' | hb' <;>
  simp only [ha', hb'] <;> decide

theorem iPow4_conj_mul_self (k : Nat) : conj (iPow4 k) * iPow4 k = 1 := by
  have hk : k % 4 < 4 := Nat.mod_lt k (by decide)
  unfold iPow4
  rcases (show k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 by omega) with h | h | h | h <;>
  simp only [h] <;> decide

theorem iPow4_even_eq_sign (k : Nat) (hev : k % 2 = 0) :
    iPow4 k = if (k / 2) % 2 = 1 then -1 else 1 := by
  have hlt : k % 4 < 4 := Nat.mod_lt k (by decide)
  have hcases : k % 4 = 0 ∨ k % 4 = 2 := by omega
  have hdiv : (k / 2) % 2 = (k % 4) / 2 := by omega
  unfold iPow4
  rw [hdiv]
  rcases hcases with h | h <;> simp [h]

private theorem finSum_cast_complex {m n : Nat} (h : m = n) (f : Fin n → ComplexPair DyadicQ) :
    finSum (fun i : Fin m => f (Fin.cast h i)) = finSum f := by subst h; rfl

/-- Exact Walsh character sum over `Fin (2^n)`:
    `∑_{x ∈ F_2^n} (-1)^{x · u} = if u = 0 then 2^n else 0`. -/
theorem walsh_char_sum_complex :
    ∀ {n : Nat} (u : Fin n → Bool),
      finSum (fun idx : Fin (2 ^ n) => (cSign (bitVecDot (basisBits idx) u) : ComplexPair DyadicQ)) =
        if (∀ i : Fin n, u i = false) then ofReal (natCast (2 ^ n)) else 0
  | 0, u => by
      have hu : ∀ i : Fin 0, u i = false := fun i => Fin.elim0 i
      split
      · simp only [Nat.pow_zero, natCast_one, ofReal_one]
        show (0 : ComplexPair DyadicQ) + cSign (bitVecDot _ u) = 1
        rw [zero_add]; rfl
      · rename_i hn; exact absurd hu hn
  | n + 1, u => by
      let uTail : Fin n → Bool := fun i => u i.succ
      have hsplit :
          finSum (fun idx : Fin (2 ^ (n + 1)) => (cSign (bitVecDot (basisBits idx) u) : ComplexPair DyadicQ)) =
          finSum (fun j : Fin (2 ^ n) =>
            cSign (bitVecDot (basisBits j) uTail) +
            cSign (u 0) * cSign (bitVecDot (basisBits j) uTail)) := by
        have hcast : 2 ^ n + 2 ^ n = 2 ^ (n + 1) := by rw [Nat.pow_succ, Nat.mul_two]
        rw [← finSum_cast_complex hcast, finSum_split, ← finSum_add]
        refine finSum_congr (fun j => ?_)
        have hlo : (Fin.cast hcast (Fin.castAdd (2 ^ n) j)).val < 2 ^ n := j.isLt
        have hhi : ¬ (Fin.cast hcast (Fin.natAdd (2 ^ n) j)).val < 2 ^ n := by
          change ¬ (2 ^ n + j.val < 2 ^ n); omega
        have hb0 : basisBits (Fin.cast hcast (Fin.castAdd (2 ^ n) j)) =
            Fin.cases false (basisBits j) := by
          conv => lhs; unfold basisBits
          simp only [hlo, ↓reduceDIte]; rfl
        have hb1 : basisBits (Fin.cast hcast (Fin.natAdd (2 ^ n) j)) =
            Fin.cases true (basisBits j) := by
          conv => lhs; unfold basisBits
          simp only [hhi, ↓reduceDIte]
          have hsub : (⟨(Fin.cast hcast (Fin.natAdd (2 ^ n) j)).val - 2 ^ n,
              by change 2 ^ n + j.val - 2 ^ n < 2 ^ n; have := j.isLt; omega⟩ : Fin (2 ^ n)) = j := by
            ext; change 2 ^ n + j.val - 2 ^ n = j.val; omega
          rw [hsub]
        have hdot : ∀ (b : Bool) (v : Fin n → Bool),
            bitVecDot (Fin.cases b v) u = Bool.xor (b && u 0) (bitVecDot v uTail) := by
          intro b v; unfold bitVecDot
          exact finXor_succ_front (fun i => (Fin.cases b v : Fin (n + 1) → Bool) i && u i)
        rw [hb0, hb1, hdot false, hdot true]
        simp only [Bool.false_and, Bool.false_xor, Bool.true_and, cSign_xor]
      rw [hsplit]
      cases hu0 : u 0 with
      | true =>
          have hnot : ¬ (∀ i : Fin (n + 1), u i = false) := fun h => by
            have := h 0; rw [hu0] at this; cases this
          split
          · rename_i h; exact absurd h hnot
          · refine finSum_eq_zero (fun j => ?_)
            change cSign (bitVecDot (basisBits j) uTail) + (-1) * cSign (bitVecDot (basisBits j) uTail) = 0
            poly_ring_r
      | false =>
          have hfactor :
              finSum (fun j : Fin (2 ^ n) =>
                cSign (bitVecDot (basisBits j) uTail) +
                cSign false * cSign (bitVecDot (basisBits j) uTail)) =
              (1 + 1 : ComplexPair DyadicQ) *
                finSum (fun j : Fin (2 ^ n) => cSign (bitVecDot (basisBits j) uTail)) := by
            rw [← finSum_mul_left]
            exact finSum_congr (fun j => by change _ + 1 * _ = _; poly_ring_r)
          rw [hfactor, walsh_char_sum_complex uTail]
          by_cases ht : ∀ i : Fin n, uTail i = false
          · have hall : ∀ i : Fin (n + 1), u i = false := Fin.cases hu0 ht
            split
            · rw [Nat.pow_succ, natCast_mul, ofReal_mul,
                  show (natCast 2 : DyadicQ) = 1 + 1 by decide, ofReal_add, ofReal_one]
              poly_ring_r
            · rename_i hn; exact absurd ht hn
          · have hnot : ¬ (∀ i : Fin (n + 1), u i = false) := fun h => ht (fun i => h i.succ)
            split
            · rename_i h; exact absurd h ht
            · exact mul_zero _

/-- Normalized `n`-qubit Hadamard layer `H^{⊗n} = (1/√2)^n · [(-1)^{x·y}]` over `ComplexPair DyadicQ`. -/
def hadLayerN (n : Nat) : Mat (2 ^ n) (2 ^ n) (ComplexPair DyadicQ) :=
  fun i j => ofReal (DyadicQ.invSqrt2 ^ n) * cSign (bitVecDot (basisBits i) (basisBits j))

/-- `H^{⊗n}` is Hermitian (`(H^{⊗n})† = H^{⊗n}`). -/
theorem cAdjoint_hadLayerN (n : Nat) : cAdjoint (hadLayerN n) = hadLayerN n := by
  funext i j; simp only [cAdjoint, hadLayerN, conj_mul, conj_ofReal, cSign_conj, bitVecDot_comm]

/-- `H^{⊗n}` is unitary for every `n : Nat`. -/
theorem hadLayerN_unitary (n : Nat) : IsUnitaryMat (hadLayerN n) := by
  have hsq : matMul (hadLayerN n) (hadLayerN n) = matId (2 ^ n) := by
    funext i j; simp only [matMul, hadLayerN, matId]
    have hpull :
        finSum (fun l : Fin (2 ^ n) =>
          (ofReal (DyadicQ.invSqrt2 ^ n) * cSign (bitVecDot (basisBits i) (basisBits l))) *
          (ofReal (DyadicQ.invSqrt2 ^ n) * cSign (bitVecDot (basisBits l) (basisBits j)))) =
        ofReal ((DyadicQ.invSqrt2 ^ n) * (DyadicQ.invSqrt2 ^ n)) *
        finSum (fun l : Fin (2 ^ n) =>
          cSign (bitVecDot (basisBits l) (vecXor (basisBits i) (basisBits j)))) := by
      rw [← finSum_mul_left]
      refine finSum_congr (fun l => ?_)
      rw [bitVecDot_xor_right, cSign_xor, bitVecDot_comm (basisBits i) (basisBits l), ofReal_mul]
      poly_ring_r
    rw [hpull, walsh_char_sum_complex]
    by_cases hij : i = j
    · subst hij
      have hz : ∀ k : Fin n, vecXor (basisBits i) (basisBits i) k = false := by
        intro k; simp [vecXor, vecXor]
      split
      · rw [show (if i = i then (1 : ComplexPair DyadicQ) else 0) = 1 by simp, ← ofReal_mul]
        have hscale : (DyadicQ.invSqrt2 ^ n) * (DyadicQ.invSqrt2 ^ n) * (natCast (2 ^ n) : DyadicQ) = 1 := by
          have hsq2 : (DyadicQ.sqrt2 ^ n) * (DyadicQ.sqrt2 ^ n) = natCast (2 ^ n) := by
            rw [DyadicQ.sqrt2_pow_sq]; rfl
          have h1 := DyadicQ.sqrt2_pow_mul_invSqrt2_pow n
          rw [← hsq2]
          calc (DyadicQ.invSqrt2 ^ n) * (DyadicQ.invSqrt2 ^ n) * ((DyadicQ.sqrt2 ^ n) * (DyadicQ.sqrt2 ^ n))
              = ((DyadicQ.sqrt2 ^ n) * (DyadicQ.invSqrt2 ^ n)) *
                ((DyadicQ.sqrt2 ^ n) * (DyadicQ.invSqrt2 ^ n)) := by poly_ring_r
            _ = 1 * 1 := by rw [h1]
            _ = 1 := one_mul 1
        rw [hscale, ofReal_one]
      · rename_i hn; exact absurd hz hn
    · have hnz : ¬ (∀ k : Fin n, vecXor (basisBits i) (basisBits j) k = false) := by
        intro hall
        apply hij; apply basisBits_injective; funext k
        have hk := hall k; unfold vecXor at hk
        cases hi : basisBits i k <;> cases hj : basisBits j k <;> simp [hi, hj] at hk ⊢
      split
      · rename_i h; exact absurd h hnz
      · exact mul_zero _
  exact ⟨by rw [cAdjoint_hadLayerN]; exact hsq, by rw [cAdjoint_hadLayerN]; exact hsq⟩

/-- Any diagonal matrix with fourth-root-of-unity entries `iPow4 (e i)` is unitary. -/
private theorem isUnitaryMat_diag_iPow4 {D : Nat} (e : Fin D → Nat) :
    IsUnitaryMat (fun i j : Fin D => if i = j then iPow4 (e i) else 0) := by
  have hc0 : conj (0 : ComplexPair DyadicQ) = 0 := by ext <;> simp [neg_zero]
  refine ⟨?_, ?_⟩
  · funext i j; simp only [matMul, cAdjoint, matId]
    rw [finSum_eq_single j (fun k hkj => by simp [hkj, mul_zero])]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, iPow4_conj_mul_self]
    · simp only [hij, Ne.symm hij, ↓reduceIte, hc0, zero_mul]
  · funext i j; simp only [matMul, cAdjoint, matId]
    rw [finSum_eq_single i (fun k hki => by simp [Ne.symm hki, zero_mul])]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; rw [mul_comm, iPow4_conj_mul_self]
    · simp only [hij, Ne.symm hij, ↓reduceIte, hc0, mul_zero]

/-- Diagonal quadratic Clifford operator `U_q = diag(i^{q(x)})` over `ComplexPair DyadicQ`. -/
def diagPhaseOp {n : Nat} (inst : HLFInstance n) : Mat (2 ^ n) (2 ^ n) (ComplexPair DyadicQ) :=
  fun i j => if i = j then iPow4 (hlfQuadMod4 inst (basisBits i)) else 0

theorem diagPhaseOp_unitary {n : Nat} (inst : HLFInstance n) :
    IsUnitaryMat (diagPhaseOp inst) :=
  isUnitaryMat_diag_iPow4 (fun i => hlfQuadMod4 inst (basisBits i))

/-- Output state `|ψ_{A, b}⟩ = H^{⊗n} U_q H^{⊗n} |0^n⟩` of the `n`-qubit HLF quantum circuit. -/
def hlfQuantumState {n : Nat} (inst : HLFInstance n) : CState (2 ^ n) DyadicQ :=
  cMatVec (hadLayerN n) (cMatVec (diagPhaseOp inst) (cMatVec (hadLayerN n) (cStdKet (zeroBasis n))))

theorem hlfQuantumState_unit {n : Nat} (inst : HLFInstance n) :
    cNormSq (hlfQuantumState inst) = 1 := by
  unfold hlfQuantumState
  rw [cNormSq_cMatVec_of_unitary (hadLayerN_unitary n),
      cNormSq_cMatVec_of_unitary (diagPhaseOp_unitary inst),
      cNormSq_cMatVec_of_unitary (hadLayerN_unitary n),
      cNormSq_cStdKet]

/-- Closed-form amplitude formula:
    `⟨z | H^{⊗n} U_q H^{⊗n} |0^n⟩ = (1/2)^n ∑_{x ∈ F_2^n} (-1)^{z · x} i^{q(x)}`. -/
theorem hlfQuantumState_amp_eq {n : Nat} (inst : HLFInstance n) (z : Fin n → Bool) :
    hlfQuantumState inst (basisIndex z) =
      ofReal ((DyadicQ.invSqrt2 ^ n) * (DyadicQ.invSqrt2 ^ n)) *
      finSum (fun idx : Fin (2 ^ n) =>
        cSign (bitVecDot z (basisBits idx)) * iPow4 (hlfQuadMod4 inst (basisBits idx))) := by
  unfold hlfQuantumState
  rw [cMatVec_cStdKet]
  have h1 : ∀ k : Fin (2 ^ n),
      cMatVec (diagPhaseOp inst) (fun l => hadLayerN n l (zeroBasis n)) k =
      ofReal (DyadicQ.invSqrt2 ^ n) * iPow4 (hlfQuadMod4 inst (basisBits k)) := by
    intro k; unfold cMatVec diagPhaseOp
    rw [finSum_eq_single k (fun l hlk => by simp [Ne.symm hlk, zero_mul])]
    simp only [↓reduceIte, hadLayerN, basisBits_zeroBasis]
    have hdot0 : bitVecDot (basisBits k) (fun _ => false) = false :=
      bitVecDot_zero_right (basisBits k)
    rw [hdot0]; change _ * (_ * 1) = _; poly_ring_r
  change finSum (fun k => hadLayerN n (basisIndex z) k *
    cMatVec (diagPhaseOp inst) (fun l => hadLayerN n l (zeroBasis n)) k) = _
  rw [finSum_congr (fun k => by rw [h1 k]), ← finSum_mul_left]
  refine finSum_congr (fun k => ?_)
  simp only [hadLayerN, basisBits_basisIndex, ofReal_mul]
  poly_ring_r

/-- Basis-index XOR involution `x ↦ x ⊕ y` as an explicit permutation `Perm (2 ^ n)`. -/
def xorBasisPerm {n : Nat} (y : Fin n → Bool) : Perm (2 ^ n) where
  toFun := fun idx => basisIndex (vecXor (basisBits idx) y)
  invFun := fun idx => basisIndex (vecXor (basisBits idx) y)
  left_inv := fun idx => by rw [basisBits_basisIndex, vecXor_cancel_right, basisIndex_basisBits]
  right_inv := fun idx => by rw [basisBits_basisIndex, vecXor_cancel_right, basisIndex_basisBits]

/-- **Fundamental HLF Quantum Phase-Symmetry Theorem (`hlf_quantum_symmetry_identity`)**:
    For any `n`, any symmetric `A`, any `b`, any `y ∈ ker_{F_2}(A)`, and any output `z`,
    reindexing `x ↦ x ⊕ y` gives `ψ(z) = (-1)^{z · y ⊕ ℓ(y)} · ψ(z)`. -/
theorem hlf_quantum_symmetry_identity {n : Nat} (inst : HLFInstance n)
    (y : Fin n → Bool) (hy : InHLFKernel inst y) (z : Fin n → Bool) :
    hlfQuantumState inst (basisIndex z) =
      cSign (Bool.xor (bitVecDot z y) (hlfHiddenLinear inst y)) *
        hlfQuantumState inst (basisIndex z) := by
  rw [hlfQuantumState_amp_eq]
  have hperm := finSum_perm (xorBasisPerm y)
    (fun idx : Fin (2 ^ n) =>
      cSign (bitVecDot z (basisBits idx)) * iPow4 (hlfQuadMod4 inst (basisBits idx)))
  conv => lhs; rw [← hperm]
  have hterm : ∀ idx : Fin (2 ^ n),
      cSign (bitVecDot z (basisBits ((xorBasisPerm y).toFun idx))) *
        iPow4 (hlfQuadMod4 inst (basisBits ((xorBasisPerm y).toFun idx))) =
      cSign (Bool.xor (bitVecDot z y) (hlfHiddenLinear inst y)) *
        (cSign (bitVecDot z (basisBits idx)) * iPow4 (hlfQuadMod4 inst (basisBits idx))) := by
    intro idx
    simp only [xorBasisPerm, basisBits_basisIndex]
    rw [bitVecDot_xor_right, cSign_xor, hlfQuadMod4_xor_kernel inst (basisBits idx) y hy,
        iPow4_mod4, iPow4_add, iPow4_even_eq_sign _ (hlfQuadMod4_even_on_kernel inst y hy)]
    have hhl : (if (hlfQuadMod4 inst y / 2) % 2 = 1 then (-1 : ComplexPair DyadicQ) else 1) =
        cSign (hlfHiddenLinear inst y) := by
      unfold hlfHiddenLinear cSign
      by_cases h : (hlfQuadMod4 inst y / 2) % 2 = 1 <;> simp [h]
    rw [hhl, cSign_xor]
    poly_ring_r
  rw [finSum_congr hterm, finSum_mul_left]
  poly_ring_r

/-- Every invalid output `z` (`¬ SolvesHLF inst z`) has **exact zero** quantum amplitude. -/
theorem hlf_quantum_zero_on_invalid_output {n : Nat} (inst : HLFInstance n)
    (z : Fin n → Bool) (hbad : ¬ SolvesHLF inst z) :
    hlfQuantumState inst (basisIndex z) = 0 := by
  have hfb : solvesHLFBool inst z = false := by
    cases h : solvesHLFBool inst z
    · rfl
    · exact absurd ((solvesHLFBool_eq_true_iff inst z).mp h) hbad
  -- Extract a constructive kernel witness `y` violating `z · y = ℓ(y)` without `Classical.choice`.
  have hex : ∃ y : Fin n → Bool, InHLFKernel inst y ∧ bitVecDot z y ≠ hlfHiddenLinear inst y := by
    have hnz : finSum (fun idx : Fin (2 ^ n) =>
        if inHLFKernelBool inst (basisBits idx) &&
            Bool.xor (bitVecDot z (basisBits idx)) (hlfHiddenLinear inst (basisBits idx)) then 1 else 0) ≠ 0 := by
      unfold solvesHLFBool at hfb; simp only [decide_eq_false_iff_not] at hfb; exact hfb
    have hfind : ∀ {m : Nat} (g : Fin m → Nat), finSum g ≠ 0 → ∃ k : Fin m, g k ≠ 0 := by
      intro m g
      induction m with
      | zero => intro h; exact absurd rfl h
      | succ m ih =>
          intro h; simp only [finSum] at h
          by_cases hlast : g (Fin.last m) = 0
          · have hpre : finSum (fun i : Fin m => g i.castSucc) ≠ 0 := by omega
            obtain ⟨k, hk⟩ := ih (fun i : Fin m => g i.castSucc) hpre
            exact ⟨k.castSucc, hk⟩
          · exact ⟨Fin.last m, hlast⟩
    obtain ⟨idx, hidx⟩ := hfind _ hnz
    refine ⟨basisBits idx, ?_, ?_⟩
    · cases hk : inHLFKernelBool inst (basisBits idx)
      · simp [hk] at hidx
      · exact (inHLFKernelBool_eq_true_iff inst _).mp hk
    · intro heq; rw [heq] at hidx; simp at hidx
  obtain ⟨y, hy, hneq⟩ := hex
  have hsym := hlf_quantum_symmetry_identity inst y hy z
  have hxor : Bool.xor (bitVecDot z y) (hlfHiddenLinear inst y) = true := by
    cases hd : bitVecDot z y <;> cases hl : hlfHiddenLinear inst y
    · exact absurd (hd.trans hl.symm) hneq
    · rfl
    · rfl
    · exact absurd (hd.trans hl.symm) hneq
  rw [hxor] at hsym
  have hneg : hlfQuantumState inst (basisIndex z) = -hlfQuantumState inst (basisIndex z) := by
    simpa [cSign, neg_mul, one_mul] using hsym
  exact complexPair_eq_zero_of_eq_neg _ hneg

/-- **Part 2 Flagship Theorem (`hlf_quantum_wins_with_certainty`)**:
    For every `n : Nat` and every `HLFInstance n`, the `n`-qubit Clifford circuit
    `H^{⊗n} U_q H^{⊗n} |0^n⟩` outputs a valid HLF solution with **exact probability `1`** (`100%`). -/
theorem hlf_quantum_wins_with_certainty {n : Nat} (inst : HLFInstance n) :
    finSum (fun idx : Fin (2 ^ n) =>
      if solvesHLFBool inst (basisBits idx) then normSq (hlfQuantumState inst idx) else (0 : DyadicQ)) = 1 := by
  have heq :
      finSum (fun idx : Fin (2 ^ n) =>
        if solvesHLFBool inst (basisBits idx) then normSq (hlfQuantumState inst idx) else (0 : DyadicQ)) =
      cNormSq (hlfQuantumState inst) := by
    unfold cNormSq
    refine finSum_congr (fun idx => ?_)
    cases hs : solvesHLFBool inst (basisBits idx) with
    | true => rfl
    | false =>
        have hbad : ¬ SolvesHLF inst (basisBits idx) := fun h => by
          have := (solvesHLFBool_eq_true_iff inst (basisBits idx)).mpr h
          rw [hs] at this; cases this
        have hamp := hlf_quantum_zero_on_invalid_output inst (basisBits idx) hbad
        rw [basisIndex_basisBits] at hamp
        rw [hamp]; simp only [normSq, zero_re, zero_im, mul_zero, add_zero]; rfl
  rw [heq, hlfQuantumState_unit]

end GeneralHLF

/-! ### Part 3: 2D `L × L` Grid Geometry & Explicit Depth-6 Nearest-Neighbor `QNC^0` Factorization -/

section Grid2DQNC0

/-- A site `(row, col)` on the 2D `L × L` grid. -/
abbrev Grid2DSite (L : Nat) := Fin L × Fin L

/-- 2D nearest-neighbor adjacency on the `L × L` grid (Manhattan distance `1`). -/
def IsGridNeighbor {L : Nat} (p q : Grid2DSite L) : Prop :=
  (p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)) ∨
  (p.2 = q.2 ∧ (p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val))

theorem isGridNeighbor_symm {L : Nat} {p q : Grid2DSite L} (h : IsGridNeighbor p q) :
    IsGridNeighbor q p := by
  rcases h with ⟨hr, h1 | h2⟩ | ⟨hc, h1 | h2⟩
  · exact Or.inl ⟨hr.symm, Or.inr h1⟩
  · exact Or.inl ⟨hr.symm, Or.inl h2⟩
  · exact Or.inr ⟨hc.symm, Or.inr h1⟩
  · exact Or.inr ⟨hc.symm, Or.inl h2⟩

theorem isGridNeighbor_ne {L : Nat} {p q : Grid2DSite L} (h : IsGridNeighbor p q) : p ≠ q := by
  intro heq; subst heq
  rcases h with ⟨_, h1 | h2⟩ | ⟨_, h1 | h2⟩ <;> omega

instance instDecidableIsGridNeighbor {L : Nat} (p q : Grid2DSite L) :
    Decidable (IsGridNeighbor p q) := by
  unfold IsGridNeighbor; infer_instance

/-- An `HLFInstance (L * L)` is 2D-grid-supported if every off-diagonal nonzero entry `A_{ij}`
    connects two nearest-neighbor grid sites on the `L × L` grid. -/
def IsGridSupported (L : Nat) (inst : HLFInstance (L * L)) : Prop :=
  ∀ i j : Fin (L * L), i ≠ j → inst.A i j = true → IsGridNeighbor (finPairSplit i) (finPairSplit j)

/-- Explicit 4-edge-coloring of the 2D `L × L` grid:
    - Color `0`: horizontal even edges `(r, 2k) — (r, 2k+1)`
    - Color `1`: horizontal odd edges  `(r, 2k+1) — (r, 2k+2)`
    - Color `2`: vertical even edges   `(2k, c) — (2k+1, c)`
    - Color `3`: vertical odd edges    `(2k+1, c) — (2k+2, c)`. -/
def gridColorPartner {L : Nat} (color : Fin 4) (p : Grid2DSite L) : Option (Grid2DSite L) :=
  match color.val with
  | 0 =>
      if p.2.val % 2 = 0 then
        if h : p.2.val + 1 < L then some (p.1, ⟨p.2.val + 1, h⟩) else none
      else
        if h : 0 < p.2.val then some (p.1, ⟨p.2.val - 1, by omega⟩) else none
  | 1 =>
      if p.2.val % 2 = 1 then
        if h : p.2.val + 1 < L then some (p.1, ⟨p.2.val + 1, h⟩) else none
      else
        if h : 0 < p.2.val then some (p.1, ⟨p.2.val - 1, by omega⟩) else none
  | 2 =>
      if p.1.val % 2 = 0 then
        if h : p.1.val + 1 < L then some (⟨p.1.val + 1, h⟩, p.2) else none
      else
        if h : 0 < p.1.val then some (⟨p.1.val - 1, by omega⟩, p.2) else none
  | _ =>
      if p.1.val % 2 = 1 then
        if h : p.1.val + 1 < L then some (⟨p.1.val + 1, h⟩, p.2) else none
      else
        if h : 0 < p.1.val then some (⟨p.1.val - 1, by omega⟩, p.2) else none

/-- 1D parity-matching helper along a line of length `L`. -/
private def linePartner {L : Nat} (par : Nat) (x : Fin L) : Option (Fin L) :=
  if x.val % 2 = par then
    if h : x.val + 1 < L then some ⟨x.val + 1, h⟩ else none
  else
    if h : 0 < x.val then some ⟨x.val - 1, by omega⟩ else none

private theorem linePartner_matching {L : Nat} {par : Nat} (hpar : par < 2) {x y : Fin L}
    (h : linePartner par x = some y) :
    linePartner par y = some x ∧ (x.val + 1 = y.val ∨ y.val + 1 = x.val) := by
  unfold linePartner at h ⊢
  by_cases hx : x.val % 2 = par
  · simp only [hx, ↓reduceIte] at h
    split at h
    · cases h
      simp only [show ¬ (x.val + 1) % 2 = par by omega, ↓reduceIte,
        show 0 < x.val + 1 by omega, ↓reduceDIte, Nat.add_sub_cancel]
      exact ⟨trivial, Or.inl trivial⟩
    · cases h
  · simp only [hx, ↓reduceIte] at h
    split at h
    · cases h
      simp only [show (x.val - 1) % 2 = par by omega, ↓reduceIte,
        show x.val - 1 + 1 < L by have := x.isLt; omega, ↓reduceDIte]
      exact ⟨congrArg some (Fin.ext (by dsimp only; omega)), Or.inr (by omega)⟩
    · cases h

/-- Each color class `gridColorPartner color` is a strict 2D nearest-neighbor **matching**
    (symmetric partial involution with zero shared qubits across edges in the same layer). -/
theorem gridColorPartner_matching {L : Nat} (color : Fin 4) (p q : Grid2DSite L)
    (h : gridColorPartner color p = some q) :
    gridColorPartner color q = some p ∧ IsGridNeighbor p q := by
  have hHoriz : ∀ (par : Nat), par < 2 →
      Option.map (fun c => (p.1, c)) (linePartner par p.2) = some q →
      Option.map (fun c => (q.1, c)) (linePartner par q.2) = some p ∧ IsGridNeighbor p q := by
    intro par hpar hm
    cases hl : linePartner par p.2 with
    | none => rw [hl] at hm; cases hm
    | some c =>
        rw [hl] at hm; cases hm
        obtain ⟨hback, hadj⟩ := linePartner_matching hpar hl
        exact ⟨by simp [hback], Or.inl ⟨rfl, hadj⟩⟩
  have hVert : ∀ (par : Nat), par < 2 →
      Option.map (fun r => (r, p.2)) (linePartner par p.1) = some q →
      Option.map (fun r => (r, q.2)) (linePartner par q.1) = some p ∧ IsGridNeighbor p q := by
    intro par hpar hm
    cases hl : linePartner par p.1 with
    | none => rw [hl] at hm; cases hm
    | some r =>
        rw [hl] at hm; cases hm
        obtain ⟨hback, hadj⟩ := linePartner_matching hpar hl
        exact ⟨by simp [hback], Or.inr ⟨rfl, hadj⟩⟩
  have hc : color.val = 0 ∨ color.val = 1 ∨ color.val = 2 ∨ color.val = 3 := by
    have := color.isLt; omega
  have hEqH : ∀ (par : Nat) (s : Grid2DSite L),
      (if s.2.val % 2 = par then
        if h : s.2.val + 1 < L then some (s.1, ⟨s.2.val + 1, h⟩) else none
       else if h : 0 < s.2.val then some (s.1, ⟨s.2.val - 1, by omega⟩) else none) =
      Option.map (fun c => (s.1, c)) (linePartner par s.2) := fun par s => by
    unfold linePartner; split <;> split <;> rfl
  have hEqV : ∀ (par : Nat) (s : Grid2DSite L),
      (if s.1.val % 2 = par then
        if h : s.1.val + 1 < L then some (⟨s.1.val + 1, h⟩, s.2) else none
       else if h : 0 < s.1.val then some (⟨s.1.val - 1, by omega⟩, s.2) else none) =
      Option.map (fun r => (r, s.2)) (linePartner par s.1) := fun par s => by
    unfold linePartner; split <;> split <;> rfl
  rcases hc with hc | hc | hc | hc
  · unfold gridColorPartner at h ⊢; simp only [hc] at h ⊢; rw [hEqH] at h ⊢; exact hHoriz 0 (by decide) h
  · unfold gridColorPartner at h ⊢; simp only [hc] at h ⊢; rw [hEqH] at h ⊢; exact hHoriz 1 (by decide) h
  · unfold gridColorPartner at h ⊢; simp only [hc] at h ⊢; rw [hEqV] at h ⊢; exact hVert 0 (by decide) h
  · unfold gridColorPartner at h ⊢; simp only [hc] at h ⊢; rw [hEqV] at h ⊢; exact hVert 1 (by decide) h

/-- Directed (`i < j`) edge-color predicate on `Fin (L * L)`. -/
def isGridColorEdge {L : Nat} (color : Fin 4) (i j : Fin (L * L)) : Bool :=
  let p := finPairSplit i
  let q := finPairSplit j
  match color.val with
  | 0 => decide (p.1 = q.1 ∧ p.2.val + 1 = q.2.val ∧ p.2.val % 2 = 0)
  | 1 => decide (p.1 = q.1 ∧ p.2.val + 1 = q.2.val ∧ p.2.val % 2 = 1)
  | 2 => decide (p.2 = q.2 ∧ p.1.val + 1 = q.1.val ∧ p.1.val % 2 = 0)
  | _ => decide (p.2 = q.2 ∧ p.1.val + 1 = q.1.val ∧ p.1.val % 2 = 1)

theorem encodePair_lt_of_gridColorEdge {L : Nat} (color : Fin 4) {i j : Fin (L * L)}
    (h : isGridColorEdge color i j = true) : i.val < j.val := by
  have hi : i = finPairEncode (finPairSplit i) := (finPairEncode_split i).symm
  have hj : j = finPairEncode (finPairSplit j) := (finPairEncode_split j).symm
  have hval : i.val = (finPairSplit i).1.val * L + (finPairSplit i).2.val ∧
      j.val = (finPairSplit j).1.val * L + (finPairSplit j).2.val :=
    ⟨congrArg Fin.val hi, congrArg Fin.val hj⟩
  have hL : 0 < L := finProd_pos_right i
  have hc : color.val = 0 ∨ color.val = 1 ∨ color.val = 2 ∨ color.val = 3 := by
    have := color.isLt; omega
  unfold isGridColorEdge at h
  rcases hc with hc | hc | hc | hc
  · rw [hc] at h; simp only [decide_eq_true_eq] at h; rw [h.1] at hval; omega
  · rw [hc] at h; simp only [decide_eq_true_eq] at h; rw [h.1] at hval; omega
  · rw [hc] at h; simp only [decide_eq_true_eq] at h
    rw [h.1, ← h.2.1] at hval; rw [Nat.add_mul, Nat.one_mul] at hval; omega
  · rw [hc] at h; simp only [decide_eq_true_eq] at h
    rw [h.1, ← h.2.1] at hval; rw [Nat.add_mul, Nat.one_mul] at hval; omega

/-- Every oriented grid edge `i < j` with `IsGridNeighbor (finPairSplit i) (finPairSplit j)` belongs
    to **exactly one** of the 4 parallel matching colors. -/
theorem gridColorEdge_partition {L : Nat} {i j : Fin (L * L)}
    (hlt : i.val < j.val) (hn : IsGridNeighbor (finPairSplit i) (finPairSplit j)) :
    bNat (isGridColorEdge ⟨0, by decide⟩ i j) +
    bNat (isGridColorEdge ⟨1, by decide⟩ i j) +
    bNat (isGridColorEdge ⟨2, by decide⟩ i j) +
    bNat (isGridColorEdge ⟨3, by decide⟩ i j) = 1 := by
  have hi : i.val = (finPairSplit i).1.val * L + (finPairSplit i).2.val :=
    congrArg Fin.val (finPairEncode_split i).symm
  have hj : j.val = (finPairSplit j).1.val * L + (finPairSplit j).2.val :=
    congrArg Fin.val (finPairEncode_split j).symm
  have hL : 0 < L := finProd_pos_right i
  unfold isGridColorEdge
  rcases hn with ⟨hr, hc1 | hc2⟩ | ⟨hc, hr1 | hr2⟩
  · have hp : (finPairSplit i).2.val % 2 = 0 ∨ (finPairSplit i).2.val % 2 = 1 := by omega
    have hneq_c : (finPairSplit i).2 ≠ (finPairSplit j).2 := fun e => by rw [e] at hc1; omega
    rcases hp with h | h
    · have h0 : decide ((finPairSplit i).1 = (finPairSplit j).1 ∧ (finPairSplit i).2.val + 1 = (finPairSplit j).2.val ∧ (finPairSplit i).2.val % 2 = 0) = true :=
        decide_eq_true ⟨hr, hc1, h⟩
      have h1 : decide ((finPairSplit i).1 = (finPairSplit j).1 ∧ (finPairSplit i).2.val + 1 = (finPairSplit j).2.val ∧ (finPairSplit i).2.val % 2 = 1) = false :=
        decide_eq_false (fun t => by omega)
      have h2 : decide ((finPairSplit i).2 = (finPairSplit j).2 ∧ (finPairSplit i).1.val + 1 = (finPairSplit j).1.val ∧ (finPairSplit i).1.val % 2 = 0) = false :=
        decide_eq_false (fun t => hneq_c t.1)
      have h3 : decide ((finPairSplit i).2 = (finPairSplit j).2 ∧ (finPairSplit i).1.val + 1 = (finPairSplit j).1.val ∧ (finPairSplit i).1.val % 2 = 1) = false :=
        decide_eq_false (fun t => hneq_c t.1)
      dsimp only; rw [h0, h1, h2, h3]; rfl
    · have h0 : decide ((finPairSplit i).1 = (finPairSplit j).1 ∧ (finPairSplit i).2.val + 1 = (finPairSplit j).2.val ∧ (finPairSplit i).2.val % 2 = 0) = false :=
        decide_eq_false (fun t => by omega)
      have h1 : decide ((finPairSplit i).1 = (finPairSplit j).1 ∧ (finPairSplit i).2.val + 1 = (finPairSplit j).2.val ∧ (finPairSplit i).2.val % 2 = 1) = true :=
        decide_eq_true ⟨hr, hc1, h⟩
      have h2 : decide ((finPairSplit i).2 = (finPairSplit j).2 ∧ (finPairSplit i).1.val + 1 = (finPairSplit j).1.val ∧ (finPairSplit i).1.val % 2 = 0) = false :=
        decide_eq_false (fun t => hneq_c t.1)
      have h3 : decide ((finPairSplit i).2 = (finPairSplit j).2 ∧ (finPairSplit i).1.val + 1 = (finPairSplit j).1.val ∧ (finPairSplit i).1.val % 2 = 1) = false :=
        decide_eq_false (fun t => hneq_c t.1)
      dsimp only; rw [h0, h1, h2, h3]; rfl
  · rw [hr] at hi; omega
  · have hp : (finPairSplit i).1.val % 2 = 0 ∨ (finPairSplit i).1.val % 2 = 1 := by omega
    have hneq_r : (finPairSplit i).1 ≠ (finPairSplit j).1 := fun e => by rw [e] at hr1; omega
    rcases hp with h | h
    · have h0 : decide ((finPairSplit i).1 = (finPairSplit j).1 ∧ (finPairSplit i).2.val + 1 = (finPairSplit j).2.val ∧ (finPairSplit i).2.val % 2 = 0) = false :=
        decide_eq_false (fun t => hneq_r t.1)
      have h1 : decide ((finPairSplit i).1 = (finPairSplit j).1 ∧ (finPairSplit i).2.val + 1 = (finPairSplit j).2.val ∧ (finPairSplit i).2.val % 2 = 1) = false :=
        decide_eq_false (fun t => hneq_r t.1)
      have h2 : decide ((finPairSplit i).2 = (finPairSplit j).2 ∧ (finPairSplit i).1.val + 1 = (finPairSplit j).1.val ∧ (finPairSplit i).1.val % 2 = 0) = true :=
        decide_eq_true ⟨hc, hr1, h⟩
      have h3 : decide ((finPairSplit i).2 = (finPairSplit j).2 ∧ (finPairSplit i).1.val + 1 = (finPairSplit j).1.val ∧ (finPairSplit i).1.val % 2 = 1) = false :=
        decide_eq_false (fun t => by omega)
      dsimp only; rw [h0, h1, h2, h3]; rfl
    · have h0 : decide ((finPairSplit i).1 = (finPairSplit j).1 ∧ (finPairSplit i).2.val + 1 = (finPairSplit j).2.val ∧ (finPairSplit i).2.val % 2 = 0) = false :=
        decide_eq_false (fun t => hneq_r t.1)
      have h1 : decide ((finPairSplit i).1 = (finPairSplit j).1 ∧ (finPairSplit i).2.val + 1 = (finPairSplit j).2.val ∧ (finPairSplit i).2.val % 2 = 1) = false :=
        decide_eq_false (fun t => hneq_r t.1)
      have h2 : decide ((finPairSplit i).2 = (finPairSplit j).2 ∧ (finPairSplit i).1.val + 1 = (finPairSplit j).1.val ∧ (finPairSplit i).1.val % 2 = 0) = false :=
        decide_eq_false (fun t => by omega)
      have h3 : decide ((finPairSplit i).2 = (finPairSplit j).2 ∧ (finPairSplit i).1.val + 1 = (finPairSplit j).1.val ∧ (finPairSplit i).1.val % 2 = 1) = true :=
        decide_eq_true ⟨hc, hr1, h⟩
      dsimp only; rw [h0, h1, h2, h3]; rfl
  · rw [hc] at hi
    have : (finPairSplit i).1.val * L ≥ ((finPairSplit j).1.val + 1) * L := by
      rw [← hr2]; exact Nat.le_refl _
    rw [Nat.add_mul, Nat.one_mul] at this; omega

/-- Every oriented edge in color `c` matches `gridColorPartner c`. -/
theorem isGridColorEdge_implies_partner {L : Nat} (color : Fin 4) {i j : Fin (L * L)}
    (h : isGridColorEdge color i j = true) :
    gridColorPartner color (finPairSplit i) = some (finPairSplit j) := by
  have hc : color.val = 0 ∨ color.val = 1 ∨ color.val = 2 ∨ color.val = 3 := by
    have := color.isLt; omega
  unfold isGridColorEdge at h
  unfold gridColorPartner
  rcases hc with hc | hc | hc | hc
  · rw [hc] at h ⊢; simp only [decide_eq_true_eq] at h
    have hlt : (finPairSplit i).2.val + 1 < L := by rw [h.2.1]; exact (finPairSplit j).2.isLt
    simp only [h.2.2, ↓reduceIte, hlt, ↓reduceDIte]; congr 1; apply Prod.ext
    · exact h.1
    · exact Fin.ext h.2.1
  · rw [hc] at h ⊢; simp only [decide_eq_true_eq] at h
    have hlt : (finPairSplit i).2.val + 1 < L := by rw [h.2.1]; exact (finPairSplit j).2.isLt
    simp only [h.2.2, ↓reduceIte, hlt, ↓reduceDIte]; congr 1; apply Prod.ext
    · exact h.1
    · exact Fin.ext h.2.1
  · rw [hc] at h ⊢; simp only [decide_eq_true_eq] at h
    have hlt : (finPairSplit i).1.val + 1 < L := by rw [h.2.1]; exact (finPairSplit j).1.isLt
    simp only [h.2.2, ↓reduceIte, hlt, ↓reduceDIte]; congr 1; apply Prod.ext
    · exact Fin.ext h.2.1
    · exact h.1
  · rw [hc] at h ⊢; simp only [decide_eq_true_eq] at h
    have hlt : (finPairSplit i).1.val + 1 < L := by rw [h.2.1]; exact (finPairSplit j).1.isLt
    simp only [h.2.2, ↓reduceIte, hlt, ↓reduceDIte]; congr 1; apply Prod.ext
    · exact Fin.ext h.2.1
    · exact h.1

/-- Depth-1 single-qubit diagonal Clifford layer `⊗_v S_v^{A_{vv}} Z_v^{b_v}`. -/
def diagSingleQubitLayer {n : Nat} (inst : HLFInstance n) :
    Mat (2 ^ n) (2 ^ n) (ComplexPair DyadicQ) :=
  fun i j =>
    if i = j then
      let x := basisBits i
      iPow4 (finSum (fun v : Fin n => bNat (inst.A v v && x v)) +
        2 * finSum (fun v : Fin n => bNat (inst.b v && x v)))
    else 0

/-- Depth-1 parallel 2D nearest-neighbor `CZ` layer for edge-matching color `c ∈ {0, 1, 2, 3}`:
    executes disjoint `CZ_{p, q}^{A_{p, q}}` gates across all matched pairs of color `c`. -/
def gridColorCZLayer (L : Nat) (inst : HLFInstance (L * L)) (color : Fin 4) :
    Mat (2 ^ (L * L)) (2 ^ (L * L)) (ComplexPair DyadicQ) :=
  fun i j =>
    if i = j then
      let x := basisBits i
      iPow4 (2 * finSum (fun u : Fin (L * L) => finSum (fun v : Fin (L * L) =>
        if isGridColorEdge color u v then bNat (inst.A u v && x u && x v) else 0)))
    else 0

theorem diagSingleQubitLayer_unitary {n : Nat} (inst : HLFInstance n) :
    IsUnitaryMat (diagSingleQubitLayer inst) :=
  isUnitaryMat_diag_iPow4 (fun i =>
    finSum (fun v : Fin n => bNat (inst.A v v && basisBits i v)) +
    2 * finSum (fun v : Fin n => bNat (inst.b v && basisBits i v)))

theorem gridColorCZLayer_unitary (L : Nat) (inst : HLFInstance (L * L)) (color : Fin 4) :
    IsUnitaryMat (gridColorCZLayer L inst color) :=
  isUnitaryMat_diag_iPow4 (fun i =>
    2 * finSum (fun u : Fin (L * L) => finSum (fun v : Fin (L * L) =>
      if isGridColorEdge color u v then bNat (inst.A u v && basisBits i u && basisBits i v) else 0)))

/-- Explicit **depth-6** 2D nearest-neighbor Clifford `QNC^0` circuit unitary on `L × L` qubits:
    - Layer 1: Single-qubit `⊗_v (S^{A_{vv}} Z^{b_v} H)_v` (`diagSingleQubitLayer · hadLayerN`)
    - Layer 2: Horizontal-even nearest-neighbor `CZ` matching (`color = 0`)
    - Layer 3: Horizontal-odd nearest-neighbor `CZ` matching  (`color = 1`)
    - Layer 4: Vertical-even nearest-neighbor `CZ` matching   (`color = 2`)
    - Layer 5: Vertical-odd nearest-neighbor `CZ` matching    (`color = 3`)
    - Layer 6: Single-qubit `H^{⊗ L²}` measurement basis rotation (`hadLayerN`). -/
def depth6QNC0Mat (L : Nat) (inst : HLFInstance (L * L)) :
    Mat (2 ^ (L * L)) (2 ^ (L * L)) (ComplexPair DyadicQ) :=
  let layer1 := matMul (diagSingleQubitLayer inst) (hadLayerN (L * L))
  let layer2 := matMul (gridColorCZLayer L inst ⟨0, by decide⟩) layer1
  let layer3 := matMul (gridColorCZLayer L inst ⟨1, by decide⟩) layer2
  let layer4 := matMul (gridColorCZLayer L inst ⟨2, by decide⟩) layer3
  let layer5 := matMul (gridColorCZLayer L inst ⟨3, by decide⟩) layer4
  matMul (hadLayerN (L * L)) layer5

theorem depth6QNC0Mat_unitary (L : Nat) (inst : HLFInstance (L * L)) :
    IsUnitaryMat (depth6QNC0Mat L inst) :=
  isUnitaryMat_mul (hadLayerN_unitary _)
    (isUnitaryMat_mul (gridColorCZLayer_unitary _ _ _)
      (isUnitaryMat_mul (gridColorCZLayer_unitary _ _ _)
        (isUnitaryMat_mul (gridColorCZLayer_unitary _ _ _)
          (isUnitaryMat_mul (gridColorCZLayer_unitary _ _ _)
            (isUnitaryMat_mul (diagSingleQubitLayer_unitary _) (hadLayerN_unitary _))))))

/-- Helper: product of two diagonal `iPow4` matrices adds their exponents. -/
private theorem matMul_diag_iPow4 {D : Nat} (e1 e2 : Fin D → Nat) :
    matMul (fun i j => if i = j then iPow4 (e1 i) else 0)
           (fun i j => if i = j then iPow4 (e2 i) else 0) =
    (fun i j => if i = j then iPow4 (e1 i + e2 i) else 0) := by
  funext i j; simp only [matMul]
  rw [finSum_eq_single i (fun k hki => by simp [Ne.symm hki, zero_mul])]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, iPow4_add]
  · simp only [hij, ↓reduceIte, mul_zero]

/-- **Depth-6 2D Nearest-Neighbor Factorization Theorem (`grid_hlf_factors_depth6_qnc0`)**:
    For every `L : Nat` and every 2D-grid-supported `HLFInstance (L * L)`, the depth-6
    2D nearest-neighbor Clifford circuit `depth6QNC0Mat L inst` applied to `|0^{L²}⟩`
    produces the exact state `hlfQuantumState inst`. -/
theorem grid_hlf_factors_depth6_qnc0 (L : Nat) (inst : HLFInstance (L * L))
    (hgrid : IsGridSupported L inst) :
    cMatVec (depth6QNC0Mat L inst) (cStdKet (zeroBasis (L * L))) = hlfQuantumState inst := by
  have hdiag :
      matMul (gridColorCZLayer L inst ⟨3, by decide⟩)
        (matMul (gridColorCZLayer L inst ⟨2, by decide⟩)
          (matMul (gridColorCZLayer L inst ⟨1, by decide⟩)
            (matMul (gridColorCZLayer L inst ⟨0, by decide⟩) (diagSingleQubitLayer inst)))) =
      diagPhaseOp inst := by
    let eS : Fin (2 ^ (L * L)) → Nat := fun i =>
      finSum (fun v : Fin (L * L) => bNat (inst.A v v && basisBits i v)) +
      2 * finSum (fun v : Fin (L * L) => bNat (inst.b v && basisBits i v))
    let eC : Fin 4 → Fin (2 ^ (L * L)) → Nat := fun c i =>
      2 * finSum (fun u : Fin (L * L) => finSum (fun v : Fin (L * L) =>
        if isGridColorEdge c u v then bNat (inst.A u v && basisBits i u && basisBits i v) else 0))
    have h01 : matMul (gridColorCZLayer L inst ⟨0, by decide⟩) (diagSingleQubitLayer inst) =
        (fun i j => if i = j then iPow4 (eC ⟨0, by decide⟩ i + eS i) else 0) :=
      matMul_diag_iPow4 (eC ⟨0, by decide⟩) eS
    have h02 : matMul (gridColorCZLayer L inst ⟨1, by decide⟩)
        (matMul (gridColorCZLayer L inst ⟨0, by decide⟩) (diagSingleQubitLayer inst)) =
        (fun i j => if i = j then iPow4 (eC ⟨1, by decide⟩ i + (eC ⟨0, by decide⟩ i + eS i)) else 0) := by
      rw [h01]; exact matMul_diag_iPow4 (eC ⟨1, by decide⟩) _
    have h03 : matMul (gridColorCZLayer L inst ⟨2, by decide⟩)
        (matMul (gridColorCZLayer L inst ⟨1, by decide⟩)
          (matMul (gridColorCZLayer L inst ⟨0, by decide⟩) (diagSingleQubitLayer inst))) =
        (fun i j => if i = j then
          iPow4 (eC ⟨2, by decide⟩ i + (eC ⟨1, by decide⟩ i + (eC ⟨0, by decide⟩ i + eS i))) else 0) := by
      rw [h02]; exact matMul_diag_iPow4 (eC ⟨2, by decide⟩) _
    have h04 : matMul (gridColorCZLayer L inst ⟨3, by decide⟩)
        (matMul (gridColorCZLayer L inst ⟨2, by decide⟩)
          (matMul (gridColorCZLayer L inst ⟨1, by decide⟩)
            (matMul (gridColorCZLayer L inst ⟨0, by decide⟩) (diagSingleQubitLayer inst)))) =
        (fun i j => if i = j then
          iPow4 (eC ⟨3, by decide⟩ i + (eC ⟨2, by decide⟩ i +
            (eC ⟨1, by decide⟩ i + (eC ⟨0, by decide⟩ i + eS i)))) else 0) := by
      rw [h03]; exact matMul_diag_iPow4 (eC ⟨3, by decide⟩) _
    rw [h04]
    funext i j; simp only [diagPhaseOp]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]
      unfold hlfQuadMod4
      rw [iPow4_mod4]
      congr 1
      let x := basisBits i
      have hedge_eq :
          finSum (fun u : Fin (L * L) => finSum (fun v : Fin (L * L) =>
            if isGridColorEdge ⟨3, by decide⟩ u v then bNat (inst.A u v && x u && x v) else 0)) +
          finSum (fun u : Fin (L * L) => finSum (fun v : Fin (L * L) =>
            if isGridColorEdge ⟨2, by decide⟩ u v then bNat (inst.A u v && x u && x v) else 0)) +
          finSum (fun u : Fin (L * L) => finSum (fun v : Fin (L * L) =>
            if isGridColorEdge ⟨1, by decide⟩ u v then bNat (inst.A u v && x u && x v) else 0)) +
          finSum (fun u : Fin (L * L) => finSum (fun v : Fin (L * L) =>
            if isGridColorEdge ⟨0, by decide⟩ u v then bNat (inst.A u v && x u && x v) else 0)) =
          finSum (fun u : Fin (L * L) => finSum (fun v : Fin (L * L) =>
            if u.val < v.val then bNat (inst.A u v && x u && x v) else 0)) := by
        simp only [← finSum_nat_add]
        refine finSum_nat_congr (fun u => finSum_nat_congr (fun v => ?_))
        cases hA : inst.A u v with
        | false =>
            simp only [Bool.false_and, bNat, Bool.false_eq_true, ↓reduceIte, ite_self, Nat.add_zero]
        | true =>
            by_cases hlt : u.val < v.val
            · have hne : u ≠ v := fun e => by subst e; omega
              have hpart := gridColorEdge_partition hlt (hgrid u v hne hA)
              simp only [hlt, ↓reduceIte]
              cases c0 : isGridColorEdge ⟨0, by decide⟩ u v <;>
              cases c1 : isGridColorEdge ⟨1, by decide⟩ u v <;>
              cases c2 : isGridColorEdge ⟨2, by decide⟩ u v <;>
              cases c3 : isGridColorEdge ⟨3, by decide⟩ u v <;>
              rw [c0, c1, c2, c3] at hpart <;>
              simp only [bNat, ↓reduceIte, Bool.false_eq_true, Nat.add_zero, Nat.zero_add] at hpart ⊢ <;>
              omega
            · have hc0 : isGridColorEdge ⟨0, by decide⟩ u v = false := by
                cases h : isGridColorEdge ⟨0, by decide⟩ u v
                · rfl
                · exact absurd (encodePair_lt_of_gridColorEdge _ h) hlt
              have hc1 : isGridColorEdge ⟨1, by decide⟩ u v = false := by
                cases h : isGridColorEdge ⟨1, by decide⟩ u v
                · rfl
                · exact absurd (encodePair_lt_of_gridColorEdge _ h) hlt
              have hc2 : isGridColorEdge ⟨2, by decide⟩ u v = false := by
                cases h : isGridColorEdge ⟨2, by decide⟩ u v
                · rfl
                · exact absurd (encodePair_lt_of_gridColorEdge _ h) hlt
              have hc3 : isGridColorEdge ⟨3, by decide⟩ u v = false := by
                cases h : isGridColorEdge ⟨3, by decide⟩ u v
                · rfl
                · exact absurd (encodePair_lt_of_gridColorEdge _ h) hlt
              rw [hc0, hc1, hc2, hc3]
              simp only [hlt, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      dsimp only [eC, eS]
      dsimp only [x] at hedge_eq
      unfold hlfQuadRaw
      omega
    · simp [hij]
  have hmat : depth6QNC0Mat L inst =
      matMul (hadLayerN (L * L)) (matMul (diagPhaseOp inst) (hadLayerN (L * L))) := by
    unfold depth6QNC0Mat; dsimp only
    rw [← matMul_assoc (gridColorCZLayer L inst ⟨0, by decide⟩),
        ← matMul_assoc (gridColorCZLayer L inst ⟨1, by decide⟩),
        ← matMul_assoc (gridColorCZLayer L inst ⟨2, by decide⟩),
        ← matMul_assoc (gridColorCZLayer L inst ⟨3, by decide⟩),
        hdiag]
  rw [hmat, cMatVec_matMul, cMatVec_matMul]
  rfl

/-- **Depth-6 2D Nearest-Neighbor `QNC^0` Exact Solver (`depth6_qnc0_solves_2d_hlf_with_certainty`)**:
    For every `L : Nat` and every 2D-grid-supported `HLFInstance (L * L)`, the explicit
    depth-6 2D nearest-neighbor Clifford circuit succeeds with **exact probability `1`**. -/
theorem depth6_qnc0_solves_2d_hlf_with_certainty (L : Nat) (inst : HLFInstance (L * L))
    (hgrid : IsGridSupported L inst) :
    finSum (fun idx : Fin (2 ^ (L * L)) =>
      if solvesHLFBool inst (basisBits idx) then
        normSq (cMatVec (depth6QNC0Mat L inst) (cStdKet (zeroBasis (L * L))) idx)
      else (0 : DyadicQ)) = 1 := by
  rw [grid_hlf_factors_depth6_qnc0 L inst hgrid]
  exact hlf_quantum_wins_with_certainty inst

end Grid2DQNC0

/-! ### Part 4: 3-Quadrant Subdivided-Star Embedding of GHZ into `2D-HLF` on `(4m + 1) × (4m + 1)` -/

section Star3Embedding

/-- Grid side length `L = 4m + 1` for the 3-quadrant subdivided-star family. -/
def starL (m : Nat) : Nat := 4 * m + 1

/-- Index space `Fin m × Fin m` for each of the three disjoint `m × m` leaf boxes `Q_0, Q_1, Q_2`. -/
abbrev QBox (m : Nat) := Fin m × Fin m

/-- Center vertex `(2m, 2m)` of the 3-quadrant subdivided star on `(4m + 1) × (4m + 1)`. -/
def starCenter (m : Nat) : Grid2DSite (starL m) :=
  (⟨2 * m, by unfold starL; omega⟩, ⟨2 * m, by unfold starL; omega⟩)

/-- Top-left leaf box `Q_0`: `(2 a_0, 2 b_0)`. -/
def leaf0 (m : Nat) (q : QBox m) : Grid2DSite (starL m) :=
  (⟨2 * q.1.val, by have := q.1.isLt; unfold starL; omega⟩,
   ⟨2 * q.2.val, by have := q.2.isLt; unfold starL; omega⟩)

/-- Top-right leaf box `Q_1`: `(2 a_1, 2m + 2 + 2 b_1)`. -/
def leaf1 (m : Nat) (q : QBox m) : Grid2DSite (starL m) :=
  (⟨2 * q.1.val, by have := q.1.isLt; unfold starL; omega⟩,
   ⟨2 * m + 2 + 2 * q.2.val, by have := q.2.isLt; unfold starL; omega⟩)

/-- Bottom-right leaf box `Q_2`: `(2m + 2 + 2 a_2, 2m + 2 + 2 b_2)`. -/
def leaf2 (m : Nat) (q : QBox m) : Grid2DSite (starL m) :=
  (⟨2 * m + 2 + 2 * q.1.val, by have := q.1.isLt; unfold starL; omega⟩,
   ⟨2 * m + 2 + 2 * q.2.val, by have := q.2.isLt; unfold starL; omega⟩)

theorem leaf0_inj (m : Nat) {p q : QBox m} (h : leaf0 m p = leaf0 m q) : p = q := by
  have h1 : 2 * p.1.val = 2 * q.1.val := congrArg (fun s => s.1.val) h
  have h2 : 2 * p.2.val = 2 * q.2.val := congrArg (fun s => s.2.val) h
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem leaf1_inj (m : Nat) {p q : QBox m} (h : leaf1 m p = leaf1 m q) : p = q := by
  have h1 : 2 * p.1.val = 2 * q.1.val := congrArg (fun s => s.1.val) h
  have h2 : 2 * m + 2 + 2 * p.2.val = 2 * m + 2 + 2 * q.2.val := congrArg (fun s => s.2.val) h
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem leaf2_inj (m : Nat) {p q : QBox m} (h : leaf2 m p = leaf2 m q) : p = q := by
  have h1 : 2 * m + 2 + 2 * p.1.val = 2 * m + 2 + 2 * q.1.val := congrArg (fun s => s.1.val) h
  have h2 : 2 * m + 2 + 2 * p.2.val = 2 * m + 2 + 2 * q.2.val := congrArg (fun s => s.2.val) h
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem leaf_pairwise_ne (m : Nat) (q0 q1 q2 : QBox m) :
    leaf0 m q0 ≠ leaf1 m q1 ∧ leaf0 m q0 ≠ leaf2 m q2 ∧ leaf1 m q1 ≠ leaf2 m q2 ∧
    leaf0 m q0 ≠ starCenter m ∧ leaf1 m q1 ≠ starCenter m ∧ leaf2 m q2 ≠ starCenter m := by
  have ha0 := q0.1.isLt; have hb0 := q0.2.isLt
  have ha1 := q1.1.isLt; have hb1 := q1.2.isLt
  have ha2 := q2.1.isLt; have hb2 := q2.2.isLt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have := congrArg (fun s => s.2.val) h; dsimp [leaf0, leaf1] at this; omega
  · intro h; have := congrArg (fun s => s.1.val) h; dsimp [leaf0, leaf2] at this; omega
  · intro h; have := congrArg (fun s => s.1.val) h; dsimp [leaf1, leaf2] at this; omega
  · intro h; have := congrArg (fun s => s.1.val) h; dsimp [leaf0, starCenter] at this; omega
  · intro h; have := congrArg (fun s => s.1.val) h; dsimp [leaf1, starCenter] at this; omega
  · intro h; have := congrArg (fun s => s.1.val) h; dsimp [leaf2, starCenter] at this; omega

/-- Closed-form membership predicates for the 3 vertex-disjoint L-shaped arms (excluding center). -/
def inArm0 (m : Nat) (q0 : QBox m) (p : Grid2DSite (starL m)) : Bool :=
  decide ((p.1.val = 2 * m ∧ 2 * q0.2.val ≤ p.2.val ∧ p.2.val < 2 * m) ∨
          (p.2.val = 2 * q0.2.val ∧ 2 * q0.1.val ≤ p.1.val ∧ p.1.val < 2 * m))

def inArm1 (m : Nat) (q1 : QBox m) (p : Grid2DSite (starL m)) : Bool :=
  decide ((p.1.val = 2 * m ∧ 2 * m < p.2.val ∧ p.2.val ≤ 2 * m + 2 + 2 * q1.2.val) ∨
          (p.2.val = 2 * m + 2 + 2 * q1.2.val ∧ 2 * q1.1.val ≤ p.1.val ∧ p.1.val < 2 * m))

def inArm2 (m : Nat) (q2 : QBox m) (p : Grid2DSite (starL m)) : Bool :=
  decide ((p.2.val = 2 * m ∧ 2 * m < p.1.val ∧ p.1.val ≤ 2 * m + 2 + 2 * q2.1.val) ∨
          (p.1.val = 2 * m + 2 + 2 * q2.1.val ∧ 2 * m < p.2.val ∧ p.2.val ≤ 2 * m + 2 + 2 * q2.2.val))

theorem star3_arms_disjoint (m : Nat) (q0 q1 q2 : QBox m) (p : Grid2DSite (starL m)) :
    (p = starCenter m → inArm0 m q0 p = false ∧ inArm1 m q1 p = false ∧ inArm2 m q2 p = false) ∧
    (inArm0 m q0 p = true → inArm1 m q1 p = false ∧ inArm2 m q2 p = false) ∧
    (inArm1 m q1 p = true → inArm2 m q2 p = false) := by
  have hb0 := q0.2.isLt; have hb1 := q1.2.isLt; have ha2 := q2.1.isLt
  unfold inArm0 inArm1 inArm2 starCenter
  refine ⟨?_, ?_, ?_⟩
  · intro hp; subst hp; simp
  · intro h0; simp only [decide_eq_true_eq] at h0
    simp only [decide_eq_false_iff_not]; constructor <;> omega
  · intro h1; simp only [decide_eq_true_eq] at h1
    simp only [decide_eq_false_iff_not]; omega

/-- Horizontal unit grid edge `(r, c) — (r, c + 1)` active in the 3-quadrant star. -/
def star3HorizEdge (m : Nat) (q0 q1 q2 : QBox m) (r c : Nat) : Bool :=
  decide ((r = 2 * m ∧ 2 * q0.2.val ≤ c ∧ c < 2 * m) ∨
          (r = 2 * m ∧ 2 * m ≤ c ∧ c < 2 * m + 2 + 2 * q1.2.val) ∨
          (r = 2 * m + 2 + 2 * q2.1.val ∧ 2 * m ≤ c ∧ c < 2 * m + 2 + 2 * q2.2.val))

/-- Vertical unit grid edge `(r, c) — (r + 1, c)` active in the 3-quadrant star. -/
def star3VertEdge (m : Nat) (q0 q1 q2 : QBox m) (r c : Nat) : Bool :=
  decide ((c = 2 * q0.2.val ∧ 2 * q0.1.val ≤ r ∧ r < 2 * m) ∨
          (c = 2 * m + 2 + 2 * q1.2.val ∧ 2 * q1.1.val ≤ r ∧ r < 2 * m) ∨
          (c = 2 * m ∧ 2 * m ≤ r ∧ r < 2 * m + 2 + 2 * q2.1.val))

/-- Symmetric 2D nearest-neighbor edge predicate of the 3-quadrant subdivided star. -/
def star3Edge (m : Nat) (q0 q1 q2 : QBox m) (p q : Grid2DSite (starL m)) : Bool :=
  (decide (p.1 = q.1 ∧ p.2.val + 1 = q.2.val) && star3HorizEdge m q0 q1 q2 p.1.val p.2.val) ||
  (decide (p.1 = q.1 ∧ q.2.val + 1 = p.2.val) && star3HorizEdge m q0 q1 q2 q.1.val q.2.val) ||
  (decide (p.2 = q.2 ∧ p.1.val + 1 = q.1.val) && star3VertEdge m q0 q1 q2 p.1.val p.2.val) ||
  (decide (p.2 = q.2 ∧ q.1.val + 1 = p.1.val) && star3VertEdge m q0 q1 q2 q.1.val q.2.val)

theorem star3Edge_symm (m : Nat) (q0 q1 q2 : QBox m) (p q : Grid2DSite (starL m)) :
    star3Edge m q0 q1 q2 p q = star3Edge m q0 q1 q2 q p := by
  unfold star3Edge
  have h1 : decide (p.1 = q.1 ∧ p.2.val + 1 = q.2.val) = decide (q.1 = p.1 ∧ p.2.val + 1 = q.2.val) := by
    by_cases h : p.1 = q.1
    · simp [h]
    · simp [h, Ne.symm h]
  have h2 : decide (p.1 = q.1 ∧ q.2.val + 1 = p.2.val) = decide (q.1 = p.1 ∧ q.2.val + 1 = p.2.val) := by
    by_cases h : p.1 = q.1
    · simp [h]
    · simp [h, Ne.symm h]
  have h3 : decide (p.2 = q.2 ∧ p.1.val + 1 = q.1.val) = decide (q.2 = p.2 ∧ p.1.val + 1 = q.1.val) := by
    by_cases h : p.2 = q.2
    · simp [h]
    · simp [h, Ne.symm h]
  have h4 : decide (p.2 = q.2 ∧ q.1.val + 1 = p.1.val) = decide (q.2 = p.2 ∧ q.1.val + 1 = p.1.val) := by
    by_cases h : p.2 = q.2
    · simp [h]
    · simp [h, Ne.symm h]
  rw [h1, h2, h3, h4]
  generalize (decide (q.1 = p.1 ∧ p.2.val + 1 = q.2.val) && star3HorizEdge m q0 q1 q2 p.1.val p.2.val) = a
  generalize (decide (q.1 = p.1 ∧ q.2.val + 1 = p.2.val) && star3HorizEdge m q0 q1 q2 q.1.val q.2.val) = b
  generalize (decide (q.2 = p.2 ∧ p.1.val + 1 = q.1.val) && star3VertEdge m q0 q1 q2 p.1.val p.2.val) = c
  generalize (decide (q.2 = p.2 ∧ q.1.val + 1 = p.1.val) && star3VertEdge m q0 q1 q2 q.1.val q.2.val) = d
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem star3Edge_isGridNeighbor (m : Nat) (q0 q1 q2 : QBox m) {p q : Grid2DSite (starL m)}
    (h : star3Edge m q0 q1 q2 p q = true) : IsGridNeighbor p q := by
  unfold star3Edge at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with (((⟨⟨h1, h2⟩, _⟩ | ⟨⟨h1, h2⟩, _⟩) | ⟨⟨h1, h2⟩, _⟩) | ⟨⟨h1, h2⟩, _⟩)
  · exact Or.inl ⟨h1, Or.inl h2⟩
  · exact Or.inl ⟨h1, Or.inr h2⟩
  · exact Or.inr ⟨h1, Or.inl h2⟩
  · exact Or.inr ⟨h1, Or.inr h2⟩

/-- Diagonal bits of the 3-quadrant star HLF instance: `x_0` at `leaf0`, `x_1` at `leaf1`,
    `x_2` at `leaf2`, and `false` elsewhere. -/
def star3Diag (m : Nat) (q0 q1 q2 : QBox m) (x0 x1 x2 : Bool) (p : Grid2DSite (starL m)) : Bool :=
  if p = leaf0 m q0 then x0
  else if p = leaf1 m q1 then x1
  else if p = leaf2 m q2 then x2
  else false

/-- Explicit 2D-grid-supported `HLFInstance ((4m + 1) * (4m + 1))` embedding the 3-partite GHZ game. -/
def star3HLF (m : Nat) (q0 q1 q2 : QBox m) (x0 x1 x2 : Bool) :
    HLFInstance (starL m * starL m) where
  A := fun i j =>
    if i = j then star3Diag m q0 q1 q2 x0 x1 x2 (finPairSplit i)
    else star3Edge m q0 q1 q2 (finPairSplit i) (finPairSplit j)
  symm := fun i j => by
    by_cases h : i = j
    · subst h; simp
    · simp only [h, Ne.symm h, ↓reduceIte]; exact star3Edge_symm m q0 q1 q2 _ _
  b := fun _ => false

theorem star3HLF_gridSupported (m : Nat) (q0 q1 q2 : QBox m) (x0 x1 x2 : Bool) :
    IsGridSupported (starL m) (star3HLF m q0 q1 q2 x0 x1 x2) := by
  intro i j hne hA
  unfold star3HLF at hA
  simp only [hne, ↓reduceIte] at hA
  exact star3Edge_isGridNeighbor m q0 q1 q2 hA

/-- Explicit kernel vector `y*(x0, x1, x2)` supported on the 3-quadrant subdivided star:
    `1` at center and all even-parity arm vertices, `x_k` at odd-parity vertices of arm `k`. -/
def star3KernelSite (m : Nat) (q0 q1 q2 : QBox m) (x0 x1 x2 : Bool)
    (p : Grid2DSite (starL m)) : Bool :=
  let isOdd : Bool := decide ((p.1.val + p.2.val) % 2 = 1)
  if p = starCenter m then true
  else if inArm0 m q0 p then (if isOdd then x0 else true)
  else if inArm1 m q1 p then (if isOdd then x1 else true)
  else if inArm2 m q2 p then (if isOdd then x2 else true)
  else false

def star3Kernel (m : Nat) (q0 q1 q2 : QBox m) (x0 x1 x2 : Bool) :
    Fin (starL m * starL m) → Bool :=
  fun i => star3KernelSite m q0 q1 q2 x0 x1 x2 (finPairSplit i)

/-- Helper: collapsing a grid-wide `finXor` supported within the 5-point von Neumann stencil
    `{p, left, right, up, down}` to the XOR of those at most 5 sites. -/
private theorem bgkFinXor_stencil5 {L : Nat} (p : Grid2DSite L) (f : Grid2DSite L → Bool)
    (hsupp : ∀ q : Grid2DSite L, q ≠ p → ¬ IsGridNeighbor p q → f q = false) :
    finXor (fun j : Fin (L * L) => f (finPairSplit j)) =
      Bool.xor (f p)
        (Bool.xor
          (Bool.xor (if h : 0 < p.2.val then f (p.1, ⟨p.2.val - 1, by have := p.2.isLt; omega⟩) else false)
                    (if h : p.2.val + 1 < L then f (p.1, ⟨p.2.val + 1, h⟩) else false))
          (Bool.xor (if h : 0 < p.1.val then f (⟨p.1.val - 1, by have := p.1.isLt; omega⟩, p.2) else false)
                    (if h : p.1.val + 1 < L then f (⟨p.1.val + 1, h⟩, p.2) else false))) := by
  let o0 : Option (Grid2DSite L) := some p
  let oL : Option (Grid2DSite L) :=
    if h : 0 < p.2.val then some (p.1, ⟨p.2.val - 1, by have := p.2.isLt; omega⟩) else none
  let oR : Option (Grid2DSite L) :=
    if h : p.2.val + 1 < L then some (p.1, ⟨p.2.val + 1, h⟩) else none
  let oU : Option (Grid2DSite L) :=
    if h : 0 < p.1.val then some (⟨p.1.val - 1, by have := p.1.isLt; omega⟩, p.2) else none
  let oD : Option (Grid2DSite L) :=
    if h : p.1.val + 1 < L then some (⟨p.1.val + 1, h⟩, p.2) else none
  let ind (o : Option (Grid2DSite L)) (j : Fin (L * L)) : Bool :=
    match o with | some s => if j = finPairEncode s then f s else false | none => false
  have hfinInd : ∀ o, finXor (ind o) = match o with | some s => f s | none => false := by
    intro o; cases o with | none => exact finXor_false | some s => exact finXor_single _ _
  have hind_eq : ∀ (o : Option (Grid2DSite L)) (j : Fin (L * L)),
      ind o j = if o = some (finPairSplit j) then f (finPairSplit j) else false := by
    intro o j; cases o with
    | none => rfl
    | some s =>
        dsimp only [ind]
        by_cases h : j = finPairEncode s
        · subst h; simp [finPairSplit_encode]
        · have hne : some s ≠ some (finPairSplit j) := fun e => by
            cases e; exact h (finPairEncode_split j).symm
          simp [h, hne]
  have hpt : ∀ j : Fin (L * L),
      f (finPairSplit j) =
        Bool.xor (ind o0 j) (Bool.xor (Bool.xor (ind oL j) (ind oR j)) (Bool.xor (ind oU j) (ind oD j))) := by
    intro j
    rw [hind_eq o0, hind_eq oL, hind_eq oR, hind_eq oU, hind_eq oD]
    generalize finPairSplit j = q
    have hEqL : (oL = some q) ↔ (q.1 = p.1 ∧ q.2.val + 1 = p.2.val) := by
      dsimp only [oL]; constructor
      · split
        · intro h; cases h; exact ⟨rfl, by dsimp; omega⟩
        · intro h; cases h
      · rintro ⟨hr, hc⟩
        have hpos : 0 < p.2.val := by omega
        simp only [hpos, ↓reduceDIte]
        exact congrArg some (Prod.ext hr.symm (Fin.ext (by dsimp; omega)))
    have hEqR : (oR = some q) ↔ (q.1 = p.1 ∧ p.2.val + 1 = q.2.val) := by
      dsimp only [oR]; constructor
      · split
        · intro h; cases h; exact ⟨rfl, rfl⟩
        · intro h; cases h
      · rintro ⟨hr, hc⟩
        have hlt : p.2.val + 1 < L := by rw [hc]; exact q.2.isLt
        simp only [hlt, ↓reduceDIte]
        exact congrArg some (Prod.ext hr.symm (Fin.ext hc))
    have hEqU : (oU = some q) ↔ (q.2 = p.2 ∧ q.1.val + 1 = p.1.val) := by
      dsimp only [oU]; constructor
      · split
        · intro h; cases h; exact ⟨rfl, by dsimp; omega⟩
        · intro h; cases h
      · rintro ⟨hc, hr⟩
        have hpos : 0 < p.1.val := by omega
        simp only [hpos, ↓reduceDIte]
        exact congrArg some (Prod.ext (Fin.ext (by dsimp; omega)) hc.symm)
    have hEqD : (oD = some q) ↔ (q.2 = p.2 ∧ p.1.val + 1 = q.1.val) := by
      dsimp only [oD]; constructor
      · split
        · intro h; cases h; exact ⟨rfl, rfl⟩
        · intro h; cases h
      · rintro ⟨hc, hr⟩
        have hlt : p.1.val + 1 < L := by rw [hr]; exact q.1.isLt
        simp only [hlt, ↓reduceDIte]
        exact congrArg some (Prod.ext (Fin.ext hr) hc.symm)
    have hEq0 : (o0 = some q) ↔ q = p :=
      ⟨fun h => (Option.some.inj h).symm, fun h => by subst h; rfl⟩
    by_cases h0 : o0 = some q
    · have hqp := hEq0.mp h0; subst hqp
      have hnL : ¬ oL = some q := fun h => by have := (hEqL.mp h).2; omega
      have hnR : ¬ oR = some q := fun h => by have := (hEqR.mp h).2; omega
      have hnU : ¬ oU = some q := fun h => by have := (hEqU.mp h).2; omega
      have hnD : ¬ oD = some q := fun h => by have := (hEqD.mp h).2; omega
      simp [h0, hnL, hnR, hnU, hnD]
    · by_cases hL : oL = some q
      · obtain ⟨hr, hc⟩ := hEqL.mp hL
        have hnR : ¬ oR = some q := fun h => by have := (hEqR.mp h).2; omega
        have hnU : ¬ oU = some q := fun h => by have := congrArg Fin.val (hEqU.mp h).1; omega
        have hnD : ¬ oD = some q := fun h => by have := congrArg Fin.val (hEqD.mp h).1; omega
        simp [h0, hL, hnR, hnU, hnD]
      · by_cases hR : oR = some q
        · obtain ⟨hr, hc⟩ := hEqR.mp hR
          have hnU : ¬ oU = some q := fun h => by have := congrArg Fin.val (hEqU.mp h).1; omega
          have hnD : ¬ oD = some q := fun h => by have := congrArg Fin.val (hEqD.mp h).1; omega
          simp [h0, hL, hR, hnU, hnD]
        · by_cases hU : oU = some q
          · obtain ⟨hc, hr⟩ := hEqU.mp hU
            have hnD : ¬ oD = some q := fun h => by have := (hEqD.mp h).2; omega
            simp [h0, hL, hR, hU, hnD]
          · by_cases hD : oD = some q
            · simp [h0, hL, hR, hU, hD]
            · have hqp : q ≠ p := mt hEq0.mpr h0
              have hnb : ¬ IsGridNeighbor p q := by
                rintro (⟨hr, h1 | h2⟩ | ⟨hc, h1 | h2⟩)
                · exact hR (hEqR.mpr ⟨hr.symm, h1⟩)
                · exact hL (hEqL.mpr ⟨hr.symm, h2⟩)
                · exact hD (hEqD.mpr ⟨hc.symm, h1⟩)
                · exact hU (hEqU.mpr ⟨hc.symm, h2⟩)
              simp [h0, hL, hR, hU, hD, hsupp q hqp hnb]
  rw [finXor_congr hpt, finXor_xor, finXor_xor, finXor_xor, finXor_xor,
    hfinInd o0, hfinInd oL, hfinInd oR, hfinInd oU, hfinInd oD]
  dsimp only [o0, oL, oR, oU, oD]
  by_cases h1 : 0 < p.2.val <;> by_cases h2 : p.2.val + 1 < L <;>
    by_cases h3 : 0 < p.1.val <;> by_cases h4 : p.1.val + 1 < L <;>
    simp [h1, h2, h3, h4]

/-- 1D segment mod-2 incidence: an interval `[a, b)` of edges (`a < b < L`) contributes odd
    incidence degree at `x < L` iff `x = a` or `x = b`. -/
private theorem seg_deg_mod2 (a b x L : Nat) (hab : a < b) (hb : b < L) (hx : x < L) :
    Bool.xor (if 0 < x then decide (a ≤ x - 1 ∧ x - 1 < b) else false)
             (if x + 1 < L then decide (a ≤ x ∧ x < b) else false) =
      Bool.xor (decide (x = a)) (decide (x = b)) := by
  by_cases hlt : x < a
  · have hL : (if 0 < x then decide (a ≤ x - 1 ∧ x - 1 < b) else false) = false := by
      by_cases hp : 0 < x
      · rw [ite_eq_left hp]; exact decide_eq_false (fun ⟨h1, _⟩ => by omega)
      · rw [ite_eq_right hp]
    have hR : (if x + 1 < L then decide (a ≤ x ∧ x < b) else false) = false := by
      by_cases hp : x + 1 < L
      · rw [ite_eq_left hp]; exact decide_eq_false (fun ⟨h1, _⟩ => by omega)
      · rw [ite_eq_right hp]
    rw [hL, hR, decide_eq_false (by omega), decide_eq_false (by omega)]
  · by_cases hea : x = a
    · subst hea
      have hL : (if 0 < x then decide (x ≤ x - 1 ∧ x - 1 < b) else false) = false := by
        by_cases hp : 0 < x
        · rw [ite_eq_left hp]; exact decide_eq_false (fun ⟨h1, _⟩ => by omega)
        · rw [ite_eq_right hp]
      have hR : (if x + 1 < L then decide (x ≤ x ∧ x < b) else false) = true := by
        rw [ite_eq_left (by omega)]; exact decide_eq_true ⟨Nat.le_refl _, hab⟩
      rw [hL, hR, decide_eq_true rfl, decide_eq_false (by omega)]; rfl
    · by_cases hxb : x < b
      · have hL : (if 0 < x then decide (a ≤ x - 1 ∧ x - 1 < b) else false) = true := by
          rw [ite_eq_left (by omega)]; exact decide_eq_true ⟨by omega, by omega⟩
        have hR : (if x + 1 < L then decide (a ≤ x ∧ x < b) else false) = true := by
          rw [ite_eq_left (by omega)]; exact decide_eq_true ⟨by omega, hxb⟩
        rw [hL, hR, decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
      · by_cases heb : x = b
        · subst heb
          have hL : (if 0 < x then decide (a ≤ x - 1 ∧ x - 1 < x) else false) = true := by
            rw [ite_eq_left (by omega)]; exact decide_eq_true ⟨by omega, by omega⟩
          have hR : (if x + 1 < L then decide (a ≤ x ∧ x < x) else false) = false := by
            by_cases hp : x + 1 < L
            · rw [ite_eq_left hp]; exact decide_eq_false (fun ⟨_, h2⟩ => by omega)
            · rw [ite_eq_right hp]
          rw [hL, hR, decide_eq_false (by omega), decide_eq_true rfl]; rfl
        · have hL : (if 0 < x then decide (a ≤ x - 1 ∧ x - 1 < b) else false) = false := by
            by_cases hp : 0 < x
            · rw [ite_eq_left hp]; exact decide_eq_false (fun ⟨_, h2⟩ => by omega)
            · rw [ite_eq_right hp]
          have hR : (if x + 1 < L then decide (a ≤ x ∧ x < b) else false) = false := by
            by_cases hp : x + 1 < L
            · rw [ite_eq_left hp]; exact decide_eq_false (fun ⟨_, h2⟩ => by omega)
            · rw [ite_eq_right hp]
          rw [hL, hR, decide_eq_false (by omega), decide_eq_false (by omega)]

/-- Per-arm L-path data (`arm : Fin 3`) factoring endpoint closure and mod-2 boundary degree
    identically across all three arms of `star3HLF`. -/
private def star3ArmIn (m : Nat) (q0 q1 q2 : QBox m) : Fin 3 → Grid2DSite (starL m) → Bool
  | ⟨0, _⟩ => inArm0 m q0
  | ⟨1, _⟩ => inArm1 m q1
  | ⟨2, _⟩ => inArm2 m q2

private def star3ArmLeaf (m : Nat) (q0 q1 q2 : QBox m) : Fin 3 → Grid2DSite (starL m)
  | ⟨0, _⟩ => leaf0 m q0
  | ⟨1, _⟩ => leaf1 m q1
  | ⟨2, _⟩ => leaf2 m q2

private def star3ArmH (m : Nat) (q0 q1 q2 : QBox m) : Fin 3 → Nat → Nat → Bool
  | ⟨0, _⟩, r, c => decide (r = 2 * m ∧ 2 * q0.2.val ≤ c ∧ c < 2 * m)
  | ⟨1, _⟩, r, c => decide (r = 2 * m ∧ 2 * m ≤ c ∧ c < 2 * m + 2 + 2 * q1.2.val)
  | ⟨2, _⟩, r, c => decide (r = 2 * m + 2 + 2 * q2.1.val ∧ 2 * m ≤ c ∧ c < 2 * m + 2 + 2 * q2.2.val)

private def star3ArmV (m : Nat) (q0 q1 q2 : QBox m) : Fin 3 → Nat → Nat → Bool
  | ⟨0, _⟩, r, c => decide (c = 2 * q0.2.val ∧ 2 * q0.1.val ≤ r ∧ r < 2 * m)
  | ⟨1, _⟩, r, c => decide (c = 2 * m + 2 + 2 * q1.2.val ∧ 2 * q1.1.val ≤ r ∧ r < 2 * m)
  | ⟨2, _⟩, r, c => decide (c = 2 * m ∧ 2 * m ≤ r ∧ r < 2 * m + 2 + 2 * q2.1.val)

private theorem star3Arm_endpoint_mem (m : Nat) (q0 q1 q2 : QBox m) (k : Fin 3) :
    (∀ (p : Grid2DSite (starL m)) (h : p.2.val + 1 < starL m),
      star3ArmH m q0 q1 q2 k p.1.val p.2.val = true →
      (p = starCenter m ∨ star3ArmIn m q0 q1 q2 k p = true) ∧
      ((p.1, ⟨p.2.val + 1, h⟩) = starCenter m ∨
        star3ArmIn m q0 q1 q2 k (p.1, ⟨p.2.val + 1, h⟩) = true)) ∧
    (∀ (p : Grid2DSite (starL m)) (h : p.1.val + 1 < starL m),
      star3ArmV m q0 q1 q2 k p.1.val p.2.val = true →
      (p = starCenter m ∨ star3ArmIn m q0 q1 q2 k p = true) ∧
      ((⟨p.1.val + 1, h⟩, p.2) = starCenter m ∨
        star3ArmIn m q0 q1 q2 k (⟨p.1.val + 1, h⟩, p.2) = true)) := by
  have h01 := q0.1.isLt; have h02 := q0.2.isLt
  have h11 := q1.1.isLt; have h12 := q1.2.isLt
  have h21 := q2.1.isLt; have h22 := q2.2.isLt
  have mkC : ∀ (s : Grid2DSite (starL m)), s.1.val = 2 * m → s.2.val = 2 * m → s = starCenter m :=
    fun s h1 h2 => Prod.ext (Fin.ext h1) (Fin.ext h2)
  rcases k with ⟨k, hk⟩
  match k with
  | 0 =>
      refine ⟨fun p h he => ?_, fun p h he => ?_⟩
      · simp only [star3ArmH, decide_eq_true_eq] at he
        refine ⟨Or.inr (by unfold star3ArmIn inArm0; simp only [decide_eq_true_eq]; left; exact he), ?_⟩
        by_cases h2 : p.2.val + 1 = 2 * m
        · exact Or.inl (mkC _ he.1 h2)
        · exact Or.inr (by unfold star3ArmIn inArm0; simp only [decide_eq_true_eq]; left; exact ⟨he.1, by omega, by omega⟩)
      · simp only [star3ArmV, decide_eq_true_eq] at he
        refine ⟨Or.inr (by unfold star3ArmIn inArm0; simp only [decide_eq_true_eq]; right; exact he),
          Or.inr (by unfold star3ArmIn inArm0; simp only [decide_eq_true_eq]
                     by_cases h2 : p.1.val + 1 = 2 * m
                     · left; exact ⟨by omega, by omega, by omega⟩
                     · right; exact ⟨by omega, by omega, by omega⟩)⟩
  | 1 =>
      refine ⟨fun p h he => ?_, fun p h he => ?_⟩
      · simp only [star3ArmH, decide_eq_true_eq] at he
        refine ⟨?_, Or.inr (by unfold star3ArmIn inArm1; simp only [decide_eq_true_eq]; left; exact ⟨he.1, by omega, by omega⟩)⟩
        by_cases h2 : p.2.val = 2 * m
        · exact Or.inl (mkC _ he.1 h2)
        · exact Or.inr (by unfold star3ArmIn inArm1; simp only [decide_eq_true_eq]; left; exact ⟨he.1, by omega, by omega⟩)
      · simp only [star3ArmV, decide_eq_true_eq] at he
        refine ⟨Or.inr (by unfold star3ArmIn inArm1; simp only [decide_eq_true_eq]; right; exact he),
          Or.inr (by unfold star3ArmIn inArm1; simp only [decide_eq_true_eq]
                     by_cases h2 : p.1.val + 1 = 2 * m
                     · left; exact ⟨by omega, by omega, by omega⟩
                     · right; exact ⟨by omega, by omega, by omega⟩)⟩
  | 2 =>
      refine ⟨fun p h he => ?_, fun p h he => ?_⟩
      · simp only [star3ArmH, decide_eq_true_eq] at he
        refine ⟨Or.inr (by unfold star3ArmIn inArm2; simp only [decide_eq_true_eq]
                           by_cases h2 : p.2.val = 2 * m
                           · left; exact ⟨by omega, by omega, by omega⟩
                           · right; exact ⟨by omega, by omega, by omega⟩),
          Or.inr (by unfold star3ArmIn inArm2; simp only [decide_eq_true_eq]; right; exact ⟨he.1, by omega, by omega⟩)⟩
      · simp only [star3ArmV, decide_eq_true_eq] at he
        refine ⟨?_, Or.inr (by unfold star3ArmIn inArm2; simp only [decide_eq_true_eq]; left; exact ⟨he.1, by omega, by omega⟩)⟩
        by_cases h2 : p.1.val = 2 * m
        · exact Or.inl (mkC _ h2 he.1)
        · exact Or.inr (by unfold star3ArmIn inArm2; simp only [decide_eq_true_eq]; left; exact ⟨he.1, by omega, by omega⟩)

private theorem star3Arm_deg_mod2 (m : Nat) (q0 q1 q2 : QBox m) (k : Fin 3)
    (p : Grid2DSite (starL m)) :
    Bool.xor
      (Bool.xor
        (if 0 < p.2.val then star3ArmH m q0 q1 q2 k p.1.val (p.2.val - 1) else false)
        (if p.2.val + 1 < starL m then star3ArmH m q0 q1 q2 k p.1.val p.2.val else false))
      (Bool.xor
        (if 0 < p.1.val then star3ArmV m q0 q1 q2 k (p.1.val - 1) p.2.val else false)
        (if p.1.val + 1 < starL m then star3ArmV m q0 q1 q2 k p.1.val p.2.val else false)) =
      Bool.xor (decide (p = star3ArmLeaf m q0 q1 q2 k)) (decide (p = starCenter m)) := by
  have h01 := q0.1.isLt; have h02 := q0.2.isLt
  have h11 := q1.1.isLt; have h12 := q1.2.isLt
  have h21 := q2.1.isLt; have h22 := q2.2.isLt
  have hpr := p.1.isLt; have hpc := p.2.isLt
  have hL : starL m = 4 * m + 1 := rfl
  have hSegWrap : ∀ (eqCond : Prop) [Decidable eqCond] (a b x L : Nat),
      a < b → b < L → x < L →
      Bool.xor (if 0 < x then decide (eqCond ∧ a ≤ x - 1 ∧ x - 1 < b) else false)
               (if x + 1 < L then decide (eqCond ∧ a ≤ x ∧ x < b) else false) =
        Bool.xor (decide (eqCond ∧ x = a)) (decide (eqCond ∧ x = b)) := by
    intro eqCond _ a b x L hab hb hx
    by_cases h : eqCond
    · simp only [h, true_and]; exact seg_deg_mod2 a b x L hab hb hx
    · simp [h]
  have hSiteEq : ∀ (r0 c0 : Nat) (hr : r0 < starL m) (hc : c0 < starL m),
      decide (p.1.val = r0 ∧ p.2.val = c0) = decide (p = (⟨r0, hr⟩, ⟨c0, hc⟩)) := fun r0 c0 hr hc => by
    by_cases h : p.1.val = r0 ∧ p.2.val = c0
    · have hp : p = (⟨r0, hr⟩, ⟨c0, hc⟩) := Prod.ext (Fin.ext h.1) (Fin.ext h.2)
      simp [hp]
    · have hp : p ≠ (⟨r0, hr⟩, ⟨c0, hc⟩) := fun e =>
        h ⟨congrArg (fun s => s.1.val) e, congrArg (fun s => s.2.val) e⟩
      simp [h, hp]
  have hSiteEqSwap : ∀ (r0 c0 : Nat) (hr : r0 < starL m) (hc : c0 < starL m),
      decide (p.2.val = c0 ∧ p.1.val = r0) = decide (p = (⟨r0, hr⟩, ⟨c0, hc⟩)) := fun r0 c0 hr hc => by
    rw [show decide (p.2.val = c0 ∧ p.1.val = r0) = decide (p.1.val = r0 ∧ p.2.val = c0) by
      by_cases h1 : p.1.val = r0 <;> by_cases h2 : p.2.val = c0 <;> simp [h1, h2]]
    exact hSiteEq r0 c0 hr hc
  rcases k with ⟨k, hk⟩
  match k with
  | 0 =>
      unfold star3ArmH star3ArmV star3ArmLeaf leaf0 starCenter
      rw [hSegWrap (p.1.val = 2 * m) (2 * q0.2.val) (2 * m) p.2.val (starL m) (by omega) (by omega) hpc,
          hSegWrap (p.2.val = 2 * q0.2.val) (2 * q0.1.val) (2 * m) p.1.val (starL m) (by omega) (by omega) hpr,
          hSiteEq (2 * m) (2 * q0.2.val) (by omega) (by omega),
          hSiteEq (2 * m) (2 * m) (by omega) (by omega),
          hSiteEqSwap (2 * q0.1.val) (2 * q0.2.val) (by omega) (by omega),
          hSiteEqSwap (2 * m) (2 * q0.2.val) (by omega) (by omega)]
      generalize decide (p = _) = a; generalize decide (p = _) = b; generalize decide (p = _) = c
      cases a <;> cases b <;> cases c <;> rfl
  | 1 =>
      unfold star3ArmH star3ArmV star3ArmLeaf leaf1 starCenter
      rw [hSegWrap (p.1.val = 2 * m) (2 * m) (2 * m + 2 + 2 * q1.2.val) p.2.val (starL m) (by omega) (by omega) hpc,
          hSegWrap (p.2.val = 2 * m + 2 + 2 * q1.2.val) (2 * q1.1.val) (2 * m) p.1.val (starL m) (by omega) (by omega) hpr,
          hSiteEq (2 * m) (2 * m) (by omega) (by omega),
          hSiteEq (2 * m) (2 * m + 2 + 2 * q1.2.val) (by omega) (by omega),
          hSiteEqSwap (2 * q1.1.val) (2 * m + 2 + 2 * q1.2.val) (by omega) (by omega),
          hSiteEqSwap (2 * m) (2 * m + 2 + 2 * q1.2.val) (by omega) (by omega)]
      generalize decide (p = _) = a; generalize decide (p = _) = b; generalize decide (p = _) = c
      cases a <;> cases b <;> cases c <;> rfl
  | 2 =>
      unfold star3ArmH star3ArmV star3ArmLeaf leaf2 starCenter
      rw [hSegWrap (p.1.val = 2 * m + 2 + 2 * q2.1.val) (2 * m) (2 * m + 2 + 2 * q2.2.val) p.2.val (starL m) (by omega) (by omega) hpc,
          hSegWrap (p.2.val = 2 * m) (2 * m) (2 * m + 2 + 2 * q2.1.val) p.1.val (starL m) (by omega) (by omega) hpr,
          hSiteEq (2 * m + 2 + 2 * q2.1.val) (2 * m) (by omega) (by omega),
          hSiteEq (2 * m + 2 + 2 * q2.1.val) (2 * m + 2 + 2 * q2.2.val) (by omega) (by omega),
          hSiteEqSwap (2 * m) (2 * m) (by omega) (by omega),
          hSiteEqSwap (2 * m + 2 + 2 * q2.1.val) (2 * m) (by omega) (by omega)]
      generalize decide (p = _) = a; generalize decide (p = _) = b; generalize decide (p = _) = c
      cases a <;> cases b <;> cases c <;> rfl

/-- **Kernel Membership Theorem (`star3Kernel_in_kernel`)**:
    For every `m : Nat`, every `(q0, q1, q2) ∈ (QBox m)³`, and every valid GHZ input
    `(x0, x1, x2)` (`x0 ⊕ x1 ⊕ x2 = false`), `star3Kernel m q0 q1 q2 x0 x1 x2 ∈ ker_{F_2}(A)`. -/
theorem star3Kernel_in_kernel (m : Nat) (q0 q1 q2 : QBox m)
    (x0 x1 x2 : Bool) (hvalid : ValidGHZInput x0 x1 x2) :
    InHLFKernel (star3HLF m q0 q1 q2 x0 x1 x2) (star3Kernel m q0 q1 q2 x0 x1 x2) := by
  intro i
  let p := finPairSplit i
  have hi : i = finPairEncode p := (finPairEncode_split i).symm
  let f : Grid2DSite (starL m) → Bool := fun q =>
    (if p = q then star3Diag m q0 q1 q2 x0 x1 x2 p else star3Edge m q0 q1 q2 p q) &&
    star3KernelSite m q0 q1 q2 x0 x1 x2 q
  have hf_eq : bitVecDot ((star3HLF m q0 q1 q2 x0 x1 x2).A i) (star3Kernel m q0 q1 q2 x0 x1 x2) =
      finXor (fun j => f (finPairSplit j)) := by
    unfold bitVecDot star3HLF star3Kernel; dsimp only
    refine finXor_congr (fun j => ?_)
    have hiff : (i = j) ↔ p = finPairSplit j := ⟨fun e => by subst e; rfl, fun e => by rw [hi, e, finPairEncode_split]⟩
    dsimp only [f]
    by_cases h : i = j
    · simp only [h, hiff.mp h, ↓reduceIte]
    · simp only [h, mt hiff.mpr h, ↓reduceIte]; rfl
  rw [hf_eq, bgkFinXor_stencil5 p f (fun q hqp hnb => by
    dsimp only [f]
    simp only [Ne.symm hqp, ↓reduceIte]
    cases he : star3Edge m q0 q1 q2 p q with
    | false => rfl
    | true => exact absurd (star3Edge_isGridNeighbor m q0 q1 q2 he) hnb)]
  -- Simplify the 5 stencil terms directly to `star3HorizEdge`/`star3VertEdge`.
  have hf_left :
      (if h : 0 < p.2.val then f (p.1, ⟨p.2.val - 1, by have := p.2.isLt; omega⟩) else false) =
      if h : 0 < p.2.val then
        star3HorizEdge m q0 q1 q2 p.1.val (p.2.val - 1) &&
        star3KernelSite m q0 q1 q2 x0 x1 x2 (p.1, ⟨p.2.val - 1, by have := p.2.isLt; omega⟩)
      else false := by
    split
    · rename_i hpos; dsimp only [f]
      have hcne : p.2 ≠ ⟨p.2.val - 1, by have := p.2.isLt; omega⟩ := fun e => by have := congrArg Fin.val e; dsimp at this; omega
      have hne : p ≠ (p.1, ⟨p.2.val - 1, by have := p.2.isLt; omega⟩) := fun e => hcne (congrArg Prod.snd e)
      rw [ite_eq_right hne]; unfold star3Edge
      simp [-Nat.add_eq_left, hcne, show p.2.val - 1 + 1 = p.2.val by omega, show ¬ (p.2.val + 1 = p.2.val - 1) by omega]
    · rfl
  have hf_right :
      (if h : p.2.val + 1 < starL m then f (p.1, ⟨p.2.val + 1, h⟩) else false) =
      if h : p.2.val + 1 < starL m then
        star3HorizEdge m q0 q1 q2 p.1.val p.2.val &&
        star3KernelSite m q0 q1 q2 x0 x1 x2 (p.1, ⟨p.2.val + 1, h⟩)
      else false := by
    split
    · rename_i hlt; dsimp only [f]
      have hcne : p.2 ≠ ⟨p.2.val + 1, hlt⟩ := fun e => by have := congrArg Fin.val e; dsimp at this; omega
      have hne : p ≠ (p.1, ⟨p.2.val + 1, hlt⟩) := fun e => hcne (congrArg Prod.snd e)
      rw [ite_eq_right hne]; unfold star3Edge
      simp [-Nat.add_eq_left, hcne, show ¬ (p.2.val + 1 + 1 = p.2.val) by omega]
    · rfl
  have hf_up :
      (if h : 0 < p.1.val then f (⟨p.1.val - 1, by have := p.1.isLt; omega⟩, p.2) else false) =
      if h : 0 < p.1.val then
        star3VertEdge m q0 q1 q2 (p.1.val - 1) p.2.val &&
        star3KernelSite m q0 q1 q2 x0 x1 x2 (⟨p.1.val - 1, by have := p.1.isLt; omega⟩, p.2)
      else false := by
    split
    · rename_i hpos; dsimp only [f]
      have hrne : p.1 ≠ ⟨p.1.val - 1, by have := p.1.isLt; omega⟩ := fun e => by have := congrArg Fin.val e; dsimp at this; omega
      have hne : p ≠ (⟨p.1.val - 1, by have := p.1.isLt; omega⟩, p.2) := fun e => hrne (congrArg Prod.fst e)
      rw [ite_eq_right hne]; unfold star3Edge
      simp [-Nat.add_eq_left, hrne, show p.1.val - 1 + 1 = p.1.val by omega, show ¬ (p.1.val + 1 = p.1.val - 1) by omega]
    · rfl
  have hf_down :
      (if h : p.1.val + 1 < starL m then f (⟨p.1.val + 1, h⟩, p.2) else false) =
      if h : p.1.val + 1 < starL m then
        star3VertEdge m q0 q1 q2 p.1.val p.2.val &&
        star3KernelSite m q0 q1 q2 x0 x1 x2 (⟨p.1.val + 1, h⟩, p.2)
      else false := by
    split
    · rename_i hlt; dsimp only [f]
      have hrne : p.1 ≠ ⟨p.1.val + 1, hlt⟩ := fun e => by have := congrArg Fin.val e; dsimp at this; omega
      have hne : p ≠ (⟨p.1.val + 1, hlt⟩, p.2) := fun e => hrne (congrArg Prod.fst e)
      rw [ite_eq_right hne]; unfold star3Edge
      simp [-Nat.add_eq_left, hrne, show ¬ (p.1.val + 1 + 1 = p.1.val) by omega]
    · rfl
  rw [hf_left, hf_right, hf_up, hf_down]
  have hf_self : f p = (star3Diag m q0 q1 q2 x0 x1 x2 p && star3KernelSite m q0 q1 q2 x0 x1 x2 p) := by
    dsimp only [f]; simp only [↓reduceIte]
  rw [hf_self]
  -- Unified arm helpers over `k : Fin 3`.
  let armX : Fin 3 → Bool | ⟨0, _⟩ => x0 | ⟨1, _⟩ => x1 | ⟨2, _⟩ => x2
  have hH_decomp : ∀ r c, star3HorizEdge m q0 q1 q2 r c =
      (star3ArmH m q0 q1 q2 0 r c || star3ArmH m q0 q1 q2 1 r c || star3ArmH m q0 q1 q2 2 r c) := by
    intro r c; unfold star3HorizEdge star3ArmH
    apply Bool.eq_iff_iff.mpr; simp only [Bool.or_eq_true, decide_eq_true_eq]
    exact ⟨fun h => by rcases h with h | h | h; exact Or.inl (Or.inl h); exact Or.inl (Or.inr h); exact Or.inr h,
           fun h => by rcases h with (h | h) | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)⟩
  have hV_decomp : ∀ r c, star3VertEdge m q0 q1 q2 r c =
      (star3ArmV m q0 q1 q2 0 r c || star3ArmV m q0 q1 q2 1 r c || star3ArmV m q0 q1 q2 2 r c) := by
    intro r c; unfold star3VertEdge star3ArmV
    apply Bool.eq_iff_iff.mpr; simp only [Bool.or_eq_true, decide_eq_true_eq]
    exact ⟨fun h => by rcases h with h | h | h; exact Or.inl (Or.inl h); exact Or.inl (Or.inr h); exact Or.inr h,
           fun h => by rcases h with (h | h) | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)⟩
  have hDisjArm : ∀ (j k : Fin 3) (q : Grid2DSite (starL m)), j ≠ k →
      star3ArmIn m q0 q1 q2 j q = true → star3ArmIn m q0 q1 q2 k q = false := by
    intro ⟨j, hj⟩ ⟨k, hk⟩ q hne hq
    have hd := star3_arms_disjoint m q0 q1 q2 q
    match j, k with
    | 0, 0 | 1, 1 | 2, 2 => exact absurd rfl hne
    | 0, 1 => exact (hd.2.1 hq).1
    | 0, 2 => exact (hd.2.1 hq).2
    | 1, 0 =>
        dsimp only [star3ArmIn] at hq ⊢
        cases h : inArm0 m q0 q with
        | false => rfl
        | true => exact absurd hq (by rw [(hd.2.1 h).1]; decide)
    | 1, 2 => exact hd.2.2 hq
    | 2, 0 =>
        dsimp only [star3ArmIn] at hq ⊢
        cases h : inArm0 m q0 q with
        | false => rfl
        | true => exact absurd hq (by rw [(hd.2.1 h).2]; decide)
    | 2, 1 =>
        dsimp only [star3ArmIn] at hq ⊢
        cases h : inArm1 m q1 q with
        | false => rfl
        | true => exact absurd hq (by rw [hd.2.2 h]; decide)
  have hK_arm : ∀ (k : Fin 3) (q : Grid2DSite (starL m)),
      (q = starCenter m ∨ star3ArmIn m q0 q1 q2 k q = true) →
      star3KernelSite m q0 q1 q2 x0 x1 x2 q = if (q.1.val + q.2.val) % 2 = 1 then armX k else true := by
    intro k q hq
    rcases hq with rfl | ha
    · unfold star3KernelSite; simp [starCenter]
    · have hnc : q ≠ starCenter m := fun e => by
        have hd := (star3_arms_disjoint m q0 q1 q2 q).1 e
        match k with
        | ⟨0, _⟩ => dsimp only [star3ArmIn] at ha; rw [hd.1] at ha; cases ha
        | ⟨1, _⟩ => dsimp only [star3ArmIn] at ha; rw [hd.2.1] at ha; cases ha
        | ⟨2, _⟩ => dsimp only [star3ArmIn] at ha; rw [hd.2.2] at ha; cases ha
      match k with
      | ⟨0, _⟩ =>
          dsimp only [star3ArmIn] at ha
          unfold star3KernelSite; simp only [hnc, ↓reduceIte, ha, decide_eq_true_eq]; rfl
      | ⟨1, _⟩ =>
          have hn0 : inArm0 m q0 q = false := hDisjArm 1 0 q (by decide) ha
          dsimp only [star3ArmIn] at ha
          unfold star3KernelSite; simp only [hnc, ↓reduceIte, hn0, ha, Bool.false_eq_true, decide_eq_true_eq]; rfl
      | ⟨2, _⟩ =>
          have hn0 : inArm0 m q0 q = false := hDisjArm 2 0 q (by decide) ha
          have hn1 : inArm1 m q1 q = false := hDisjArm 2 1 q (by decide) ha
          dsimp only [star3ArmIn] at ha
          unfold star3KernelSite; simp only [hnc, ↓reduceIte, hn0, hn1, ha, Bool.false_eq_true, decide_eq_true_eq]; rfl
  have hLeafInArm : ∀ (k : Fin 3), star3ArmIn m q0 q1 q2 k (star3ArmLeaf m q0 q1 q2 k) = true ∧
      ((star3ArmLeaf m q0 q1 q2 k).1.val + (star3ArmLeaf m q0 q1 q2 k).2.val) % 2 = 0 := by
    have h01 := q0.1.isLt; have h02 := q0.2.isLt
    have h11 := q1.1.isLt; have h12 := q1.2.isLt
    have h21 := q2.1.isLt; have h22 := q2.2.isLt
    intro k; match k with
    | ⟨0, _⟩ => refine ⟨by dsimp only [star3ArmIn, star3ArmLeaf, inArm0, leaf0]; exact decide_eq_true (Or.inr ⟨rfl, by omega, by omega⟩), by dsimp [star3ArmLeaf, leaf0]; omega⟩
    | ⟨1, _⟩ => refine ⟨by dsimp only [star3ArmIn, star3ArmLeaf, inArm1, leaf1]; exact decide_eq_true (Or.inr ⟨rfl, by omega, by omega⟩), by dsimp [star3ArmLeaf, leaf1]; omega⟩
    | ⟨2, _⟩ => refine ⟨by dsimp only [star3ArmIn, star3ArmLeaf, inArm2, leaf2]; exact decide_eq_true (Or.inr ⟨rfl, by omega, by omega⟩), by dsimp [star3ArmLeaf, leaf2]; omega⟩
  have hIncOff : ∀ (k : Fin 3), p ≠ starCenter m → star3ArmIn m q0 q1 q2 k p = false →
      (0 < p.2.val → star3ArmH m q0 q1 q2 k p.1.val (p.2.val - 1) = false) ∧
      (p.2.val + 1 < starL m → star3ArmH m q0 q1 q2 k p.1.val p.2.val = false) ∧
      (0 < p.1.val → star3ArmV m q0 q1 q2 k (p.1.val - 1) p.2.val = false) ∧
      (p.1.val + 1 < starL m → star3ArmV m q0 q1 q2 k p.1.val p.2.val = false) := by
    intro k hnc hnot
    obtain ⟨hH, hV⟩ := star3Arm_endpoint_mem m q0 q1 q2 k
    refine ⟨fun hpos => ?_, fun hlt => ?_, fun hpos => ?_, fun hlt => ?_⟩
    · cases he : star3ArmH m q0 q1 q2 k p.1.val (p.2.val - 1)
      · rfl
      · have hm := (hH (p.1, ⟨p.2.val - 1, by have := p.2.isLt; omega⟩) (by have := p.2.isLt; dsimp; omega) he).2
        have hpeq : (p.1, ⟨p.2.val - 1 + 1, by have := p.2.isLt; omega⟩) = p := Prod.ext rfl (Fin.ext (by dsimp; omega))
        rw [hpeq] at hm; rcases hm with h | h; exact absurd h hnc; rw [hnot] at h; cases h
    · cases he : star3ArmH m q0 q1 q2 k p.1.val p.2.val
      · rfl
      · rcases (hH p hlt he).1 with h | h; exact absurd h hnc; rw [hnot] at h; cases h
    · cases he : star3ArmV m q0 q1 q2 k (p.1.val - 1) p.2.val
      · rfl
      · have hm := (hV (⟨p.1.val - 1, by have := p.1.isLt; omega⟩, p.2) (by have := p.1.isLt; dsimp; omega) he).2
        have hpeq : (⟨p.1.val - 1 + 1, by have := p.1.isLt; omega⟩, p.2) = p := Prod.ext (Fin.ext (by dsimp; omega)) rfl
        rw [hpeq] at hm; rcases hm with h | h; exact absurd h hnc; rw [hnot] at h; cases h
    · cases he : star3ArmV m q0 q1 q2 k p.1.val p.2.val
      · rfl
      · rcases (hV p hlt he).1 with h | h; exact absurd h hnc; rw [hnot] at h; cases h
  -- Case 1: Center `(2m, 2m)`.
  by_cases hC : p = starCenter m
  · have hrc : p.1.val = 2 * m ∧ p.2.val = 2 * m := ⟨congrArg (fun s => s.1.val) hC, congrArg (fun s => s.2.val) hC⟩
    have h01 := q0.1.isLt; have h02 := q0.2.isLt
    have h11 := q1.1.isLt; have h12 := q1.2.isLt
    have h21 := q2.1.isLt; have h22 := q2.2.isLt
    have hdiag : star3Diag m q0 q1 q2 x0 x1 x2 p = false := by
      have hne := leaf_pairwise_ne m q0 q1 q2
      unfold star3Diag; rw [hC]; simp [hne.2.2.2.1.symm, hne.2.2.2.2.1.symm, hne.2.2.2.2.2.symm]
    have hLpos : 0 < p.2.val := by omega
    have hRlt : p.2.val + 1 < starL m := by unfold starL; omega
    have hUpos : 0 < p.1.val := by omega
    have hDlt : p.1.val + 1 < starL m := by unfold starL; omega
    rw [hdiag, dite_eq_left hLpos, dite_eq_left hRlt, dite_eq_left hUpos, dite_eq_left hDlt]
    have heL : star3HorizEdge m q0 q1 q2 p.1.val (p.2.val - 1) = true := by
      unfold star3HorizEdge; simp only [decide_eq_true_eq]; left; exact ⟨by omega, by omega, by omega⟩
    have heR : star3HorizEdge m q0 q1 q2 p.1.val p.2.val = true := by
      unfold star3HorizEdge; simp only [decide_eq_true_eq]; right; left; exact ⟨by omega, by omega, by omega⟩
    have heU : star3VertEdge m q0 q1 q2 (p.1.val - 1) p.2.val = false := by
      unfold star3VertEdge; apply decide_eq_false; rintro (⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩) <;> omega
    have heD : star3VertEdge m q0 q1 q2 p.1.val p.2.val = true := by
      unfold star3VertEdge; simp only [decide_eq_true_eq]; right; right; exact ⟨by omega, by omega, by omega⟩
    have hkL := hK_arm 0 (p.1, ⟨p.2.val - 1, by have := p.2.isLt; omega⟩) (Or.inr (by
      unfold star3ArmIn inArm0; simp only [decide_eq_true_eq]; left; exact ⟨by omega, by omega, by omega⟩))
    have hkR := hK_arm 1 (p.1, ⟨p.2.val + 1, hRlt⟩) (Or.inr (by
      unfold star3ArmIn inArm1; simp only [decide_eq_true_eq]; left; exact ⟨by omega, by omega, by omega⟩))
    have hkD := hK_arm 2 (⟨p.1.val + 1, hDlt⟩, p.2) (Or.inr (by
      unfold star3ArmIn inArm2; simp only [decide_eq_true_eq]; left; exact ⟨by omega, by omega, by omega⟩))
    rw [heL, heR, heU, heD, hkL, hkR, hkD]; dsimp only [armX]
    rw [ite_eq_left (by omega : (p.1.val + (p.2.val - 1)) % 2 = 1),
        ite_eq_left (by omega : (p.1.val + (p.2.val + 1)) % 2 = 1),
        ite_eq_left (by omega : ((p.1.val + 1) + p.2.val) % 2 = 1)]
    unfold ValidGHZInput at hvalid
    cases x0 <;> cases x1 <;> cases x2 <;> first | exact absurd hvalid (by decide) | rfl
  · -- Case 2: Any site `p ∈ Arm k` (`k : Fin 3`), proved once uniformly for all 3 arms.
    have hArmCase : ∀ (k : Fin 3), star3ArmIn m q0 q1 q2 k p = true →
        Bool.xor (star3Diag m q0 q1 q2 x0 x1 x2 p && star3KernelSite m q0 q1 q2 x0 x1 x2 p)
          (Bool.xor
            (Bool.xor
              (if h : 0 < p.2.val then star3HorizEdge m q0 q1 q2 p.1.val (p.2.val - 1) &&
                  star3KernelSite m q0 q1 q2 x0 x1 x2 (p.1, ⟨p.2.val - 1, by have := p.2.isLt; omega⟩) else false)
              (if h : p.2.val + 1 < starL m then star3HorizEdge m q0 q1 q2 p.1.val p.2.val &&
                  star3KernelSite m q0 q1 q2 x0 x1 x2 (p.1, ⟨p.2.val + 1, h⟩) else false))
            (Bool.xor
              (if h : 0 < p.1.val then star3VertEdge m q0 q1 q2 (p.1.val - 1) p.2.val &&
                  star3KernelSite m q0 q1 q2 x0 x1 x2 (⟨p.1.val - 1, by have := p.1.isLt; omega⟩, p.2) else false)
              (if h : p.1.val + 1 < starL m then star3VertEdge m q0 q1 q2 p.1.val p.2.val &&
                  star3KernelSite m q0 q1 q2 x0 x1 x2 (⟨p.1.val + 1, h⟩, p.2) else false))) = false := by
      intro k hk
      let vNb : Bool := if (p.1.val + p.2.val) % 2 = 0 then armX k else true
      obtain ⟨hH, hV⟩ := star3Arm_endpoint_mem m q0 q1 q2 k
      -- Off-arm edges vanish at `p`, so `star3HorizEdge`/`star3VertEdge` reduce to arm `k` alone.
      have hk3 : k = 0 ∨ k = 1 ∨ k = 2 := match k with
        | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr (Or.inl rfl) | ⟨2, _⟩ => Or.inr (Or.inr rfl)
      have hOnlyH : ∀ (r c : Nat),
          (∀ j : Fin 3, j ≠ k → star3ArmH m q0 q1 q2 j r c = false) →
          star3HorizEdge m q0 q1 q2 r c = star3ArmH m q0 q1 q2 k r c := by
        intro r c hall; rw [hH_decomp]
        rcases hk3 with rfl | rfl | rfl
        · rw [hall 1 (by decide), hall 2 (by decide)]; simp
        · rw [hall 0 (by decide), hall 2 (by decide)]; simp
        · rw [hall 0 (by decide), hall 1 (by decide)]; simp
      have hOnlyV : ∀ (r c : Nat),
          (∀ j : Fin 3, j ≠ k → star3ArmV m q0 q1 q2 j r c = false) →
          star3VertEdge m q0 q1 q2 r c = star3ArmV m q0 q1 q2 k r c := by
        intro r c hall; rw [hV_decomp]
        rcases hk3 with rfl | rfl | rfl
        · rw [hall 1 (by decide), hall 2 (by decide)]; simp
        · rw [hall 0 (by decide), hall 2 (by decide)]; simp
        · rw [hall 0 (by decide), hall 1 (by decide)]; simp
      have hL_eq : (if h : 0 < p.2.val then star3HorizEdge m q0 q1 q2 p.1.val (p.2.val - 1) &&
            star3KernelSite m q0 q1 q2 x0 x1 x2 (p.1, ⟨p.2.val - 1, by have := p.2.isLt; omega⟩) else false) =
          ((if 0 < p.2.val then star3ArmH m q0 q1 q2 k p.1.val (p.2.val - 1) else false) && vNb) := by
        split
        · rename_i hpos
          rw [hOnlyH _ _ (fun j hne => (hIncOff j hC (hDisjArm k j p hne.symm hk)).1 hpos)]
          cases he : star3ArmH m q0 q1 q2 k p.1.val (p.2.val - 1)
          · simp
          · have hm := (hH (p.1, ⟨p.2.val - 1, by have := p.2.isLt; omega⟩) (by have := p.2.isLt; dsimp; omega) he).1
            rw [hK_arm k _ hm]; dsimp only [vNb]
            have hpar : ((p.1.val + (p.2.val - 1)) % 2 = 1) ↔ ((p.1.val + p.2.val) % 2 = 0) :=
              ⟨fun _ => by omega, fun _ => by omega⟩
            by_cases h0 : (p.1.val + p.2.val) % 2 = 0 <;> simp [h0, hpar.mpr, mt hpar.mp]
        · simp
      have hR_eq : (if h : p.2.val + 1 < starL m then star3HorizEdge m q0 q1 q2 p.1.val p.2.val &&
            star3KernelSite m q0 q1 q2 x0 x1 x2 (p.1, ⟨p.2.val + 1, h⟩) else false) =
          ((if p.2.val + 1 < starL m then star3ArmH m q0 q1 q2 k p.1.val p.2.val else false) && vNb) := by
        split
        · rename_i hlt
          rw [hOnlyH _ _ (fun j hne => (hIncOff j hC (hDisjArm k j p hne.symm hk)).2.1 hlt)]
          cases he : star3ArmH m q0 q1 q2 k p.1.val p.2.val
          · simp
          · have hm := (hH p hlt he).2
            rw [hK_arm k _ hm]; dsimp only [vNb]
            have hpar : ((p.1.val + (p.2.val + 1)) % 2 = 1) ↔ ((p.1.val + p.2.val) % 2 = 0) :=
              ⟨fun _ => by omega, fun _ => by omega⟩
            by_cases h0 : (p.1.val + p.2.val) % 2 = 0 <;> simp [h0, hpar.mpr, mt hpar.mp]
        · simp
      have hU_eq : (if h : 0 < p.1.val then star3VertEdge m q0 q1 q2 (p.1.val - 1) p.2.val &&
            star3KernelSite m q0 q1 q2 x0 x1 x2 (⟨p.1.val - 1, by have := p.1.isLt; omega⟩, p.2) else false) =
          ((if 0 < p.1.val then star3ArmV m q0 q1 q2 k (p.1.val - 1) p.2.val else false) && vNb) := by
        split
        · rename_i hpos
          rw [hOnlyV _ _ (fun j hne => (hIncOff j hC (hDisjArm k j p hne.symm hk)).2.2.1 hpos)]
          cases he : star3ArmV m q0 q1 q2 k (p.1.val - 1) p.2.val
          · simp
          · have hm := (hV (⟨p.1.val - 1, by have := p.1.isLt; omega⟩, p.2) (by have := p.1.isLt; dsimp; omega) he).1
            rw [hK_arm k _ hm]; dsimp only [vNb]
            have hpar : (((p.1.val - 1) + p.2.val) % 2 = 1) ↔ ((p.1.val + p.2.val) % 2 = 0) :=
              ⟨fun _ => by omega, fun _ => by omega⟩
            by_cases h0 : (p.1.val + p.2.val) % 2 = 0 <;> simp [h0, hpar.mpr, mt hpar.mp]
        · simp
      have hD_eq : (if h : p.1.val + 1 < starL m then star3VertEdge m q0 q1 q2 p.1.val p.2.val &&
            star3KernelSite m q0 q1 q2 x0 x1 x2 (⟨p.1.val + 1, h⟩, p.2) else false) =
          ((if p.1.val + 1 < starL m then star3ArmV m q0 q1 q2 k p.1.val p.2.val else false) && vNb) := by
        split
        · rename_i hlt
          rw [hOnlyV _ _ (fun j hne => (hIncOff j hC (hDisjArm k j p hne.symm hk)).2.2.2 hlt)]
          cases he : star3ArmV m q0 q1 q2 k p.1.val p.2.val
          · simp
          · have hm := (hV p hlt he).2
            rw [hK_arm k _ hm]; dsimp only [vNb]
            have hpar : (((p.1.val + 1) + p.2.val) % 2 = 1) ↔ ((p.1.val + p.2.val) % 2 = 0) :=
              ⟨fun _ => by omega, fun _ => by omega⟩
            by_cases h0 : (p.1.val + p.2.val) % 2 = 0 <;> simp [h0, hpar.mpr, mt hpar.mp]
        · simp
      rw [hL_eq, hR_eq, hU_eq, hD_eq]
      have hfac : ∀ a b c d v : Bool,
          Bool.xor (Bool.xor (a && v) (b && v)) (Bool.xor (c && v) (d && v)) =
          ((Bool.xor (Bool.xor a b) (Bool.xor c d)) && v) := by
        intro a b c d v; cases a <;> cases b <;> cases c <;> cases d <;> cases v <;> rfl
      rw [hfac, star3Arm_deg_mod2, decide_eq_false hC, Bool.xor_false]
      have hdiag : star3Diag m q0 q1 q2 x0 x1 x2 p = if p = star3ArmLeaf m q0 q1 q2 k then armX k else false := by
        have hne_other : ∀ j : Fin 3, j ≠ k → p ≠ star3ArmLeaf m q0 q1 q2 j := fun j hne e => by
          have hin := (hLeafInArm j).1
          rw [← e, hDisjArm k j p hne.symm hk] at hin; cases hin
        unfold star3Diag
        rcases hk3 with rfl | rfl | rfl
        · have h1 : p ≠ leaf1 m q1 := hne_other 1 (by decide)
          have h2 : p ≠ leaf2 m q2 := hne_other 2 (by decide)
          simp only [star3ArmLeaf, armX, h1, h2, ↓reduceIte]; rfl
        · have h0 : p ≠ leaf0 m q0 := hne_other 0 (by decide)
          have h2 : p ≠ leaf2 m q2 := hne_other 2 (by decide)
          simp only [star3ArmLeaf, armX, h0, h2, ↓reduceIte]; rfl
        · have h0 : p ≠ leaf0 m q0 := hne_other 0 (by decide)
          have h1 : p ≠ leaf1 m q1 := hne_other 1 (by decide)
          simp only [star3ArmLeaf, armX, h0, h1, ↓reduceIte]; rfl
      rw [hdiag, hK_arm k p (Or.inr hk)]
      by_cases hL : p = star3ArmLeaf m q0 q1 q2 k
      · have hev := (hLeafInArm k).2
        simp only [hL, ↓reduceIte, decide_true, Bool.true_and, vNb, hev,
          show (0 : Nat) ≠ 1 by decide]
        cases armX k <;> rfl
      · simp [hL]
    -- Dispatch across Arm 0, Arm 1, Arm 2, or strictly outside the star.
    cases h0 : inArm0 m q0 p with
    | true => exact hArmCase 0 h0
    | false =>
      cases h1 : inArm1 m q1 p with
      | true => exact hArmCase 1 h1
      | false =>
        cases h2 : inArm2 m q2 p with
        | true => exact hArmCase 2 h2
        | false =>
          have hK0 : star3KernelSite m q0 q1 q2 x0 x1 x2 p = false := by
            unfold star3KernelSite; simp [hC, h0, h1, h2]
          have hOff0 := hIncOff 0 hC h0
          have hOff1 := hIncOff 1 hC h1
          have hOff2 := hIncOff 2 hC h2
          rw [hK0, Bool.and_false]
          have hL0 : (if h : 0 < p.2.val then star3HorizEdge m q0 q1 q2 p.1.val (p.2.val - 1) &&
              star3KernelSite m q0 q1 q2 x0 x1 x2 (p.1, ⟨p.2.val - 1, by have := p.2.isLt; omega⟩) else false) = false := by
            split; · rename_i hp; rw [hH_decomp, hOff0.1 hp, hOff1.1 hp, hOff2.1 hp]; rfl
            · rfl
          have hR0 : (if h : p.2.val + 1 < starL m then star3HorizEdge m q0 q1 q2 p.1.val p.2.val &&
              star3KernelSite m q0 q1 q2 x0 x1 x2 (p.1, ⟨p.2.val + 1, h⟩) else false) = false := by
            split; · rename_i hp; rw [hH_decomp, hOff0.2.1 hp, hOff1.2.1 hp, hOff2.2.1 hp]; rfl
            · rfl
          have hU0 : (if h : 0 < p.1.val then star3VertEdge m q0 q1 q2 (p.1.val - 1) p.2.val &&
              star3KernelSite m q0 q1 q2 x0 x1 x2 (⟨p.1.val - 1, by have := p.1.isLt; omega⟩, p.2) else false) = false := by
            split; · rename_i hp; rw [hV_decomp, hOff0.2.2.1 hp, hOff1.2.2.1 hp, hOff2.2.2.1 hp]; rfl
            · rfl
          have hD0 : (if h : p.1.val + 1 < starL m then star3VertEdge m q0 q1 q2 p.1.val p.2.val &&
              star3KernelSite m q0 q1 q2 x0 x1 x2 (⟨p.1.val + 1, h⟩, p.2) else false) = false := by
            split; · rename_i hp; rw [hV_decomp, hOff0.2.2.2 hp, hOff1.2.2.2 hp, hOff2.2.2.2 hp]; rfl
            · rfl
          rw [hL0, hR0, hU0, hD0]; rfl

/-- **Bipartite Kernel Handshaking Lemma (`bipartite_kernel_upperEdge_even`)**:
    For any bipartite `HLFInstance n` (with 2-coloring `col : Fin n → Bool`) whose diagonal
    vanishes on the `col = true` side, every kernel vector `y ∈ ker_{F_2}(A)` has an EVEN
    upper-triangular edge sum `∑_{i < j} A_{ij} y_i y_j ≡ 0 (mod 2)`. -/
theorem bipartite_kernel_upperEdge_even {n : Nat} (inst : HLFInstance n)
    (col : Fin n → Bool)
    (hbip : ∀ i j : Fin n, i ≠ j → inst.A i j = true → col i ≠ col j)
    (hdiag0 : ∀ w : Fin n, col w = true → inst.A w w = false)
    (y : Fin n → Bool) (hy : InHLFKernel inst y) :
    finSum (fun i : Fin n => finSum (fun j : Fin n =>
      if i.val < j.val then bNat (inst.A i j && y i && y j) else 0)) % 2 = 0 := by
  -- Express `∑_{i < j} A_{ij} y_i y_j` by orienting each edge from its `col = true` endpoint.
  have horient :
      finSum (fun i : Fin n => finSum (fun j : Fin n =>
        if i.val < j.val then bNat (inst.A i j && y i && y j) else 0)) =
      finSum (fun w : Fin n =>
        if col w then
          finSum (fun u : Fin n => bNat (inst.A w u && y w && y u))
        else 0) := by
    have hsplit : ∀ i j : Fin n,
        (if i.val < j.val then bNat (inst.A i j && y i && y j) else 0) =
        (if i.val < j.val && col i then bNat (inst.A i j && y i && y j) else 0) +
        (if i.val < j.val && col j then bNat (inst.A i j && y i && y j) else 0) := by
      intro i j
      by_cases hlt : i.val < j.val
      · have hne : i ≠ j := fun e => by subst e; omega
        cases hA : inst.A i j with
        | false => simp [hlt, bNat]
        | true =>
            have hcn := hbip i j hne hA
            cases hci : col i <;> cases hcj : col j <;> simp_all
      · simp [hlt]
    rw [finSum_nat_congr (fun i => finSum_nat_congr (fun j => hsplit i j))]
    simp only [finSum_nat_add]
    have hswap :
        finSum (fun i : Fin n => finSum (fun j : Fin n =>
          if i.val < j.val && col j then bNat (inst.A i j && y i && y j) else 0)) =
        finSum (fun w : Fin n => finSum (fun u : Fin n =>
          if u.val < w.val && col w then bNat (inst.A w u && y w && y u) else 0)) := by
      rw [finSum_nat_comm]
      refine finSum_nat_congr (fun w => finSum_nat_congr (fun u => ?_))
      rw [inst.symm u w]
      cases inst.A w u <;> cases y u <;> cases y w <;> simp
    rw [hswap, ← finSum_nat_add]
    refine finSum_nat_congr (fun w => ?_)
    rw [← finSum_nat_add]
    cases hcw : col w with
    | false =>
        simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact finSum_nat_eq_zero (fun _ => rfl)
    | true =>
        simp only [Bool.and_true, ↓reduceIte]
        refine finSum_nat_congr (fun u => ?_)
        by_cases hwu : w = u
        · subst hwu; simp [hdiag0 w hcw, bNat]
        · have hlt_or : w.val < u.val ∨ u.val < w.val := by
            have : w.val ≠ u.val := fun e => hwu (Fin.ext e); omega
          rcases hlt_or with h1 | h2
          · have h2' : ¬ u.val < w.val := by omega
            simp [h1, h2']
          · have h1' : ¬ w.val < u.val := by omega
            simp [h1', h2]
  rw [horient]
  have hrow : ∀ w : Fin n,
      (if col w then finSum (fun u : Fin n => bNat (inst.A w u && y w && y u)) else 0) % 2 = 0 % 2 := by
    intro w
    cases hcw : col w with
    | false => rfl
    | true =>
        simp only [↓reduceIte]
        have hker := hy w
        have hmod := bgkFinXor_eq_finNatSum_mod2 (fun u : Fin n => inst.A w u && y u)
        change bNat (bitVecDot (inst.A w) y) = _ at hmod
        rw [hker] at hmod
        have hmod0 : finSum (fun u : Fin n => bNat (inst.A w u && y u)) % 2 = 0 := hmod.symm
        cases hyw : y w with
        | false =>
            rw [finSum_nat_eq_zero (fun u => by cases inst.A w u <;> cases y u <;> rfl)]
        | true =>
            have hcongr : finSum (fun u : Fin n => bNat (inst.A w u && true && y u)) =
                finSum (fun u : Fin n => bNat (inst.A w u && y u)) :=
              finSum_nat_congr (fun u => by cases inst.A w u <;> cases y u <;> rfl)
            rw [hcongr, hmod0]
  rw [finSum_nat_mod_congr (g := fun _ => 0) hrow, finSum_nat_zero]

/-- **Hidden Linear Value Theorem (`star3Kernel_hiddenLinear`)**:
    For every `m : Nat`, every `(q0, q1, q2) ∈ (QBox m)³`, and every valid GHZ input
    `(x0, x1, x2)`, the hidden linear functional evaluated on `star3Kernel` equals
    the exact GHZ target bit `x0 || x1 || x2`. -/
theorem star3Kernel_hiddenLinear (m : Nat) (q0 q1 q2 : QBox m)
    (x0 x1 x2 : Bool) (hvalid : ValidGHZInput x0 x1 x2) :
    hlfHiddenLinear (star3HLF m q0 q1 q2 x0 x1 x2) (star3Kernel m q0 q1 q2 x0 x1 x2) =
      (x0 || x1 || x2) := by
  let inst := star3HLF m q0 q1 q2 x0 x1 x2
  let y := star3Kernel m q0 q1 q2 x0 x1 x2
  have hker : InHLFKernel inst y := star3Kernel_in_kernel m q0 q1 q2 x0 x1 x2 hvalid
  let col : Fin (starL m * starL m) → Bool := fun i =>
    decide (((finPairSplit i).1.val + (finPairSplit i).2.val) % 2 = 1)
  have hbip : ∀ i j : Fin (starL m * starL m), i ≠ j → inst.A i j = true → col i ≠ col j := by
    intro i j hne hA
    have hnb := star3HLF_gridSupported m q0 q1 q2 x0 x1 x2 i j hne hA
    dsimp only [col]
    intro heq
    have hiff : ((finPairSplit i).1.val + (finPairSplit i).2.val) % 2 = 1 ↔
        ((finPairSplit j).1.val + (finPairSplit j).2.val) % 2 = 1 := by
      have := congrArg (fun b => b = true) heq
      simp only [decide_eq_true_eq] at this
      exact Iff.of_eq this
    rcases hnb with ⟨hr, hc1 | hc2⟩ | ⟨hc, hr1 | hr2⟩
    · rw [hr] at hiff; by_cases hp : ((finPairSplit j).1.val + (finPairSplit i).2.val) % 2 = 1
      · have := hiff.mp hp; omega
      · have : ((finPairSplit j).1.val + (finPairSplit j).2.val) % 2 = 1 := by omega
        exact hp (hiff.mpr this)
    · rw [hr] at hiff; by_cases hp : ((finPairSplit j).1.val + (finPairSplit i).2.val) % 2 = 1
      · have := hiff.mp hp; omega
      · have : ((finPairSplit j).1.val + (finPairSplit j).2.val) % 2 = 1 := by omega
        exact hp (hiff.mpr this)
    · rw [hc] at hiff; by_cases hp : ((finPairSplit i).1.val + (finPairSplit j).2.val) % 2 = 1
      · have := hiff.mp hp; omega
      · have : ((finPairSplit j).1.val + (finPairSplit j).2.val) % 2 = 1 := by omega
        exact hp (hiff.mpr this)
    · rw [hc] at hiff; by_cases hp : ((finPairSplit i).1.val + (finPairSplit j).2.val) % 2 = 1
      · have := hiff.mp hp; omega
      · have : ((finPairSplit j).1.val + (finPairSplit j).2.val) % 2 = 1 := by omega
        exact hp (hiff.mpr this)
  have hdiag0 : ∀ w : Fin (starL m * starL m), col w = true → inst.A w w = false := by
    intro w hcw
    dsimp only [col] at hcw; simp only [decide_eq_true_eq] at hcw
    dsimp only [inst, star3HLF]; simp only [↓reduceIte]; unfold star3Diag
    have h0 : finPairSplit w ≠ leaf0 m q0 := fun e => by rw [e] at hcw; dsimp [leaf0] at hcw; omega
    have h1 : finPairSplit w ≠ leaf1 m q1 := fun e => by rw [e] at hcw; dsimp [leaf1] at hcw; omega
    have h2 : finPairSplit w ≠ leaf2 m q2 := fun e => by rw [e] at hcw; dsimp [leaf2] at hcw; omega
    simp [h0, h1, h2]
  have hedge_even := bipartite_kernel_upperEdge_even inst col hbip hdiag0 y hker
  -- Compute diagonal sum `∑_i A_{ii} y_i = bNat x0 + bNat x1 + bNat x2`.
  have hdiag_sum : finSum (fun i => bNat (inst.A i i && y i)) = bNat x0 + bNat x1 + bNat x2 := by
    let e0 := finPairEncode (leaf0 m q0)
    let e1 := finPairEncode (leaf1 m q1)
    let e2 := finPairEncode (leaf2 m q2)
    have hne := leaf_pairwise_ne m q0 q1 q2
    have hne01 : e0 ≠ e1 := fun h => hne.1 (finPairEncode_injective h)
    have hne02 : e0 ≠ e2 := fun h => hne.2.1 (finPairEncode_injective h)
    have hne12 : e1 ≠ e2 := fun h => hne.2.2.1 (finPairEncode_injective h)
    have hy0 : y e0 = true := by
      dsimp only [y, star3Kernel, e0]; rw [finPairSplit_encode]
      unfold star3KernelSite; simp only [hne.2.2.2.1, ↓reduceIte]
      have ha : inArm0 m q0 (leaf0 m q0) = true := by
        unfold inArm0 leaf0; simp only [decide_eq_true_eq]; right; have := q0.1.isLt
        exact ⟨trivial, Nat.le_refl _, by omega⟩
      rw [ha]; simp [leaf0]
    have hy1 : y e1 = true := by
      dsimp only [y, star3Kernel, e1]; rw [finPairSplit_encode]
      unfold star3KernelSite; simp only [hne.2.2.2.2.1, ↓reduceIte]
      have ha : inArm1 m q1 (leaf1 m q1) = true := by
        unfold inArm1 leaf1; simp only [decide_eq_true_eq]; right; have := q1.1.isLt
        exact ⟨trivial, Nat.le_refl _, by omega⟩
      have hn0 : inArm0 m q0 (leaf1 m q1) = false := by
        unfold inArm0 leaf1; apply decide_eq_false; intro h; dsimp only at h; have := q0.2.isLt; have := q1.1.isLt
        rcases h with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
      rw [hn0, ha]; simp [leaf1]
    have hy2 : y e2 = true := by
      dsimp only [y, star3Kernel, e2]; rw [finPairSplit_encode]
      unfold star3KernelSite; simp only [hne.2.2.2.2.2, ↓reduceIte]
      have ha : inArm2 m q2 (leaf2 m q2) = true := by
        unfold inArm2 leaf2; simp only [decide_eq_true_eq]; right
        exact ⟨trivial, by omega, Nat.le_refl _⟩
      have hn0 : inArm0 m q0 (leaf2 m q2) = false := by
        unfold inArm0 leaf2; apply decide_eq_false; intro h; dsimp only at h; rcases h with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
      have hn1 : inArm1 m q1 (leaf2 m q2) = false := by
        unfold inArm1 leaf2; apply decide_eq_false; intro h; dsimp only at h; rcases h with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
      rw [hn0, hn1, ha]; simp [leaf2, show ¬ ((2 * m + 2 + 2 * q2.1.val) + (2 * m + 2 + 2 * q2.2.val)) % 2 = 1 by omega]
    have hdecomp : ∀ i : Fin (starL m * starL m),
        bNat (inst.A i i && y i) =
        (if i = e0 then bNat x0 else 0) + (if i = e1 then bNat x1 else 0) +
        (if i = e2 then bNat x2 else 0) := by
      intro i
      by_cases h0 : i = e0
      · subst h0; simp only [↓reduceIte, hne01, hne02, Nat.add_zero]
        dsimp only [inst, star3HLF]; simp only [↓reduceIte]; rw [hy0, Bool.and_true]
        dsimp only [e0]; rw [finPairSplit_encode]; unfold star3Diag; simp
      · by_cases h1 : i = e1
        · subst h1; simp only [h0, ↓reduceIte, hne12, Nat.zero_add, Nat.add_zero]
          dsimp only [inst, star3HLF]; simp only [↓reduceIte]; rw [hy1, Bool.and_true]
          dsimp only [e1]; rw [finPairSplit_encode]; unfold star3Diag; simp [hne.1.symm]
        · by_cases h2 : i = e2
          · subst h2; simp only [h0, h1, ↓reduceIte, Nat.zero_add]
            dsimp only [inst, star3HLF]; simp only [↓reduceIte]; rw [hy2, Bool.and_true]
            dsimp only [e2]; rw [finPairSplit_encode]; unfold star3Diag; simp [hne.2.1.symm, hne.2.2.1.symm]
          · simp only [h0, h1, h2, ↓reduceIte, Nat.add_zero]
            have hp0 : finPairSplit i ≠ leaf0 m q0 := fun e => h0 (by rw [← finPairEncode_split i, e])
            have hp1 : finPairSplit i ≠ leaf1 m q1 := fun e => h1 (by rw [← finPairEncode_split i, e])
            have hp2 : finPairSplit i ≠ leaf2 m q2 := fun e => h2 (by rw [← finPairEncode_split i, e])
            dsimp only [inst, star3HLF]; simp only [↓reduceIte]; unfold star3Diag
            simp [hp0, hp1, hp2, bNat]
    rw [finSum_nat_congr hdecomp, finSum_nat_add, finSum_nat_add,
        finSum_nat_single, finSum_nat_single, finSum_nat_single]
  have hlin0 : finSum (fun i => bNat (inst.b i && y i)) = 0 :=
    finSum_nat_eq_zero (fun _ => rfl)
  have hq : hlfQuadMod4 inst y = (bNat x0 + bNat x1 + bNat x2) % 4 := by
    unfold hlfQuadMod4 hlfQuadRaw
    rw [hdiag_sum, hlin0]
    omega
  unfold hlfHiddenLinear
  rw [hq]
  unfold ValidGHZInput at hvalid
  cases x0 <;> cases x1 <;> cases x2 <;> simp [bNat] at hvalid ⊢

/-- Explicit integer range list `[lo, lo + 1, ..., lo + len - 1]`. -/
def natRangeFrom (lo : Nat) : Nat → List Nat
  | 0 => []
  | len + 1 => lo :: natRangeFrom (lo + 1) len

theorem natRangeFrom_length (lo len : Nat) : (natRangeFrom lo len).length = len := by
  induction len generalizing lo with
  | zero => rfl
  | succ len ih => simp [natRangeFrom, ih]

theorem mem_natRangeFrom (lo len x : Nat) :
    x ∈ natRangeFrom lo len ↔ lo ≤ x ∧ x < lo + len := by
  induction len generalizing lo with
  | zero =>
      constructor
      · intro h; cases h
      · intro ⟨h1, h2⟩; exact absurd h2 (by omega)
  | succ len ih =>
      simp only [natRangeFrom, List.mem_cons, ih]
      constructor
      · intro h; rcases h with rfl | ⟨h1, h2⟩
        · exact ⟨Nat.le_refl _, by omega⟩
        · exact ⟨by omega, by omega⟩
      · intro ⟨h1, h2⟩
        by_cases heq : x = lo
        · exact Or.inl heq
        · exact Or.inr ⟨by omega, by omega⟩

/-- Explicit bounded-length lists enumerating the 3 arms (each of length `≤ 4 * m`). -/
def arm0List (m : Nat) (q0 : QBox m) : List (Grid2DSite (starL m)) :=
  (natRangeFrom (2 * q0.2.val) (2 * m - 2 * q0.2.val)).map (fun c =>
    if h : c < starL m then (⟨2 * m, by unfold starL; omega⟩, ⟨c, h⟩) else starCenter m) ++
  (natRangeFrom (2 * q0.1.val) (2 * m - 2 * q0.1.val)).map (fun r =>
    if h : r < starL m then (⟨r, h⟩, ⟨2 * q0.2.val, by have := q0.2.isLt; unfold starL; omega⟩) else starCenter m)

def arm1List (m : Nat) (q1 : QBox m) : List (Grid2DSite (starL m)) :=
  (natRangeFrom (2 * m + 1) (2 * q1.2.val + 2)).map (fun c =>
    if h : c < starL m then (⟨2 * m, by unfold starL; omega⟩, ⟨c, h⟩) else starCenter m) ++
  (natRangeFrom (2 * q1.1.val) (2 * m - 2 * q1.1.val)).map (fun r =>
    if h : r < starL m then (⟨r, h⟩, ⟨2 * m + 2 + 2 * q1.2.val, by have := q1.2.isLt; unfold starL; omega⟩) else starCenter m)

def arm2List (m : Nat) (q2 : QBox m) : List (Grid2DSite (starL m)) :=
  (natRangeFrom (2 * m + 1) (2 * q2.1.val + 2)).map (fun r =>
    if h : r < starL m then (⟨r, h⟩, ⟨2 * m, by unfold starL; omega⟩) else starCenter m) ++
  (natRangeFrom (2 * m + 1) (2 * q2.2.val + 2)).map (fun c =>
    if h : c < starL m then (⟨2 * m + 2 + 2 * q2.1.val, by have := q2.1.isLt; unfold starL; omega⟩, ⟨c, h⟩) else starCenter m)

theorem arm0List_length_le (m : Nat) (q0 : QBox m) : (arm0List m q0).length ≤ 4 * m := by
  unfold arm0List; simp only [List.length_append, List.length_map, natRangeFrom_length]; omega

theorem arm1List_length_le (m : Nat) (q1 : QBox m) : (arm1List m q1).length ≤ 4 * m := by
  have := q1.2.isLt
  unfold arm1List; simp only [List.length_append, List.length_map, natRangeFrom_length]; omega

theorem arm2List_length_le (m : Nat) (q2 : QBox m) : (arm2List m q2).length ≤ 4 * m := by
  have := q2.1.isLt; have := q2.2.isLt
  unfold arm2List; simp only [List.length_append, List.length_map, natRangeFrom_length]; omega

theorem mem_arm0List_of_inArm0 (m : Nat) (q0 : QBox m) {p : Grid2DSite (starL m)}
    (h : inArm0 m q0 p = true) : p ∈ arm0List m q0 := by
  unfold inArm0 at h; simp only [decide_eq_true_eq] at h
  unfold arm0List; simp only [List.mem_append, List.mem_map]
  rcases h with ⟨hr, hc1, hc2⟩ | ⟨hc, hr1, hr2⟩
  · left; refine ⟨p.2.val, (mem_natRangeFrom _ _ _).mpr ⟨hc1, by omega⟩, ?_⟩
    rw [dite_eq_left p.2.isLt]; exact Prod.ext (Fin.ext hr.symm) rfl
  · right; refine ⟨p.1.val, (mem_natRangeFrom _ _ _).mpr ⟨hr1, by omega⟩, ?_⟩
    rw [dite_eq_left p.1.isLt]; exact Prod.ext rfl (Fin.ext hc.symm)

theorem mem_arm1List_of_inArm1 (m : Nat) (q1 : QBox m) {p : Grid2DSite (starL m)}
    (h : inArm1 m q1 p = true) : p ∈ arm1List m q1 := by
  unfold inArm1 at h; simp only [decide_eq_true_eq] at h
  unfold arm1List; simp only [List.mem_append, List.mem_map]
  rcases h with ⟨hr, hc1, hc2⟩ | ⟨hc, hr1, hr2⟩
  · left; refine ⟨p.2.val, (mem_natRangeFrom _ _ _).mpr ⟨by omega, by omega⟩, ?_⟩
    rw [dite_eq_left p.2.isLt]; exact Prod.ext (Fin.ext hr.symm) rfl
  · right; refine ⟨p.1.val, (mem_natRangeFrom _ _ _).mpr ⟨hr1, by omega⟩, ?_⟩
    rw [dite_eq_left p.1.isLt]; exact Prod.ext rfl (Fin.ext hc.symm)

theorem mem_arm2List_of_inArm2 (m : Nat) (q2 : QBox m) {p : Grid2DSite (starL m)}
    (h : inArm2 m q2 p = true) : p ∈ arm2List m q2 := by
  unfold inArm2 at h; simp only [decide_eq_true_eq] at h
  unfold arm2List; simp only [List.mem_append, List.mem_map]
  rcases h with ⟨hc, hr1, hr2⟩ | ⟨hr, hc1, hc2⟩
  · left; refine ⟨p.1.val, (mem_natRangeFrom _ _ _).mpr ⟨by omega, by omega⟩, ?_⟩
    rw [dite_eq_left p.1.isLt]; exact Prod.ext rfl (Fin.ext hc.symm)
  · right; refine ⟨p.2.val, (mem_natRangeFrom _ _ _).mpr ⟨by omega, by omega⟩, ?_⟩
    rw [dite_eq_left p.2.isLt]; exact Prod.ext (Fin.ext hr.symm) rfl

end Star3Embedding

/-! ### Part 5: Concrete `NC^0` Circuits, Constructive Light-Cone Counting, & Unconditional Separation -/

section NC0LowerBound

/-- Concrete fan-in-2 Boolean circuit gate expression of depth `≤ d` over arbitrary input
    variables `In` (allowing arbitrary non-geometric wiring and arbitrary 1- or 2-bit gates). -/
inductive BoolGateExpr (In : Type) : Nat → Type where
  | const {d : Nat} : Bool → BoolGateExpr In d
  | input {d : Nat} : In → BoolGateExpr In d
  | unary {d : Nat} : (Bool → Bool) → BoolGateExpr In d → BoolGateExpr In (d + 1)
  | binary {d : Nat} : (Bool → Bool → Bool) → BoolGateExpr In d → BoolGateExpr In d → BoolGateExpr In (d + 1)

def BoolGateExpr.eval {In : Type} {d : Nat} (assign : In → Bool) : BoolGateExpr In d → Bool
  | .const b => b
  | .input v => assign v
  | .unary op e => op (e.eval assign)
  | .binary op e1 e2 => op (e1.eval assign) (e2.eval assign)

def BoolGateExpr.support {In : Type} {d : Nat} : BoolGateExpr In d → List In
  | .const _ => []
  | .input v => [v]
  | .unary _ e => e.support
  | .binary _ e1 e2 => e1.support ++ e2.support

/-- Every fan-in-2 Boolean circuit gate of depth `≤ d` depends on at most `2^d` input variables. -/
theorem BoolGateExpr.support_length_le {In : Type} :
    ∀ {d : Nat} (e : BoolGateExpr In d), e.support.length ≤ 2 ^ d
  | d, .const _ => Nat.zero_le _
  | d, .input _ => by
      change 1 ≤ 2 ^ d
      exact Nat.one_le_two_pow
  | d + 1, .unary _ e =>
      Nat.le_trans (support_length_le e) (by rw [Nat.pow_succ, Nat.mul_two]; exact Nat.le_add_right _ _)
  | d + 1, .binary _ e1 e2 => by
      simp only [support, List.length_append]
      have h1 := support_length_le e1
      have h2 := support_length_le e2
      rw [Nat.pow_succ, Nat.mul_two]; omega

theorem BoolGateExpr.eval_eq_of_support_agree {In : Type} {a1 a2 : In → Bool} :
    ∀ {d : Nat} (e : BoolGateExpr In d),
      (∀ v, v ∈ e.support → a1 v = a2 v) → e.eval a1 = e.eval a2
  | _, .const _, _ => rfl
  | _, .input v, h => h v (by simp [support])
  | _, .unary op e, h => congrArg op (eval_eq_of_support_agree e h)
  | _, .binary op e1 e2, h => by
      have h1 := eval_eq_of_support_agree e1 (fun v hv => h v (by simp [support, hv]))
      have h2 := eval_eq_of_support_agree e2 (fun v hv => h v (by simp [support, hv]))
      rw [eval, eval, h1, h2]

/-- Input wire alphabet for a 2D `L × L` Hidden Linear Function instance `(A, b)`. -/
inductive Grid2DVar (L : Nat) where
  | diag (p : Grid2DSite L)
  | edge (p q : Grid2DSite L)
  | lin (p : Grid2DSite L)

def evalGrid2DVar {L : Nat} (inst : HLFInstance (L * L)) : Grid2DVar L → Bool
  | .diag p => inst.A (finPairEncode p) (finPairEncode p)
  | .edge p q => if p = q then false else inst.A (finPairEncode p) (finPairEncode q)
  | .lin p => inst.b (finPairEncode p)

/-- Concrete fan-in-2 depth-`d` `NC^0` classical circuit computing `L²` output bits from `2D-HLF`. -/
abbrev NC0Grid2DCircuit (L d : Nat) := Fin (L * L) → BoolGateExpr (Grid2DVar L) d

def NC0Grid2DCircuit.eval {L d : Nat} (F : NC0Grid2DCircuit L d)
    (inst : HLFInstance (L * L)) : Fin (L * L) → Bool :=
  fun w => (F w).eval (evalGrid2DVar inst)

/-- Abstract bounded-light-cone `2D-HLF` classical circuit with diagonal light-cone size `≤ K`. -/
structure BoundedLightCone2D (L K : Nat) where
  eval : HLFInstance (L * L) → (Fin (L * L) → Bool)
  cone : Grid2DSite L → List (Grid2DSite L)
  cone_le : ∀ w : Grid2DSite L, (cone w).length ≤ K
  depends_only_on_cone : ∀ (inst1 inst2 : HLFInstance (L * L)) (w : Grid2DSite L),
    (∀ i j, i ≠ j → inst1.A i j = inst2.A i j) →
    (∀ i, inst1.b i = inst2.b i) →
    (∀ u, u ∈ cone w → inst1.A (finPairEncode u) (finPairEncode u) = inst2.A (finPairEncode u) (finPairEncode u)) →
    eval inst1 (finPairEncode w) = eval inst2 (finPairEncode w)

def extractDiagSites {L : Nat} : List (Grid2DVar L) → List (Grid2DSite L)
  | [] => []
  | .diag p :: tl => p :: extractDiagSites tl
  | .edge _ _ :: tl => extractDiagSites tl
  | .lin _ :: tl => extractDiagSites tl

theorem extractDiagSites_length_le {L : Nat} (vs : List (Grid2DVar L)) :
    (extractDiagSites vs).length ≤ vs.length := by
  induction vs with
  | nil => exact Nat.le_refl 0
  | cons v tl ih => cases v <;> simp [extractDiagSites] <;> omega

theorem mem_extractDiagSites_of_mem {L : Nat} (vs : List (Grid2DVar L)) (p : Grid2DSite L)
    (h : Grid2DVar.diag p ∈ vs) : p ∈ extractDiagSites vs := by
  induction vs with
  | nil => cases h
  | cons v tl ih =>
      simp only [List.mem_cons] at h
      cases v with
      | diag q =>
          rcases h with heq | htl
          · cases heq; simp [extractDiagSites]
          · simp [extractDiagSites, ih htl]
      | edge _ _ =>
          rcases h with heq | htl
          · cases heq
          · exact ih htl
      | lin _ =>
          rcases h with heq | htl
          · cases heq
          · exact ih htl

/-- Every concrete depth-`d` fan-in-2 classical circuit `NC0Grid2DCircuit L d` is a
    `BoundedLightCone2D L (2 ^ d)` circuit. -/
def NC0Grid2DCircuit.toBoundedLightCone {L d : Nat} (F : NC0Grid2DCircuit L d) :
    BoundedLightCone2D L (2 ^ d) where
  eval := F.eval
  cone := fun w => extractDiagSites (F (finPairEncode w)).support
  cone_le := fun w =>
    Nat.le_trans (extractDiagSites_length_le _) (BoolGateExpr.support_length_le _)
  depends_only_on_cone := fun inst1 inst2 w hoff hlin hdiag => by
    unfold NC0Grid2DCircuit.eval
    refine BoolGateExpr.eval_eq_of_support_agree (F (finPairEncode w)) (fun v hv => ?_)
    cases v with
    | diag u =>
        exact hdiag u (mem_extractDiagSites_of_mem _ u hv)
    | edge p q =>
        unfold evalGrid2DVar
        by_cases hpq : p = q
        · simp [hpq]
        · simp only [hpq, ↓reduceIte]
          exact hoff _ _ (fun he => hpq (finPairEncode_injective he))
    | lin p =>
        exact hlin (finPairEncode p)

/-- **Clean (Non-Interacting) Triple Predicate (`isCleanTriple`)**:
    A leaf triple `(q0, q1, q2) ∈ (QBox m)³` is clean for `C` iff:
    - `C.cone (starCenter m)` avoids all three leaves `leaf0 q0, leaf1 q1, leaf2 q2`, AND
    - For every vertex `w` on Arm `k` (`k ∈ {0, 1, 2}`), `C.cone w` avoids both foreign leaves `leaf_j q_j` (`j ≠ k`). -/
def isBadTriple {m K : Nat} (C : BoundedLightCone2D (starL m) K) (q0 q1 q2 : QBox m) : Bool :=
  listHas (C.cone (starCenter m)) (leaf0 m q0) ||
  listHas (C.cone (starCenter m)) (leaf1 m q1) ||
  listHas (C.cone (starCenter m)) (leaf2 m q2) ||
  (arm0List m q0).any (fun w => listHas (C.cone w) (leaf1 m q1)) ||
  (arm0List m q0).any (fun w => listHas (C.cone w) (leaf2 m q2)) ||
  (arm1List m q1).any (fun w => listHas (C.cone w) (leaf0 m q0)) ||
  (arm1List m q1).any (fun w => listHas (C.cone w) (leaf2 m q2)) ||
  (arm2List m q2).any (fun w => listHas (C.cone w) (leaf0 m q0)) ||
  (arm2List m q2).any (fun w => listHas (C.cone w) (leaf1 m q1))

def isCleanTriple {m K : Nat} (C : BoundedLightCone2D (starL m) K) (q0 q1 q2 : QBox m) : Bool :=
  !(isBadTriple C q0 q1 q2)

/-- **Clean-Triple Locality Reduction (`clean_triple_local_ghz_decomp`)**:
    On any clean triple `(q0, q1, q2)`, the `F_2` parity `C.eval(star3HLF ...) · star3Kernel`
    splits into a purely local 3-party classical GHZ strategy `f0(x0) ⊕ f1(x1) ⊕ f2(x2)`. -/
theorem clean_triple_local_ghz_decomp {m K : Nat} (C : BoundedLightCone2D (starL m) K)
    (q0 q1 q2 : QBox m) (hclean : isCleanTriple C q0 q1 q2 = true) :
    ∃ (f0 f1 f2 : Bool → Bool),
      ∀ (x0 x1 x2 : Bool),
        bitVecDot (C.eval (star3HLF m q0 q1 q2 x0 x1 x2)) (star3Kernel m q0 q1 q2 x0 x1 x2) =
          Bool.xor (Bool.xor (f0 x0) (f1 x1)) (f2 x2) := by
  unfold isCleanTriple isBadTriple at hclean
  simp only [Bool.not_eq_true', Bool.or_eq_false_iff] at hclean
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, ha01⟩, ha02⟩, ha10⟩, ha12⟩, ha20⟩, ha21⟩ := hclean
  -- Helper: `star3HLF` off-diagonal edges and `b` are independent of `(x0, x1, x2)`.
  have hoff : ∀ x0 x1 x2 y0 y1 y2 i j, i ≠ j →
      (star3HLF m q0 q1 q2 x0 x1 x2).A i j = (star3HLF m q0 q1 q2 y0 y1 y2).A i j := by
    intro x0 x1 x2 y0 y1 y2 i j hne; simp [star3HLF, hne]
  have hlin : ∀ x0 x1 x2 y0 y1 y2 i,
      (star3HLF m q0 q1 q2 x0 x1 x2).b i = (star3HLF m q0 q1 q2 y0 y1 y2).b i := fun _ _ _ _ _ _ _ => rfl
  -- Center bit is independent of ALL of `(x0, x1, x2)`.
  have hCenter_const : ∀ x0 x1 x2,
      C.eval (star3HLF m q0 q1 q2 x0 x1 x2) (finPairEncode (starCenter m)) =
      C.eval (star3HLF m q0 q1 q2 false false false) (finPairEncode (starCenter m)) := by
    intro x0 x1 x2
    refine C.depends_only_on_cone _ _ (starCenter m) (hoff _ _ _ _ _ _ ) (hlin _ _ _ _ _ _) (fun u hu => ?_)
    have hn0 : u ≠ leaf0 m q0 := fun e => not_mem_of_listHas_false hc0 (e ▸ hu)
    have hn1 : u ≠ leaf1 m q1 := fun e => not_mem_of_listHas_false hc1 (e ▸ hu)
    have hn2 : u ≠ leaf2 m q2 := fun e => not_mem_of_listHas_false hc2 (e ▸ hu)
    simp [star3HLF, star3Diag, hn0, hn1, hn2]
  -- Each Arm `k` bit depends only on `x_k`, via one shared cone-avoidance helper.
  have hConeAvoids : ∀ {w l : Grid2DSite (starL m)} {L : List (Grid2DSite (starL m))},
      w ∈ L → L.any (fun u => listHas (C.cone u) l) = false → ∀ u ∈ C.cone w, u ≠ l := by
    intro w l L hmem hany u hu heq
    cases h : listHas (C.cone w) l with
    | false => exact not_mem_of_listHas_false h (heq ▸ hu)
    | true =>
        have htrue : L.any (fun u => listHas (C.cone u) l) = true := List.any_eq_true.mpr ⟨w, hmem, h⟩
        rw [hany] at htrue; cases htrue
  have hArm0_local : ∀ w x0 x1 x2, inArm0 m q0 w = true →
      C.eval (star3HLF m q0 q1 q2 x0 x1 x2) (finPairEncode w) =
      C.eval (star3HLF m q0 q1 q2 x0 false false) (finPairEncode w) := fun w x0 x1 x2 hw =>
    C.depends_only_on_cone _ _ w (hoff _ _ _ _ _ _) (hlin _ _ _ _ _ _) (fun u hu => by
      have hn1 := hConeAvoids (mem_arm0List_of_inArm0 m q0 hw) ha01 u hu
      have hn2 := hConeAvoids (mem_arm0List_of_inArm0 m q0 hw) ha02 u hu
      simp [star3HLF, star3Diag, hn1, hn2])
  have hArm1_local : ∀ w x0 x1 x2, inArm1 m q1 w = true →
      C.eval (star3HLF m q0 q1 q2 x0 x1 x2) (finPairEncode w) =
      C.eval (star3HLF m q0 q1 q2 false x1 false) (finPairEncode w) := fun w x0 x1 x2 hw =>
    C.depends_only_on_cone _ _ w (hoff _ _ _ _ _ _) (hlin _ _ _ _ _ _) (fun u hu => by
      have hn0 := hConeAvoids (mem_arm1List_of_inArm1 m q1 hw) ha10 u hu
      have hn2 := hConeAvoids (mem_arm1List_of_inArm1 m q1 hw) ha12 u hu
      simp [star3HLF, star3Diag, hn0, hn2])
  have hArm2_local : ∀ w x0 x1 x2, inArm2 m q2 w = true →
      C.eval (star3HLF m q0 q1 q2 x0 x1 x2) (finPairEncode w) =
      C.eval (star3HLF m q0 q1 q2 false false x2) (finPairEncode w) := fun w x0 x1 x2 hw =>
    C.depends_only_on_cone _ _ w (hoff _ _ _ _ _ _) (hlin _ _ _ _ _ _) (fun u hu => by
      have hn0 := hConeAvoids (mem_arm2List_of_inArm2 m q2 hw) ha20 u hu
      have hn1 := hConeAvoids (mem_arm2List_of_inArm2 m q2 hw) ha21 u hu
      simp [star3HLF, star3Diag, hn0, hn1])
  -- Define the three purely local Boolean strategies `(f0, f1, f2)`.
  let f0 : Bool → Bool := fun x0 =>
    finXor (fun i : Fin (starL m * starL m) =>
      let w := finPairSplit i
      let z := C.eval (star3HLF m q0 q1 q2 x0 false false) i
      if w = starCenter m then C.eval (star3HLF m q0 q1 q2 false false false) i
      else if inArm0 m q0 w then
        z && (if decide ((w.1.val + w.2.val) % 2 = 1) then x0 else true)
      else false)
  let f1 : Bool → Bool := fun x1 =>
    finXor (fun i : Fin (starL m * starL m) =>
      let w := finPairSplit i
      let z := C.eval (star3HLF m q0 q1 q2 false x1 false) i
      if inArm1 m q1 w then
        z && (if decide ((w.1.val + w.2.val) % 2 = 1) then x1 else true)
      else false)
  let f2 : Bool → Bool := fun x2 =>
    finXor (fun i : Fin (starL m * starL m) =>
      let w := finPairSplit i
      let z := C.eval (star3HLF m q0 q1 q2 false false x2) i
      if inArm2 m q2 w then
        z && (if decide ((w.1.val + w.2.val) % 2 = 1) then x2 else true)
      else false)
  refine ⟨f0, f1, f2, fun x0 x1 x2 => ?_⟩
  dsimp only [f0, f1, f2, bitVecDot, bitVecDot, finXor]
  rw [← finXor_xor, ← finXor_xor]
  refine finXor_congr (fun i => ?_)
  have hi : i = finPairEncode (finPairSplit i) := (finPairEncode_split i).symm
  generalize finPairSplit i = w at hi ⊢
  have hdisj := star3_arms_disjoint m q0 q1 q2 w
  unfold star3Kernel star3KernelSite; dsimp only
  rw [hi, finPairSplit_encode]
  by_cases hC : w = starCenter m
  · have ⟨_, hn1, hn2⟩ := hdisj.1 hC
    subst hC
    simp only [hn1, hn2, ↓reduceIte, Bool.and_true, Bool.xor_false, Bool.false_eq_true]
    rw [hCenter_const]
  · simp only [hC, ↓reduceIte]
    cases ha0 : inArm0 m q0 w with
    | true =>
        have ⟨hn1, hn2⟩ := hdisj.2.1 ha0
        simp only [hn1, hn2, ↓reduceIte, Bool.xor_false, Bool.false_eq_true]
        rw [hArm0_local w x0 x1 x2 ha0]
    | false =>
        cases ha1 : inArm1 m q1 w with
        | true =>
            have hn2 := hdisj.2.2 ha1
            simp only [hn2, ↓reduceIte, Bool.false_xor, Bool.xor_false, Bool.false_eq_true]
            rw [hArm1_local w x0 x1 x2 ha1]
        | false =>
            cases ha2 : inArm2 m q2 w with
            | true =>
                simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_xor]
                rw [hArm2_local w x0 x1 x2 ha2]
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.false_xor]

/-- Number of the 4 valid GHZ inputs on which `C` solves `star3HLF m q0 q1 q2`. -/
def star3WinCount {m K : Nat} (C : BoundedLightCone2D (starL m) K) (q0 q1 q2 : QBox m) : Nat :=
  finSum (fun k : Fin 4 =>
    let t := ghzValidTriple k
    bNat (solvesHLFBool (star3HLF m q0 q1 q2 t.1 t.2.1 t.2.2)
      (C.eval (star3HLF m q0 q1 q2 t.1 t.2.1 t.2.2))))

/-- On every clean triple `(q0, q1, q2)`, `C` solves AT MOST `3` of the `4` valid GHZ instances. -/
theorem clean_triple_wins_at_most_three {m K : Nat} (C : BoundedLightCone2D (starL m) K)
    (q0 q1 q2 : QBox m) (hclean : isCleanTriple C q0 q1 q2 = true) :
    star3WinCount C q0 q1 q2 ≤ 3 := by
  obtain ⟨f0, f1, f2, hloc⟩ := clean_triple_local_ghz_decomp C q0 q1 q2 hclean
  have hle : star3WinCount C q0 q1 q2 ≤ localGHZWinCount f0 f1 f2 := by
    unfold star3WinCount localGHZWinCount
    refine finSum_nat_le (fun k => ?_)
    dsimp only
    let t := ghzValidTriple k
    have hval := ghzValidTriple_valid k
    cases hs : solvesHLFBool (star3HLF m q0 q1 q2 t.1 t.2.1 t.2.2)
        (C.eval (star3HLF m q0 q1 q2 t.1 t.2.1 t.2.2)) with
    | false => exact Nat.zero_le _
    | true =>
        have hsol := (solvesHLFBool_eq_true_iff _ _).mp hs
        have hker := star3Kernel_in_kernel m q0 q1 q2 t.1 t.2.1 t.2.2 hval
        have hdot := hsol _ hker
        rw [hloc t.1 t.2.1 t.2.2, star3Kernel_hiddenLinear m q0 q1 q2 t.1 t.2.1 t.2.2 hval] at hdot
        have hw : winsGHZBool t.1 t.2.1 t.2.2 (f0 t.1) (f1 t.2.1) (f2 t.2.2) = true :=
          (winsGHZBool_eq_true_iff _ _ _ _ _ _).mpr hdot
        dsimp only [t] at hw ⊢
        rw [hw]; exact Nat.le_refl 1
  exact Nat.le_trans hle (local_deterministic_strategy_wins_at_most_three f0 f1 f2)

/-- On every clean triple, there exists a valid GHZ input on which `C` fails `2D-HLF`. -/
theorem clean_triple_refutes_deterministic {m K : Nat} (C : BoundedLightCone2D (starL m) K)
    (q0 q1 q2 : QBox m) (hclean : isCleanTriple C q0 q1 q2 = true) :
    ∃ (x0 x1 x2 : Bool), ValidGHZInput x0 x1 x2 ∧
      ¬ SolvesHLF (star3HLF m q0 q1 q2 x0 x1 x2) (C.eval (star3HLF m q0 q1 q2 x0 x1 x2)) := by
  have hle := clean_triple_wins_at_most_three C q0 q1 q2 hclean
  have hnotall : ¬ (∀ k : Fin 4,
      solvesHLFBool (star3HLF m q0 q1 q2 (ghzValidTriple k).1 (ghzValidTriple k).2.1 (ghzValidTriple k).2.2)
        (C.eval (star3HLF m q0 q1 q2 (ghzValidTriple k).1 (ghzValidTriple k).2.1 (ghzValidTriple k).2.2)) = true) := by
    intro hall
    have h4 : star3WinCount C q0 q1 q2 = 4 := by
      unfold star3WinCount
      rw [finSum_nat_congr (g := fun _ => 1) (fun k => by dsimp only; rw [hall k]; rfl), finSum_nat_const]
    omega
  -- Constructively inspect all 4 valid triples `0, 1, 2, 3` (zero `Classical.choice`)
  let check := fun k : Fin 4 =>
    solvesHLFBool (star3HLF m q0 q1 q2 (ghzValidTriple k).1 (ghzValidTriple k).2.1 (ghzValidTriple k).2.2)
      (C.eval (star3HLF m q0 q1 q2 (ghzValidTriple k).1 (ghzValidTriple k).2.1 (ghzValidTriple k).2.2))
  cases h0 : check ⟨0, by decide⟩
  · exact ⟨false, false, false, rfl, fun h => by
      have := (solvesHLFBool_eq_true_iff _ _).mpr h; rw [show check ⟨0, by decide⟩ = true from this] at h0; cases h0⟩
  · cases h1 : check ⟨1, by decide⟩
    · exact ⟨false, true, true, rfl, fun h => by
        have := (solvesHLFBool_eq_true_iff _ _).mpr h; rw [show check ⟨1, by decide⟩ = true from this] at h1; cases h1⟩
    · cases h2 : check ⟨2, by decide⟩
      · exact ⟨true, false, true, rfl, fun h => by
          have := (solvesHLFBool_eq_true_iff _ _).mpr h; rw [show check ⟨2, by decide⟩ = true from this] at h2; cases h2⟩
      · cases h3 : check ⟨3, by decide⟩
        · exact ⟨true, true, false, rfl, fun h => by
            have := (solvesHLFBool_eq_true_iff _ _).mpr h; rw [show check ⟨3, by decide⟩ = true from this] at h3; cases h3⟩
        · exfalso; apply hnotall; intro k
          have hk : k = ⟨0, by decide⟩ ∨ k = ⟨1, by decide⟩ ∨ k = ⟨2, by decide⟩ ∨ k = ⟨3, by decide⟩ := by
            rcases k with ⟨v, hv⟩; rcases (show v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 by omega) with rfl | rfl | rfl | rfl <;> simp
          rcases hk with rfl | rfl | rfl | rfl <;> assumption

/-! #### Constructive Pigeonhole & Bad-Triple Counting (`≤ 24 K m^5 + 3 K m^4` out of `m^6`) -/

/-- Constructive injective-hit bound: an injective map `f : Fin M → α` hits a fixed value `a`
    at most once. -/
private theorem countFinEq_le_one {M : Nat} {α : Type} [DecidableEq α]
    (f : Fin M → α) (hf : ∀ i j, f i = f j → i = j) (a : α) :
    finSum (fun i : Fin M => bNat (decide (f i = a))) ≤ 1 := by
  induction M with
  | zero => exact Nat.zero_le 1
  | succ M ih =>
      simp only [finSum]
      by_cases hlast : f (Fin.last M) = a
      · have hpre : finSum (fun i : Fin M => bNat (decide (f i.castSucc = a))) = 0 := by
          refine finSum_nat_eq_zero (fun i => ?_)
          have hne : f i.castSucc ≠ a := fun he =>
            Fin.castSucc_ne_last i (hf i.castSucc (Fin.last M) (he.trans hlast.symm))
          simp [hne, bNat]
        rw [hpre, hlast]; simp [bNat]
      · have h1 := ih (fun i => f i.castSucc) (fun i j h => Fin.castSucc_inj.mp (hf _ _ h))
        simp only [hlast, decide_false, bNat, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact h1

/-- Constructive list-hit bound: an injective map `f : Fin M → α` lands inside `L : List α`
    for at most `L.length` indices. -/
theorem countFinHitList_le {M : Nat} {α : Type} [DecidableEq α]
    (f : Fin M → α) (hf : ∀ i j, f i = f j → i = j) (L : List α) :
    finSum (fun i : Fin M => bNat (listHas L (f i))) ≤ L.length := by
  induction L with
  | nil =>
      have h0 : finSum (fun i : Fin M => bNat (listHas ([] : List α) (f i))) = 0 :=
        finSum_nat_eq_zero (fun _ => rfl)
      rw [h0]; exact Nat.le_refl 0
  | cons a tl ih =>
      have hstep : ∀ i : Fin M,
          bNat (listHas (a :: tl) (f i)) ≤ bNat (decide (f i = a)) + bNat (listHas tl (f i)) := by
        intro i
        rw [listHas_cons]
        by_cases h : f i = a
        · have heq : a = f i := h.symm
          rw [decide_eq_true heq, decide_eq_true h, Bool.true_or]
          cases listHas tl (f i) <;> decide
        · have hne : a ≠ f i := Ne.symm h
          rw [decide_eq_false hne, decide_eq_false h, Bool.false_or]
          cases listHas tl (f i) <;> decide
      have hsum := finSum_nat_le hstep
      rw [finSum_nat_add] at hsum
      have h1 := countFinEq_le_one f hf a
      simp only [List.length_cons]
      omega

/-- Constructive union-over-arm bound: scanning an arm list `arm` of length `≤ 4m` where each
    site `w` has `|(C.cone w)| ≤ K` hits an injective leaf map at most `4 * m * K` times. -/
private theorem countFinHitArm_le {m K : Nat} (C : BoundedLightCone2D (starL m) K)
    (leaf : QBox m → Grid2DSite (starL m))
    (hleaf : ∀ p q, leaf p = leaf q → p = q)
    (arm : List (Grid2DSite (starL m))) :
    finSum (fun j : Fin (m * m) => bNat (arm.any (fun w => listHas (C.cone w) (leaf (finPairSplit j))))) ≤
      arm.length * K := by
  induction arm with
  | nil =>
      have h0 : finSum (fun j : Fin (m * m) =>
          bNat (([] : List (Grid2DSite (starL m))).any (fun w => listHas (C.cone w) (leaf (finPairSplit j))))) = 0 :=
        finSum_nat_eq_zero (fun _ => rfl)
      rw [h0]; exact Nat.zero_le _
  | cons w tl ih =>
      have hstep : ∀ j : Fin (m * m),
          bNat ((w :: tl).any (fun u => listHas (C.cone u) (leaf (finPairSplit j)))) ≤
          bNat (listHas (C.cone w) (leaf (finPairSplit j))) +
          bNat (tl.any (fun u => listHas (C.cone u) (leaf (finPairSplit j)))) := by
        intro j; simp only [List.any_cons]
        cases listHas (C.cone w) (leaf (finPairSplit j)) <;>
        cases tl.any (fun u => listHas (C.cone u) (leaf (finPairSplit j))) <;> decide
      have hsum := finSum_nat_le hstep
      rw [finSum_nat_add] at hsum
      have hinj : ∀ i j : Fin (m * m), leaf (finPairSplit i) = leaf (finPairSplit j) → i = j := by
        intro i j h; have hs := hleaf _ _ h
        rw [← finPairEncode_split i, ← finPairEncode_split j, hs]
      have hw : finSum (fun j : Fin (m * m) => bNat (listHas (C.cone w) (leaf (finPairSplit j)))) ≤ K :=
        Nat.le_trans (countFinHitList_le (fun j => leaf (finPairSplit j)) hinj (C.cone w)) (C.cone_le w)
      simp only [List.length_cons, Nat.succ_mul]
      omega

/-- Total number of bad triples `(q0, q1, q2) ∈ (QBox m)³` (`m^6` total triples). -/
def badTripleCount {m K : Nat} (C : BoundedLightCone2D (starL m) K) : Nat :=
  finSum (fun i0 : Fin (m * m) =>
    finSum (fun i1 : Fin (m * m) =>
      finSum (fun i2 : Fin (m * m) =>
        bNat (isBadTriple C (finPairSplit i0) (finPairSplit i1) (finPairSplit i2)))))

/-- Total number of clean triples `(q0, q1, q2) ∈ (QBox m)³`. -/
def cleanTripleCount {m K : Nat} (C : BoundedLightCone2D (starL m) K) : Nat :=
  finSum (fun i0 : Fin (m * m) =>
    finSum (fun i1 : Fin (m * m) =>
      finSum (fun i2 : Fin (m * m) =>
        bNat (isCleanTriple C (finPairSplit i0) (finPairSplit i1) (finPairSplit i2)))))

theorem clean_add_bad_eq_m6 {m K : Nat} (C : BoundedLightCone2D (starL m) K) :
    cleanTripleCount C + badTripleCount C = m ^ 6 := by
  unfold cleanTripleCount badTripleCount isCleanTriple
  simp only [← finSum_nat_add]
  have h1 : ∀ i0 i1 i2 : Fin (m * m),
      bNat (!(isBadTriple C (finPairSplit i0) (finPairSplit i1) (finPairSplit i2))) +
      bNat (isBadTriple C (finPairSplit i0) (finPairSplit i1) (finPairSplit i2)) = 1 := by
    intro i0 i1 i2; cases isBadTriple C (finPairSplit i0) (finPairSplit i1) (finPairSplit i2) <;> rfl
  simp only [h1, finSum_nat_const, Nat.mul_one]
  have hpow : m * m * (m * m * (m * m)) = m ^ 6 := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
  exact hpow

/-- **Constructive Bad-Triple Counting Theorem (`badTripleCount_le`)**:
    For every `m : Nat`, every cone bound `K : Nat`, and every `C : BoundedLightCone2D (starL m) K`:
    `badTripleCount C ≤ 24 * K * m ^ 5 + 3 * K * m ^ 4`. -/
theorem badTripleCount_le {m K : Nat} (C : BoundedLightCone2D (starL m) K) :
    badTripleCount C ≤ 24 * K * m ^ 5 + 3 * K * m ^ 4 := by
  have bOr_le : ∀ a b : Bool, bNat (a || b) ≤ bNat a + bNat b := by
    intro a b; cases a <;> cases b <;> decide
  have hpt : ∀ i0 i1 i2 : Fin (m * m),
      bNat (isBadTriple C (finPairSplit i0) (finPairSplit i1) (finPairSplit i2)) ≤
      bNat (listHas (C.cone (starCenter m)) (leaf0 m (finPairSplit i0))) +
      bNat (listHas (C.cone (starCenter m)) (leaf1 m (finPairSplit i1))) +
      bNat (listHas (C.cone (starCenter m)) (leaf2 m (finPairSplit i2))) +
      bNat ((arm0List m (finPairSplit i0)).any (fun w => listHas (C.cone w) (leaf1 m (finPairSplit i1)))) +
      bNat ((arm0List m (finPairSplit i0)).any (fun w => listHas (C.cone w) (leaf2 m (finPairSplit i2)))) +
      bNat ((arm1List m (finPairSplit i1)).any (fun w => listHas (C.cone w) (leaf0 m (finPairSplit i0)))) +
      bNat ((arm1List m (finPairSplit i1)).any (fun w => listHas (C.cone w) (leaf2 m (finPairSplit i2)))) +
      bNat ((arm2List m (finPairSplit i2)).any (fun w => listHas (C.cone w) (leaf0 m (finPairSplit i0)))) +
      bNat ((arm2List m (finPairSplit i2)).any (fun w => listHas (C.cone w) (leaf1 m (finPairSplit i1)))) := by
    intro i0 i1 i2; unfold isBadTriple
    repeat (refine Nat.le_trans (bOr_le _ _) (Nat.add_le_add_right ?_ _))
    exact Nat.le_refl _
  have hsum := finSum_nat_le (fun i0 => finSum_nat_le (fun i1 => finSum_nat_le (fun i2 => hpt i0 i1 i2)))
  simp only [finSum_nat_add] at hsum
  have hM5 : m * m * (m * m * (4 * m * K)) = 4 * K * m ^ 5 := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
  have hKM4 : m * m * (m * m * K) = K * m ^ 4 := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
  have hCenterBound : ∀ (leaf : QBox m → Grid2DSite (starL m)), (∀ p q, leaf p = leaf q → p = q) →
      m * m * (m * m * finSum (fun i : Fin (m * m) =>
        bNat (listHas (C.cone (starCenter m)) (leaf (finPairSplit i))))) ≤ K * m ^ 4 := by
    intro leaf hinj
    have hinj' : ∀ i j : Fin (m * m), leaf (finPairSplit i) = leaf (finPairSplit j) → i = j := fun i j h => by
      have := hinj _ _ h; rw [← finPairEncode_split i, ← finPairEncode_split j, this]
    have h1 := Nat.le_trans (countFinHitList_le _ hinj' (C.cone (starCenter m))) (C.cone_le (starCenter m))
    calc m * m * (m * m * finSum (fun i => bNat (listHas (C.cone (starCenter m)) (leaf (finPairSplit i)))))
        ≤ m * m * (m * m * K) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1)
      _ = K * m ^ 4 := hKM4
  have hArmBound : ∀ (arm : QBox m → List (Grid2DSite (starL m))) (leaf : QBox m → Grid2DSite (starL m)),
      (∀ q, (arm q).length ≤ 4 * m) → (∀ p q, leaf p = leaf q → p = q) →
      m * m * finSum (fun i : Fin (m * m) => finSum (fun j : Fin (m * m) =>
        bNat ((arm (finPairSplit i)).any (fun w => listHas (C.cone w) (leaf (finPairSplit j)))))) ≤
        4 * K * m ^ 5 := by
    intro arm leaf hlen hinj
    calc m * m * finSum (fun i => finSum (fun j =>
            bNat ((arm (finPairSplit i)).any (fun w => listHas (C.cone w) (leaf (finPairSplit j))))))
        ≤ m * m * finSum (fun _ : Fin (m * m) => 4 * m * K) :=
          Nat.mul_le_mul_left _ (finSum_nat_le (fun i =>
            Nat.le_trans (countFinHitArm_le C leaf hinj (arm (finPairSplit i)))
              (Nat.mul_le_mul_right K (hlen (finPairSplit i)))))
      _ = m * m * (m * m * (4 * m * K)) := by rw [finSum_nat_const]
      _ = 4 * K * m ^ 5 := hM5
  have hC0 : finSum (fun i0 : Fin (m * m) => finSum (fun _ : Fin (m * m) => finSum (fun _ : Fin (m * m) =>
      bNat (listHas (C.cone (starCenter m)) (leaf0 m (finPairSplit i0)))))) ≤ K * m ^ 4 := by
    simp only [finSum_nat_const, finSum_nat_mul_left]; exact hCenterBound (leaf0 m) (fun _ _ => leaf0_inj m)
  have hC1 : finSum (fun _ : Fin (m * m) => finSum (fun i1 : Fin (m * m) => finSum (fun _ : Fin (m * m) =>
      bNat (listHas (C.cone (starCenter m)) (leaf1 m (finPairSplit i1)))))) ≤ K * m ^ 4 := by
    simp only [finSum_nat_const, finSum_nat_mul_left]; exact hCenterBound (leaf1 m) (fun _ _ => leaf1_inj m)
  have hC2 : finSum (fun _ : Fin (m * m) => finSum (fun _ : Fin (m * m) => finSum (fun i2 : Fin (m * m) =>
      bNat (listHas (C.cone (starCenter m)) (leaf2 m (finPairSplit i2)))))) ≤ K * m ^ 4 := by
    simp only [finSum_nat_const]; exact hCenterBound (leaf2 m) (fun _ _ => leaf2_inj m)
  have hA01 : finSum (fun i0 : Fin (m * m) => finSum (fun i1 : Fin (m * m) => finSum (fun _ : Fin (m * m) =>
      bNat ((arm0List m (finPairSplit i0)).any (fun w => listHas (C.cone w) (leaf1 m (finPairSplit i1))))))) ≤ 4 * K * m ^ 5 := by
    simp only [finSum_nat_const, finSum_nat_mul_left]; exact hArmBound (arm0List m) (leaf1 m) (arm0List_length_le m) (fun _ _ => leaf1_inj m)
  have hA02 : finSum (fun i0 : Fin (m * m) => finSum (fun _ : Fin (m * m) => finSum (fun i2 : Fin (m * m) =>
      bNat ((arm0List m (finPairSplit i0)).any (fun w => listHas (C.cone w) (leaf2 m (finPairSplit i2))))))) ≤ 4 * K * m ^ 5 := by
    simp only [finSum_nat_const, finSum_nat_mul_left]; exact hArmBound (arm0List m) (leaf2 m) (arm0List_length_le m) (fun _ _ => leaf2_inj m)
  have hA10 : finSum (fun i0 : Fin (m * m) => finSum (fun i1 : Fin (m * m) => finSum (fun _ : Fin (m * m) =>
      bNat ((arm1List m (finPairSplit i1)).any (fun w => listHas (C.cone w) (leaf0 m (finPairSplit i0))))))) ≤ 4 * K * m ^ 5 := by
    simp only [finSum_nat_const, finSum_nat_mul_left]; rw [finSum_nat_comm]; exact hArmBound (arm1List m) (leaf0 m) (arm1List_length_le m) (fun _ _ => leaf0_inj m)
  have hA12 : finSum (fun _ : Fin (m * m) => finSum (fun i1 : Fin (m * m) => finSum (fun i2 : Fin (m * m) =>
      bNat ((arm1List m (finPairSplit i1)).any (fun w => listHas (C.cone w) (leaf2 m (finPairSplit i2))))))) ≤ 4 * K * m ^ 5 := by
    simp only [finSum_nat_const]; exact hArmBound (arm1List m) (leaf2 m) (arm1List_length_le m) (fun _ _ => leaf2_inj m)
  have hA20 : finSum (fun i0 : Fin (m * m) => finSum (fun _ : Fin (m * m) => finSum (fun i2 : Fin (m * m) =>
      bNat ((arm2List m (finPairSplit i2)).any (fun w => listHas (C.cone w) (leaf0 m (finPairSplit i0))))))) ≤ 4 * K * m ^ 5 := by
    simp only [finSum_nat_const, finSum_nat_mul_left]; rw [finSum_nat_comm]; exact hArmBound (arm2List m) (leaf0 m) (arm2List_length_le m) (fun _ _ => leaf0_inj m)
  have hA21 : finSum (fun _ : Fin (m * m) => finSum (fun i1 : Fin (m * m) => finSum (fun i2 : Fin (m * m) =>
      bNat ((arm2List m (finPairSplit i2)).any (fun w => listHas (C.cone w) (leaf1 m (finPairSplit i1))))))) ≤ 4 * K * m ^ 5 := by
    simp only [finSum_nat_const]; rw [finSum_nat_comm]; exact hArmBound (arm2List m) (leaf1 m) (arm2List_length_le m) (fun _ _ => leaf1_inj m)
  have hfinal : badTripleCount C ≤
      K * m ^ 4 + K * m ^ 4 + K * m ^ 4 +
      4 * K * m ^ 5 + 4 * K * m ^ 5 + 4 * K * m ^ 5 +
      4 * K * m ^ 5 + 4 * K * m ^ 5 + 4 * K * m ^ 5 := by
    unfold badTripleCount; omega
  have h3 : K * m ^ 4 + K * m ^ 4 + K * m ^ 4 = 3 * K * m ^ 4 := by
    rw [show 3 * K * m ^ 4 = (1 + 1 + 1) * (K * m ^ 4) by rw [Nat.mul_assoc]]
    simp only [Nat.add_mul, Nat.one_mul]
  have h24 : 4 * K * m ^ 5 + 4 * K * m ^ 5 + 4 * K * m ^ 5 +
      4 * K * m ^ 5 + 4 * K * m ^ 5 + 4 * K * m ^ 5 = 24 * K * m ^ 5 := by
    rw [show 24 * K * m ^ 5 = (4 + 4 + 4 + 4 + 4 + 4) * (K * m ^ 5) by rw [Nat.mul_assoc]]
    simp only [Nat.add_mul, Nat.mul_assoc]
  omega

/-- Threshold arithmetic: `m ≥ 25 * K + 1` guarantees `24 * K * m^5 + 3 * K * m^4 < m^6`. -/
theorem star3_threshold_lt (m K : Nat) (hm : 25 * K + 1 ≤ m) :
    24 * K * m ^ 5 + 3 * K * m ^ 4 < m ^ 6 := by
  have hm_pos : 0 < m := by omega
  have hm4_pos : 0 < m ^ 4 := Nat.pow_pos hm_pos
  have h1 : 24 * K * m + 3 * K < m * m := by
    have hmul : (24 * K + 1) * m ≤ m * m := Nat.mul_le_mul_right m (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  have h2 : (24 * K * m + 3 * K) * m ^ 4 < (m * m) * m ^ 4 :=
    Nat.mul_lt_mul_of_pos_right h1 hm4_pos
  have hL : (24 * K * m + 3 * K) * m ^ 4 = 24 * K * m ^ 5 + 3 * K * m ^ 4 := by
    rw [Nat.add_mul]
    have h5 : m * m ^ 4 = m ^ 5 := by simp [Nat.pow_succ]; ac_rfl
    congr 1; rw [Nat.mul_assoc, h5]
  have hR : (m * m) * m ^ 4 = m ^ 6 := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
  omega

/-- **Constructive Clean-Triple Existence Theorem (`exists_clean_triple_of_large_grid`)**:
    Whenever `24 * K * m^5 + 3 * K * m^4 < m^6` (in particular for ALL `m ≥ 25 * K + 1`),
    there constructively EXISTS a clean leaf triple `(q0, q1, q2) ∈ (QBox m)³`. -/
theorem exists_clean_triple_of_large_grid {m K : Nat}
    (C : BoundedLightCone2D (starL m) K) (hbound : 24 * K * m ^ 5 + 3 * K * m ^ 4 < m ^ 6) :
    ∃ (q0 q1 q2 : QBox m), isCleanTriple C q0 q1 q2 = true := by
  have hclean_pos : 0 < cleanTripleCount C := by
    have hsum := clean_add_bad_eq_m6 C
    have hbad := badTripleCount_le C
    omega
  obtain ⟨i0, hi0⟩ := finSum_nat_exists_pos _ hclean_pos
  obtain ⟨i1, hi1⟩ := finSum_nat_exists_pos _ hi0
  obtain ⟨i2, hi2⟩ := finSum_nat_exists_pos _ hi1
  refine ⟨finPairSplit i0, finPairSplit i1, finPairSplit i2, ?_⟩
  cases hc : isCleanTriple C (finPairSplit i0) (finPairSplit i1) (finPairSplit i2)
  · rw [hc] at hi2; simp [bNat] at hi2
  · rfl

/-- **Flagship Theorem 1 — Unconditional `QNC^0` vs. `NC^0` Separation (`nc0_cannot_solve_2d_hlf`)**:
    For every classical depth `d : Nat`, every grid parameter `m ≥ 25 * 2^d + 1`
    (`L = 4m + 1`), and every arbitrary (non-geometric) fan-in-2 depth-`d` classical Boolean
    circuit `F : NC0Grid2DCircuit (4 * m + 1) d`:
    1. There EXISTS a 2D-grid-supported `2D-HLF` instance `inst` on `(4m + 1) × (4m + 1)` on which
       `F` outputs an INVALID solution (`¬ SolvesHLF inst (F.eval inst)`), AND
    2. On every 2D-grid-supported `2D-HLF` instance (including `inst`), the explicit depth-6
       2D nearest-neighbor Clifford `QNC^0` circuit `depth6QNC0Mat` succeeds with exact
       probability **`1`** (`100%`). -/
theorem nc0_cannot_solve_2d_hlf (d m : Nat) (hm : 25 * 2 ^ d + 1 ≤ m)
    (F : NC0Grid2DCircuit (starL m) d) :
    (∃ inst : HLFInstance (starL m * starL m),
      IsGridSupported (starL m) inst ∧ ¬ SolvesHLF inst (F.eval inst)) ∧
    (∀ inst : HLFInstance (starL m * starL m), IsGridSupported (starL m) inst →
      finSum (fun idx : Fin (2 ^ (starL m * starL m)) =>
        if solvesHLFBool inst (basisBits idx) then
          normSq (cMatVec (depth6QNC0Mat (starL m) inst) (cStdKet (zeroBasis (starL m * starL m))) idx)
        else (0 : DyadicQ)) = 1) := by
  refine ⟨?_, fun inst hgrid => depth6_qnc0_solves_2d_hlf_with_certainty (starL m) inst hgrid⟩
  let C := F.toBoundedLightCone
  obtain ⟨q0, q1, q2, hclean⟩ := exists_clean_triple_of_large_grid C (star3_threshold_lt m (2 ^ d) hm)
  obtain ⟨x0, x1, x2, hval, hfail⟩ := clean_triple_refutes_deterministic C q0 q1 q2 hclean
  exact ⟨star3HLF m q0 q1 q2 x0 x1 x2, star3HLF_gridSupported m q0 q1 q2 x0 x1 x2, hfail⟩

/-- **Flagship Theorem 2 — Randomized Shared-Randomness Fixed-Cone `RNC^0` `≤ 3/4` Bound
    (`rnc0_fixed_cone_max_three_quarters`)**:
    Consider any randomized depth-`d` `NC^0` circuit family `F_r` (`r : Fin M`, arbitrary
    randomness space `M`) whose output light cones on the diagonal inputs are fixed (`cone w`
    of size `≤ K` independent of `r` — e.g. any single depth-`d` circuit taking `(inst, r)`
    as inputs). Whenever `m ≥ 25 * K + 1`, there EXISTS a fixed 3-quadrant star `(q0, q1, q2)`
    such that across all `4 * M` pairs `(valid GHZ input, random tape r)`, `F` wins AT MOST
    `3 * M` trials (`≤ 3/4` success probability). -/
theorem rnc0_fixed_cone_max_three_quarters {m K M : Nat} (hm : 25 * K + 1 ≤ m)
    (cone : Grid2DSite (starL m) → List (Grid2DSite (starL m)))
    (hcone_le : ∀ w, (cone w).length ≤ K)
    (evalR : Fin M → HLFInstance (starL m * starL m) → (Fin (starL m * starL m) → Bool))
    (hdep : ∀ (r : Fin M) (inst1 inst2 : HLFInstance (starL m * starL m)) (w : Grid2DSite (starL m)),
      (∀ i j, i ≠ j → inst1.A i j = inst2.A i j) →
      (∀ i, inst1.b i = inst2.b i) →
      (∀ u, u ∈ cone w → inst1.A (finPairEncode u) (finPairEncode u) = inst2.A (finPairEncode u) (finPairEncode u)) →
      evalR r inst1 (finPairEncode w) = evalR r inst2 (finPairEncode w)) :
    ∃ (q0 q1 q2 : QBox m),
      finSum (fun r : Fin M =>
        finSum (fun k : Fin 4 =>
          let t := ghzValidTriple k
          bNat (solvesHLFBool (star3HLF m q0 q1 q2 t.1 t.2.1 t.2.2)
            (evalR r (star3HLF m q0 q1 q2 t.1 t.2.1 t.2.2))))) ≤ 3 * M := by
  -- Use a dummy `BoundedLightCone2D` with the shared `cone` to locate ONE clean triple `(q0, q1, q2)`.
  let C0 : BoundedLightCone2D (starL m) K :=
    ⟨fun _ _ => false, cone, hcone_le, fun _ _ _ _ _ _ => rfl⟩
  obtain ⟨q0, q1, q2, hclean⟩ := exists_clean_triple_of_large_grid C0 (star3_threshold_lt m K hm)
  refine ⟨q0, q1, q2, ?_⟩
  have hperR : ∀ r : Fin M,
      finSum (fun k : Fin 4 =>
        let t := ghzValidTriple k
        bNat (solvesHLFBool (star3HLF m q0 q1 q2 t.1 t.2.1 t.2.2)
          (evalR r (star3HLF m q0 q1 q2 t.1 t.2.1 t.2.2)))) ≤ 3 := by
    intro r
    let Cr : BoundedLightCone2D (starL m) K := ⟨evalR r, cone, hcone_le, hdep r⟩
    exact clean_triple_wins_at_most_three Cr q0 q1 q2 hclean
  calc finSum (fun r : Fin M => _)
      ≤ finSum (fun _ : Fin M => 3) := finSum_nat_le hperR
    _ = M * 3 := finSum_nat_const M 3
    _ = 3 * M := Nat.mul_comm M 3

/-- Total wins of a `BoundedLightCone2D` circuit across all `4 * m^6` uniform star `2D-HLF` instances. -/
def star3TotalWins {m K : Nat} (C : BoundedLightCone2D (starL m) K) : Nat :=
  finSum (fun i0 : Fin (m * m) =>
    finSum (fun i1 : Fin (m * m) =>
      finSum (fun i2 : Fin (m * m) =>
        star3WinCount C (finPairSplit i0) (finPairSplit i1) (finPairSplit i2))))

/-- **Flagship Theorem 3 — Average-Case `NC^0` Ceiling on Uniform Star `2D-HLF`
    (`nc0_average_case_2d_hlf_bound`)**:
    Over the explicit uniform distribution of `4 * m^6` 2D-grid-supported `2D-HLF` instances,
    every bounded-light-cone circuit `C : BoundedLightCone2D (starL m) K` wins AT MOST
    `3 * m^6 + 24 * K * m^5 + 3 * K * m^4` out of `4 * m^6` instances (success rate
    `≤ 3/4 + 6 K / m + 3 K / (4 m^2)`). -/
theorem nc0_average_case_2d_hlf_bound {m K : Nat} (C : BoundedLightCone2D (starL m) K) :
    star3TotalWins C ≤ 3 * m ^ 6 + 24 * K * m ^ 5 + 3 * K * m ^ 4 := by
  have hpt : ∀ i0 i1 i2 : Fin (m * m),
      star3WinCount C (finPairSplit i0) (finPairSplit i1) (finPairSplit i2) ≤
      3 + bNat (isBadTriple C (finPairSplit i0) (finPairSplit i1) (finPairSplit i2)) := by
    intro i0 i1 i2
    cases hb : isBadTriple C (finPairSplit i0) (finPairSplit i1) (finPairSplit i2) with
    | false =>
        have hclean : isCleanTriple C (finPairSplit i0) (finPairSplit i1) (finPairSplit i2) = true := by
          unfold isCleanTriple; rw [hb]; rfl
        have hle := clean_triple_wins_at_most_three C _ _ _ hclean
        simp only [bNat, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact hle
    | true =>
        have h4 : star3WinCount C (finPairSplit i0) (finPairSplit i1) (finPairSplit i2) ≤ 4 := by
          unfold star3WinCount
          calc finSum _ ≤ finSum (fun _ : Fin 4 => 1) := finSum_nat_le (fun _ => bNat_le_one _)
            _ = 4 := by rw [finSum_nat_const]
        simp only [bNat, ↓reduceIte]; omega
  have hsum := finSum_nat_le (fun i0 => finSum_nat_le (fun i1 => finSum_nat_le (fun i2 => hpt i0 i1 i2)))
  simp only [finSum_nat_add, finSum_nat_const] at hsum
  have h3m6 : m * m * (m * m * (m * m * 3)) = 3 * m ^ 6 := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
  have hbad := badTripleCount_le C
  unfold star3TotalWins badTripleCount at *
  omega

/-- **Flagship Theorem 4 — Arbitrary-Mixture `RNC^0` Average-Case Supremacy
    (`rnc0_mixture_average_case_2d_hlf_bound`)**:
    Over any `LinearOrderedCommRing R`, for any finite probability distribution (nonnegative
    weights `w : Fin S → R`) over **completely arbitrary** depth-`d` `NC^0` circuit architectures
    `F : Fin S → NC0Grid2DCircuit (4 * m + 1) d` (even with DIFFERENT light cones per random
    seed), the weighted average win count over the `4 * m^6` uniform 2D-grid-supported star
    instances satisfies:
    1. `∑_s w_s · wins(F_s) ≤ (3 m^6 + 24 · 2^d m^5 + 3 · 2^d m^4) · ∑_s w_s`, AND
    2. Whenever `m ≥ 50 * 2^d + 1`, `8 * ∑_s w_s · wins(F_s) ≤ 7 * (4 m^6) * ∑_s w_s`
       (success probability strictly **`≤ 7/8 < 1`**, approaching `3/4` as `m → ∞`),
    while the SINGLE depth-6 2D nearest-neighbor `QNC^0` circuit achieves **exact `100%`**
    on every instance in the distribution. -/
theorem rnc0_mixture_average_case_2d_hlf_bound {R : Type} [LinearOrderedCommRing R]
    {d m S : Nat} (w : Fin S → R) (hw : ∀ s : Fin S, le 0 (w s))
    (F : Fin S → NC0Grid2DCircuit (starL m) d) :
    le (finSum (fun s : Fin S => w s * natCast (star3TotalWins (F s).toBoundedLightCone)))
      (natCast (3 * m ^ 6 + 24 * 2 ^ d * m ^ 5 + 3 * 2 ^ d * m ^ 4) * finSum w) ∧
    (50 * 2 ^ d + 1 ≤ m →
      le (natCast 8 * finSum (fun s : Fin S => w s * natCast (star3TotalWins (F s).toBoundedLightCone)))
        (natCast (7 * (4 * m ^ 6)) * finSum w)) := by
  have hmain :
      le (finSum (fun s : Fin S => w s * natCast (star3TotalWins (F s).toBoundedLightCone)))
        (natCast (3 * m ^ 6 + 24 * 2 ^ d * m ^ 5 + 3 * 2 ^ d * m ^ 4) * finSum w) := by
    rw [← finSum_mul_left]
    refine finSum_le_finSum (fun s => ?_)
    rw [mul_comm (natCast _) (w s)]
    exact mul_le_mul_of_nonneg_left (hw s)
      (natCast_le (nc0_average_case_2d_hlf_bound (F s).toBoundedLightCone))
  refine ⟨hmain, fun hm => ?_⟩
  have hnat : 8 * (3 * m ^ 6 + 24 * 2 ^ d * m ^ 5 + 3 * 2 ^ d * m ^ 4) ≤ 7 * (4 * m ^ 6) := by
    have h2 : 24 * (2 * 2 ^ d) * m ^ 5 + 3 * (2 * 2 ^ d) * m ^ 4 < m ^ 6 :=
      star3_threshold_lt m (2 * 2 ^ d) (by omega)
    have heq : 24 * (2 * 2 ^ d) * m ^ 5 + 3 * (2 * 2 ^ d) * m ^ 4 =
        2 * (24 * 2 ^ d * m ^ 5 + 3 * 2 ^ d * m ^ 4) := by
      have ha : 24 * (2 * 2 ^ d) * m ^ 5 = 2 * (24 * 2 ^ d * m ^ 5) := by ac_rfl
      have hb : 3 * (2 * 2 ^ d) * m ^ 4 = 2 * (3 * 2 ^ d * m ^ 4) := by ac_rfl
      rw [ha, hb, ← Nat.mul_add]
    omega
  have h1 := mul_le_mul_of_nonneg_left (natCast_nonneg 8) hmain
  have h2 : le (natCast 8 * (natCast (3 * m ^ 6 + 24 * 2 ^ d * m ^ 5 + 3 * 2 ^ d * m ^ 4) * finSum w))
      (natCast (7 * (4 * m ^ 6)) * finSum w) := by
    rw [← mul_assoc, ← natCast_mul]
    exact mul_le_mul_of_nonneg_right (natCast_le hnat) (finSum_nonneg hw)
  exact le_trans h1 h2

end NC0LowerBound

end PvPCore
