/-
  PvPCore/QuantumMCSP.lean
  1. Unitary MCSP (`InUMCSP`), classical reversible MCSP (`InRevUMCSP`), clean-ancilla Boolean
     MCSP (`ComputesBoolClean`, `InCleanMCSP`), catalytic Boolean MCSP (`ComputesBoolCatalytic`,
     `InCMCSP`), and bounded-error Born-probability quantum MCSP (`BornComputesBool`, `InMQCSP`),
     with monotonicity, subadditivity, transpose/inversion symmetry, inclusion laws, and the
     2-wire quantum catalytic vs. classical `S_4` separation (`and2_in_quantum_catalytic_not_classical_2wire`).
  2. Complete computable gate and circuit enumerators (`allQRegs1`, `allQRegs2`, `allQRegs3`,
     `allGateCodes`, `allCircuitsLe`), polynomial gate/circuit cardinality bounds
     (`(allGateCodes n).length ≤ 3 * n + n^2 + n^3`), and constructive `Classical.choice`-free
     Cantor/tree-splitting diagonalization (`hardTable`, `exists_bool_table_outside_circuit_list`)
     plus exact truth-table anti-largeness (`shannon_quantum_mcsp_anti_largeness`).
  3. Constructive Chia–Chou–Zhang–Zhang (`arXiv:2108.03171`) gate-peeling search-to-decision
     reduction for `UMCSP` (`peelCircuit`, `peelCircuitTraced`, `peelCircuit_sound_and_complete`),
     proving soundness, completeness, global minimum-size optimality, and the polynomial
     `≤ (s + 1) * (1 + (allGateCodes n).length)` decision-oracle query bound.
-/

import PvPCore.Syntax
import PvPCore.CatalyticMonogamy

namespace PvPCore

open CommRingOps

/-! ### Part 0: Constructive Decidable Equality Helpers (`Classical.choice`-Free) -/

/-- Constructive decidable equality on `GateCode n` (zero `Classical.choice`). -/
instance instDecidableEqGateCode {n : Nat} : DecidableEq (GateCode n) := fun g1 g2 =>
  match g1, g2 with
  | .hadamard q1, .hadamard q2 =>
      if h : q1 = q2 then isTrue (by subst h; rfl)
      else isFalse (fun e => by injection e; exact h ‹_›)
  | .pauliX q1, .pauliX q2 =>
      if h : q1 = q2 then isTrue (by subst h; rfl)
      else isFalse (fun e => by injection e; exact h ‹_›)
  | .pauliZ q1, .pauliZ q2 =>
      if h : q1 = q2 then isTrue (by subst h; rfl)
      else isFalse (fun e => by injection e; exact h ‹_›)
  | .cnot c1 t1 _, .cnot c2 t2 _ =>
      if hc : c1 = c2 then
        if ht : t1 = t2 then isTrue (by subst hc; subst ht; rfl)
        else isFalse (fun e => by injection e; exact ht ‹_›)
      else isFalse (fun e => by injection e; exact hc ‹_›)
  | .toffoli a1 b1 t1 _ _ _, .toffoli a2 b2 t2 _ _ _ =>
      if ha : a1 = a2 then
        if hb : b1 = b2 then
          if ht : t1 = t2 then isTrue (by subst ha; subst hb; subst ht; rfl)
          else isFalse (fun e => by injection e; exact ht ‹_›)
        else isFalse (fun e => by injection e; exact hb ‹_›)
      else isFalse (fun e => by injection e; exact ha ‹_›)
  | .hadamard _, .pauliX _ | .hadamard _, .pauliZ _ | .hadamard _, .cnot _ _ _
  | .hadamard _, .toffoli _ _ _ _ _ _ => isFalse (fun e => by cases e)
  | .pauliX _, .hadamard _ | .pauliX _, .pauliZ _ | .pauliX _, .cnot _ _ _
  | .pauliX _, .toffoli _ _ _ _ _ _ => isFalse (fun e => by cases e)
  | .pauliZ _, .hadamard _ | .pauliZ _, .pauliX _ | .pauliZ _, .cnot _ _ _
  | .pauliZ _, .toffoli _ _ _ _ _ _ => isFalse (fun e => by cases e)
  | .cnot _ _ _, .hadamard _ | .cnot _ _ _, .pauliX _ | .cnot _ _ _, .pauliZ _
  | .cnot _ _ _, .toffoli _ _ _ _ _ _ => isFalse (fun e => by cases e)
  | .toffoli _ _ _ _ _ _, .hadamard _ | .toffoli _ _ _ _ _ _, .pauliX _
  | .toffoli _ _ _ _ _ _, .pauliZ _ | .toffoli _ _ _ _ _ _, .cnot _ _ _ =>
      isFalse (fun e => by cases e)

/-- Constructive entrywise matrix equality test over any `DecidableEq` carrier. -/
def matEqBool {m n : Nat} {R : Type} [DecidableEq R] (A B : Mat m n R) : Bool :=
  (List.finRange m).all (fun i => (List.finRange n).all (fun j => decide (A i j = B i j)))

theorem matEqBool_eq_true_iff {m n : Nat} {R : Type} [DecidableEq R] (A B : Mat m n R) :
    matEqBool A B = true ↔ A = B := by
  unfold matEqBool
  simp only [List.all_eq_true, List.mem_finRange, decide_eq_true_eq, true_implies]
  exact ⟨fun h => funext (fun i => funext (fun j => h i j)), fun h i j => by rw [h]⟩

instance instDecidableEqMat {m n : Nat} {R : Type} [DecidableEq R] : DecidableEq (Mat m n R) :=
  fun A B =>
    if h : matEqBool A B = true then isTrue ((matEqBool_eq_true_iff A B).mp h)
    else isFalse (fun e => h ((matEqBool_eq_true_iff A B).mpr e))

/-- Constructive truth-table equality test on `(Fin n → Bool) → Bool` via `basisBits`. -/
def boolFunEqBool {n : Nat} (f g : (Fin n → Bool) → Bool) : Bool :=
  (List.finRange (2 ^ n)).all (fun idx => decide (f (basisBits idx) = g (basisBits idx)))

theorem boolFunEqBool_eq_true_iff {n : Nat} (f g : (Fin n → Bool) → Bool) :
    boolFunEqBool f g = true ↔ f = g := by
  unfold boolFunEqBool
  simp only [List.all_eq_true, List.mem_finRange, decide_eq_true_eq, true_implies]
  refine ⟨fun h => funext (fun x => ?_), fun h idx => by rw [h]⟩
  rw [← basisBits_basisIndex x]
  exact h (basisIndex x)

private theorem intCast_dyadicQ_inj {a b : Int} (hab : (intCast a : DyadicQ) = intCast b) :
    a = b := by
  have hn : ∀ m : Nat, (natCast m : DyadicQ) = DyadicQ.mk (Dyadic.ofNat m) := fun m => by
    induction m with
    | zero => rfl
    | succ m ihm =>
        rw [natCast_succ, ihm, ← DyadicQ.mk_one, ← Dyadic.ofNat_one,
          ← DyadicQ.mk_add, Dyadic.ofNat_add]
  have hmk : ∀ z : Int, (intCast z : DyadicQ) = DyadicQ.mk (Dyadic.ofInt z) := fun z =>
    match z with
    | .ofNat m => hn m
    | .negSucc m => by
        show -(natCast (m + 1) : DyadicQ) = _
        rw [hn (m + 1), ← DyadicQ.mk_neg]; rfl
  rwa [hmk a, hmk b, DyadicQ.mk_eq_mk_iff, Dyadic.equiv_ofInt_iff] at hab

private theorem one_ne_zero_dyadicQ : (1 : DyadicQ) ≠ 0 := by
  intro h
  have h10 : (intCast 1 : DyadicQ) = intCast 0 := by
    rw [intCast_one, intCast_zero]
    exact h
  have := intCast_dyadicQ_inj h10
  omega

/-! ### Part 1: `UMCSP`, `RevMCSP`, `CleanMCSP`, `CMCSP`, & `MQCSP` Definitions & Hierarchy Laws -/

/-- Classical reversible Toffoli-family gates (`{X, CNOT, Toffoli}`), excluding `H` and `Z`. -/
def IsClassicalGate {n : Nat} : GateCode n → Bool
  | .pauliX _ => true
  | .cnot _ _ _ => true
  | .toffoli _ _ _ _ _ _ => true
  | .hadamard _ => false
  | .pauliZ _ => false

/-- Every gate in `c : CircuitCode n` belongs to the classical reversible basis `{X, CNOT, Toffoli}`. -/
def IsClassicalCircuit {n : Nat} : CircuitCode n → Bool
  | [] => true
  | g :: gs => IsClassicalGate g && IsClassicalCircuit gs

theorem IsClassicalGate.not_isHadamard {n : Nat} {g : GateCode n}
    (hg : IsClassicalGate g = true) : g.isHadamard = false := by
  cases g <;> simp [IsClassicalGate, GateCode.isHadamard] at hg ⊢

theorem IsClassicalCircuit_append {n : Nat} (c1 c2 : CircuitCode n) :
    IsClassicalCircuit (c1 ++ c2) = (IsClassicalCircuit c1 && IsClassicalCircuit c2) := by
  induction c1 with
  | nil => simp [IsClassicalCircuit]
  | cons g gs ih => simp only [List.cons_append, IsClassicalCircuit, ih, Bool.and_assoc]

theorem IsClassicalCircuit_reverse {n : Nat} (c : CircuitCode n) :
    IsClassicalCircuit c.reverse = IsClassicalCircuit c := by
  induction c with
  | nil => rfl
  | cons g gs ih =>
      simp only [List.reverse_cons, IsClassicalCircuit_append, IsClassicalCircuit, ih,
        Bool.true_and, Bool.and_comm]

theorem hadamardCount_eq_zero_of_isClassical {n : Nat} {c : CircuitCode n}
    (hc : IsClassicalCircuit c = true) : hadamardCount c = 0 := by
  induction c with
  | nil => rfl
  | cons g gs ih =>
      simp only [IsClassicalCircuit, Bool.and_eq_true] at hc
      simp [hadamardCount, IsClassicalGate.not_isHadamard hc.1, ih hc.2]

/-- Bit-vector action of a classical reversible gate on `(Fin n → Bool)`. -/
def evalClassicalGateBits {n : Nat} : GateCode n → (Fin n → Bool) → (Fin n → Bool)
  | .pauliX q, x => toggleWireBit x q
  | .cnot c t _, x => cnotBits c t x
  | .toffoli c1 c2 t _ _ _, x => toffoliBits c1 c2 t x
  | .hadamard _, x => x
  | .pauliZ _, x => x

/-- Sequential bit-vector action of `c : CircuitCode n` (`g₀` acts first, matching `evalCircuitMat`). -/
def evalClassicalCircuitBits {n : Nat} : CircuitCode n → (Fin n → Bool) → (Fin n → Bool)
  | [], x => x
  | g :: gs, x => evalClassicalCircuitBits gs (evalClassicalGateBits g x)

theorem evalClassicalGateBits_involutive {n : Nat} (g : GateCode n) (x : Fin n → Bool) :
    evalClassicalGateBits g (evalClassicalGateBits g x) = x := by
  cases g with
  | pauliX q => exact toggleWireBit_involutive x q
  | cnot c t hne => exact cnotBits_involutive c t hne x
  | toffoli c1 c2 t _ h1t h2t => exact toffoliBits_involutive c1 c2 t h1t h2t x
  | hadamard _ => rfl
  | pauliZ _ => rfl

theorem evalGateMat_of_isClassicalGate {n : Nat} {g : GateCode n}
    (hg : IsClassicalGate g = true) :
    evalGateMat g =
      intCastMat (involIntMat (fun idx => basisIndex (evalClassicalGateBits g (basisBits idx)))) := by
  have hh : g.isHadamard = false := IsClassicalGate.not_isHadamard hg
  have h1 : ∀ M : Mat (2 ^ n) (2 ^ n) DyadicQ, matScale (1 : DyadicQ) M = M :=
    fun _ => funext (fun _ => funext (fun _ => one_mul _))
  cases g with
  | pauliX q =>
      simp only [evalGateMat, hh, Bool.false_eq_true, ↓reduceIte, h1, gateIntMat,
        evalClassicalGateBits]
      rfl
  | cnot c t _ =>
      simp only [evalGateMat, hh, Bool.false_eq_true, ↓reduceIte, h1, gateIntMat,
        evalClassicalGateBits]
  | toffoli c1 c2 t _ _ _ =>
      simp only [evalGateMat, hh, Bool.false_eq_true, ↓reduceIte, h1, gateIntMat,
        evalClassicalGateBits]
  | hadamard _ => cases hg
  | pauliZ _ => cases hg

/-- Classical reversible circuits evaluate to exact `{0, 1}` basis-permutation matrices in `DyadicQ`. -/
theorem evalCircuitMat_of_isClassicalCircuit {n : Nat} {c : CircuitCode n}
    (hc : IsClassicalCircuit c = true) (y x : Fin (2 ^ n)) :
    evalCircuitMat c y x =
      if y = basisIndex (evalClassicalCircuitBits c (basisBits x)) then 1 else 0 := by
  induction c generalizing x with
  | nil =>
      simp only [evalCircuitMat, evalClassicalCircuitBits, basisIndex_basisBits, matId]
  | cons g gs ih =>
      simp only [IsClassicalCircuit, Bool.and_eq_true] at hc
      simp only [evalCircuitMat, evalGateMat_of_isClassicalGate hc.1, matMul, intCastMat,
        involIntMat, evalClassicalCircuitBits]
      let nextIdx := basisIndex (evalClassicalGateBits g (basisBits x))
      rw [finSum_congr (g := fun l =>
          if l = nextIdx then evalCircuitMat gs y nextIdx else 0) (fun l => by
        by_cases hl : l = nextIdx
        · subst hl
          dsimp only [nextIdx]
          simp only [↓reduceIte]
          rw [intCast_one, mul_one]
        · have hl' : l ≠ basisIndex (evalClassicalGateBits g (basisBits x)) := hl
          simp only [hl, hl', ↓reduceIte]
          rw [intCast_zero, mul_zero])]
      rw [finSum_single nextIdx, ih hc.2 nextIdx]
      have harg : basisIndex (evalClassicalCircuitBits gs (basisBits nextIdx)) =
          basisIndex (evalClassicalCircuitBits gs (evalClassicalGateBits g (basisBits x))) := by
        dsimp only [nextIdx]
        rw [basisBits_basisIndex]
      by_cases hy : y = basisIndex (evalClassicalCircuitBits gs (evalClassicalGateBits g (basisBits x)))
      · simp [harg, hy]
      · simp [harg, hy]

/-- **Exact Unitary MCSP (`InUMCSP n s U`)**: `U ∈ O(2^n, Z[1/√2])` has a `{H, X, Z, CNOT, Toffoli}`
    circuit on `n` wires of length at most `s`. -/
def InUMCSP (n s : Nat) (U : Mat (2 ^ n) (2 ^ n) DyadicQ) : Prop :=
  ∃ c : CircuitCode n, c.length ≤ s ∧ evalCircuitMat c = U

/-- **Exact Classical Reversible Unitary MCSP (`InRevUMCSP n s U`)**: `U` has a classical
    reversible `{X, CNOT, Toffoli}` circuit on `n` wires of length at most `s`. -/
def InRevUMCSP (n s : Nat) (U : Mat (2 ^ n) (2 ^ n) DyadicQ) : Prop :=
  ∃ c : CircuitCode n, c.length ≤ s ∧ IsClassicalCircuit c = true ∧ evalCircuitMat c = U

theorem InRevUMCSP.toUMCSP {n s : Nat} {U : Mat (2 ^ n) (2 ^ n) DyadicQ}
    (h : InRevUMCSP n s U) : InUMCSP n s U := by
  obtain ⟨c, hlen, _, heval⟩ := h
  exact ⟨c, hlen, heval⟩

theorem InUMCSP_id (n : Nat) : InUMCSP n 0 (matId (2 ^ n)) :=
  ⟨[], Nat.le_refl 0, rfl⟩

theorem InRevUMCSP_id (n : Nat) : InRevUMCSP n 0 (matId (2 ^ n)) :=
  ⟨[], Nat.le_refl 0, rfl, rfl⟩

/-- Monotonicity of `InUMCSP` in the gate threshold `s`. -/
theorem InUMCSP_mono {n s1 s2 : Nat} {U : Mat (2 ^ n) (2 ^ n) DyadicQ}
    (hs : s1 ≤ s2) (h : InUMCSP n s1 U) : InUMCSP n s2 U := by
  obtain ⟨c, hlen, heval⟩ := h
  exact ⟨c, Nat.le_trans hlen hs, heval⟩

theorem InRevUMCSP_mono {n s1 s2 : Nat} {U : Mat (2 ^ n) (2 ^ n) DyadicQ}
    (hs : s1 ≤ s2) (h : InRevUMCSP n s1 U) : InRevUMCSP n s2 U := by
  obtain ⟨c, hlen, hcl, heval⟩ := h
  exact ⟨c, Nat.le_trans hlen hs, hcl, heval⟩

/-- Subadditivity of `InUMCSP` under sequential composition (`U2 * U1` corresponds to `c1 ++ c2`). -/
theorem InUMCSP_mul {n s1 s2 : Nat} {U1 U2 : Mat (2 ^ n) (2 ^ n) DyadicQ}
    (h1 : InUMCSP n s1 U1) (h2 : InUMCSP n s2 U2) :
    InUMCSP n (s1 + s2) (matMul U2 U1) := by
  obtain ⟨c1, hlen1, heval1⟩ := h1
  obtain ⟨c2, hlen2, heval2⟩ := h2
  refine ⟨c1 ++ c2, ?_, ?_⟩
  · rw [List.length_append]; omega
  · rw [evalCircuitMat_append, heval1, heval2]

theorem InRevUMCSP_mul {n s1 s2 : Nat} {U1 U2 : Mat (2 ^ n) (2 ^ n) DyadicQ}
    (h1 : InRevUMCSP n s1 U1) (h2 : InRevUMCSP n s2 U2) :
    InRevUMCSP n (s1 + s2) (matMul U2 U1) := by
  obtain ⟨c1, hlen1, hcl1, heval1⟩ := h1
  obtain ⟨c2, hlen2, hcl2, heval2⟩ := h2
  refine ⟨c1 ++ c2, ?_, ?_, ?_⟩
  · rw [List.length_append]; omega
  · rw [IsClassicalCircuit_append, hcl1, hcl2]; rfl
  · rw [evalCircuitMat_append, heval1, heval2]

/-- Inversion / transpose symmetry of `InUMCSP` via circuit reversal (`evalCircuitMat_reverse_eq_transpose`). -/
theorem InUMCSP_transpose {n s : Nat} {U : Mat (2 ^ n) (2 ^ n) DyadicQ} :
    InUMCSP n s U ↔ InUMCSP n s (transpose U) := by
  constructor
  · rintro ⟨c, hlen, rfl⟩
    exact ⟨c.reverse, by rw [List.length_reverse]; exact hlen, evalCircuitMat_reverse_eq_transpose c⟩
  · rintro ⟨c, hlen, heval⟩
    refine ⟨c.reverse, by rw [List.length_reverse]; exact hlen, ?_⟩
    rw [evalCircuitMat_reverse_eq_transpose, heval]
    funext i j; rfl

theorem InRevUMCSP_transpose {n s : Nat} {U : Mat (2 ^ n) (2 ^ n) DyadicQ} :
    InRevUMCSP n s U ↔ InRevUMCSP n s (transpose U) := by
  constructor
  · rintro ⟨c, hlen, hcl, rfl⟩
    exact ⟨c.reverse, by rw [List.length_reverse]; exact hlen,
      by rw [IsClassicalCircuit_reverse]; exact hcl,
      evalCircuitMat_reverse_eq_transpose c⟩
  · rintro ⟨c, hlen, hcl, heval⟩
    refine ⟨c.reverse, by rw [List.length_reverse]; exact hlen,
      by rw [IsClassicalCircuit_reverse]; exact hcl, ?_⟩
    rw [evalCircuitMat_reverse_eq_transpose, heval]
    funext i j; rfl

/-- Bit-flip oracle map `(x, b) ↦ (x, b ^^ f x)` on `n` input wires + `1` target wire (`Fin.last n`). -/
def boolFlipBits {n : Nat} (f : (Fin n → Bool) → Bool) (xb : Fin (n + 1) → Bool) :
    Fin (n + 1) → Bool :=
  if f (fun i => xb i.castSucc) then toggleWireBit xb (Fin.last n) else xb

@[simp] theorem boolFlipBits_castSucc {n : Nat} (f : (Fin n → Bool) → Bool)
    (xb : Fin (n + 1) → Bool) (i : Fin n) :
    boolFlipBits f xb i.castSucc = xb i.castSucc := by
  unfold boolFlipBits
  split
  · unfold toggleWireBit
    simp [Fin.castSucc_ne_last i]
  · rfl

@[simp] theorem boolFlipBits_last {n : Nat} (f : (Fin n → Bool) → Bool)
    (xb : Fin (n + 1) → Bool) :
    boolFlipBits f xb (Fin.last n) = bne (xb (Fin.last n)) (f (fun i => xb i.castSucc)) := by
  unfold boolFlipBits
  cases hf : f (fun i => xb i.castSucc) <;> cases hb : xb (Fin.last n)
  · simp [hb]
  · simp [hb]
  · simp [toggleWireBit, hb]
  · simp [toggleWireBit, hb]

theorem boolFlipBits_joinBits {n : Nat} (f : (Fin n → Bool) → Bool)
    (x : Fin n → Bool) (b : Bool) :
    boolFlipBits f (joinBits x (fun _ : Fin 1 => b)) =
      joinBits x (fun _ : Fin 1 => bne b (f x)) := by
  have hx : (fun i : Fin n => joinBits x (fun _ : Fin 1 => b) i.castSucc) = x := by
    funext i; simp [joinBits, i.isLt]
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rw [boolFlipBits_last, hx]
    simp [joinBits]
  · rw [boolFlipBits_castSucc]
    simp [joinBits, i.isLt]

theorem boolFlipBits_involutive {n : Nat} (f : (Fin n → Bool) → Bool)
    (xb : Fin (n + 1) → Bool) :
    boolFlipBits f (boolFlipBits f xb) = xb := by
  have hprefix : (fun i : Fin n => boolFlipBits f xb i.castSucc) = (fun i => xb i.castSucc) :=
    funext (boolFlipBits_castSucc f xb)
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rw [boolFlipBits_last, boolFlipBits_last, hprefix]
    cases xb (Fin.last n) <;> cases f (fun i => xb i.castSucc) <;> rfl
  · rw [boolFlipBits_castSucc, boolFlipBits_castSucc]

/-- Standard reversible bit-flip target unitary `U_f |x, b⟩ = |x, b ^^ f(x)⟩` on `n + 1` qubits. -/
def boolTargetMat {n : Nat} (f : (Fin n → Bool) → Bool) : Mat (2 ^ (n + 1)) (2 ^ (n + 1)) DyadicQ :=
  intCastMat (involIntMat (fun idx => basisIndex (boolFlipBits f (basisBits idx))))

theorem boolTargetMat_orthogonal {n : Nat} (f : (Fin n → Bool) → Bool) :
    IsOrthogonalMat (boolTargetMat f) := by
  let perm : Fin (2 ^ (n + 1)) → Fin (2 ^ (n + 1)) :=
    fun idx => basisIndex (boolFlipBits f (basisBits idx))
  have hinv : ∀ idx : Fin (2 ^ (n + 1)), perm (perm idx) = idx :=
    fun idx => by dsimp only [perm]; rw [basisBits_basisIndex, boolFlipBits_involutive, basisIndex_basisBits]
  have hsymm : transpose (boolTargetMat f) = boolTargetMat f := by
    funext i j
    change intCast (if j = perm i then 1 else 0) = intCast (if i = perm j then 1 else 0)
    by_cases h : j = perm i
    · subst h; simp only [hinv, ↓reduceIte]
    · have h' : i ≠ perm j := fun heq => h (by rw [heq, hinv])
      simp only [h, h', ↓reduceIte]
  have hsq : matMul (boolTargetMat f) (boolTargetMat f) = matId (2 ^ (n + 1)) := by
    change matMul (intCastMat (involIntMat perm)) (intCastMat (involIntMat perm)) = _
    rw [← intCastMat_mul]
    have hsqInt : matMul (involIntMat perm) (involIntMat perm) = matId (2 ^ (n + 1)) := by
      funext i j; simp only [matMul, involIntMat, matId]
      rw [finSum_congr (g := fun l =>
          if l = perm j then (if i = perm (perm j) then 1 else 0) else 0)
        (fun l => if hl : l = perm j then by subst hl; simp else by simp [hl]),
        finSum_single (perm j)]
      simp only [hinv]
    rw [hsqInt, intCastMat_id]
  rw [IsOrthogonalMat, hsymm]
  exact ⟨hsq, hsq⟩

/-- Clean-ancilla Boolean computation contract: `c` on `(n + 1) + a` qubits cleanly realizes
    `U_f : |x, b⟩ ⊗ |0^a⟩ ↦ |x, b ^^ f(x)⟩ ⊗ |0^a⟩`. -/
def ComputesBoolClean (n a : Nat) (c : CircuitCode ((n + 1) + a))
    (f : (Fin n → Bool) → Bool) : Prop :=
  RealizesClean (boolTargetMat f) (evalCircuitMat c)

/-- Catalytic Boolean computation contract: `c` on `(n + 1) + a + cat` qubits catalytically realizes
    `U_f : |x, b⟩ ⊗ |0^a⟩ ⊗ |τ⟩ ↦ |x, b ^^ f(x)⟩ ⊗ |0^a⟩ ⊗ |τ⟩` for all `τ`. -/
def ComputesBoolCatalytic (n a cat : Nat) (c : CircuitCode ((n + 1) + a + cat))
    (f : (Fin n → Bool) → Bool) : Prop :=
  RealizesCatalytic (boolTargetMat f) (evalCircuitMat c)

/-- Clean exact quantum MCSP at ancilla budget `a` and gate budget `s`. -/
def InCleanMCSP (n a s : Nat) (f : (Fin n → Bool) → Bool) : Prop :=
  ∃ c : CircuitCode ((n + 1) + a), c.length ≤ s ∧ ComputesBoolClean n a c f

/-- Classical reversible clean MCSP (`{X, CNOT, Toffoli}` only). -/
def InRevCleanMCSP (n a s : Nat) (f : (Fin n → Bool) → Bool) : Prop :=
  ∃ c : CircuitCode ((n + 1) + a),
    c.length ≤ s ∧ IsClassicalCircuit c = true ∧ ComputesBoolClean n a c f

/-- Quantum catalytic MCSP (`CMCSP`) at clean ancilla budget `a`, catalyst budget `cat`, and size `s`. -/
def InCMCSP (n a cat s : Nat) (f : (Fin n → Bool) → Bool) : Prop :=
  ∃ c : CircuitCode ((n + 1) + a + cat), c.length ≤ s ∧ ComputesBoolCatalytic n a cat c f

/-- Classical reversible catalytic MCSP (`{X, CNOT, Toffoli}` only). -/
def InRevCMCSP (n a cat s : Nat) (f : (Fin n → Bool) → Bool) : Prop :=
  ∃ c : CircuitCode ((n + 1) + a + cat),
    c.length ≤ s ∧ IsClassicalCircuit c = true ∧ ComputesBoolCatalytic n a cat c f

/-- Computational basis index of `|x, 0⟩ ⊗ |0^a⟩` in `Fin (2 ^ ((n + 1) + a))`. -/
def cleanBoolInputIdx {n a : Nat} (x : Fin n → Bool) : Fin (2 ^ ((n + 1) + a)) :=
  packCleanIdx (basisIndex (joinBits x (fun _ : Fin 1 => false))) (zeroBasis a)

/-- Output bit on wire `Fin.last n` of a basis state in `Fin (2 ^ ((n + 1) + a))`. -/
def cleanBoolOutputBit {n a : Nat} (r : Fin (2 ^ ((n + 1) + a))) : Bool :=
  basisBits (unpackCleanIdx r).1 (Fin.last n)

/-- Integer-scaled (`× 2^{hadamardCount c}`) Born probability mass of measuring `b` on the output
    wire when `c` runs on `|x, 0⟩ ⊗ |0^a⟩`. -/
def bornScaledMass {n a : Nat} (c : CircuitCode ((n + 1) + a))
    (x : Fin n → Bool) (b : Bool) : Int :=
  let col := cleanBoolInputIdx (a := a) x
  finSum (fun r : Fin (2 ^ ((n + 1) + a)) =>
    if cleanBoolOutputBit r == b then pathGapMat c r col * pathGapMat c r col else 0)

theorem bornScaledMass_nonneg {n a : Nat} (c : CircuitCode ((n + 1) + a))
    (x : Fin n → Bool) (b : Bool) : 0 ≤ bornScaledMass c x b := by
  unfold bornScaledMass; dsimp only
  have hrec : ∀ {N : Nat} {g : Fin N → Int}, (∀ i, 0 ≤ g i) → 0 ≤ finSum g := by
    intro N
    induction N with
    | zero => intro _ _; exact Int.le_refl 0
    | succ N ih =>
        intro g hg
        simp only [finSum]
        have := ih (fun i : Fin N => hg i.castSucc)
        have := hg (Fin.last N)
        omega
  apply hrec
  intro r
  split
  · exact (evalCircuitMat_born_scaled_int_bound c r _).2.1
  · exact Int.le_refl 0

theorem bornScaledMass_sum {n a : Nat} (c : CircuitCode ((n + 1) + a)) (x : Fin n → Bool) :
    bornScaledMass c x true + bornScaledMass c x false =
      ((2 ^ hadamardCount c : Nat) : Int) := by
  unfold bornScaledMass; dsimp only
  rw [← finSum_add]
  let col := cleanBoolInputIdx (a := a) x
  have hcongr : (fun r : Fin (2 ^ ((n + 1) + a)) =>
      (if (cleanBoolOutputBit r == true) = true then pathGapMat c r col * pathGapMat c r col else 0) +
      (if (cleanBoolOutputBit r == false) = true then pathGapMat c r col * pathGapMat c r col else 0)) =
      (fun r => pathGapMat c r col * pathGapMat c r col) := by
    funext r
    cases cleanBoolOutputBit r <;> simp
  rw [hcongr]
  exact pathGapMat_sq_col_sum c col

/-- Bounded-error (`≥ 2/3` Born acceptance probability) quantum Boolean computation (`MQCSP` contract). -/
def BornComputesBool (n a : Nat) (c : CircuitCode ((n + 1) + a))
    (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ x : Fin n → Bool,
    2 * ((2 ^ hadamardCount c : Nat) : Int) ≤ 3 * bornScaledMass c x (f x)

/-- Bounded-error quantum Boolean MCSP (`InMQCSP n a s f`): `f` is computed with error `≤ 1/3`
    by a `{H, X, Z, CNOT, Toffoli}` circuit of length `≤ s` using `a` clean ancillas. -/
def InMQCSP (n a s : Nat) (f : (Fin n → Bool) → Bool) : Prop :=
  ∃ c : CircuitCode ((n + 1) + a), c.length ≤ s ∧ BornComputesBool n a c f

/-- Computable majority-Born evaluator: outputs `true` iff Born probability of `1` exceeds `1/2`. -/
def mqcspEval (n a : Nat) (c : CircuitCode ((n + 1) + a)) (x : Fin n → Bool) : Bool :=
  decide (((2 ^ hadamardCount c : Nat) : Int) < 2 * bornScaledMass c x true)

/-- Uniqueness / deterministic extraction for bounded-error quantum circuits: any circuit `c`
    computing `f` with Born probability `≥ 2/3` satisfies `mqcspEval n a c = f`. -/
theorem BornComputesBool.eq_mqcspEval {n a : Nat} {c : CircuitCode ((n + 1) + a)}
    {f : (Fin n → Bool) → Bool} (h : BornComputesBool n a c f) :
    mqcspEval n a c = f := by
  funext x
  have hsum := bornScaledMass_sum c x
  have ht_nn := bornScaledMass_nonneg c x true
  have hf_nn := bornScaledMass_nonneg c x false
  have hpos : (1 : Int) ≤ ((2 ^ hadamardCount c : Nat) : Int) :=
    Int.ofNat_le.mpr (Nat.two_pow_pos (hadamardCount c))
  have hx := h x
  unfold mqcspEval
  cases hfx : f x with
  | true =>
      rw [hfx] at hx
      exact decide_eq_true (by omega)
  | false =>
      rw [hfx] at hx
      exact decide_eq_false (by omega)

/-- Computable evaluator for catalytic quantum circuits (evaluates at `τ = zeroBasis cat`). -/
def cmcspEval (n a cat : Nat) (c : CircuitCode ((n + 1) + a + cat))
    (x : Fin n → Bool) : Bool :=
  let xFalse := basisIndex (joinBits x (fun _ : Fin 1 => false))
  let xTrue  := basisIndex (joinBits x (fun _ : Fin 1 => true))
  decide (evalCircuitMat c
    (packCatIdx xTrue (zeroBasis a) (zeroBasis cat))
    (packCatIdx xFalse (zeroBasis a) (zeroBasis cat)) = 1)

theorem ComputesBoolCatalytic.eq_cmcspEval {n a cat : Nat}
    {c : CircuitCode ((n + 1) + a + cat)} {f : (Fin n → Bool) → Bool}
    (h : ComputesBoolCatalytic n a cat c f) :
    cmcspEval n a cat c = f := by
  funext x
  unfold cmcspEval
  let xFalse := basisIndex (joinBits x (fun _ : Fin 1 => false))
  let xTrue  := basisIndex (joinBits x (fun _ : Fin 1 => true))
  have hent := h xTrue xFalse (zeroBasis a) (zeroBasis cat) (zeroBasis cat)
  simp only [and_self, ↓reduceIte] at hent
  change decide (evalCircuitMat c (packCatIdx xTrue (zeroBasis a) (zeroBasis cat))
    (packCatIdx xFalse (zeroBasis a) (zeroBasis cat)) = 1) = f x
  rw [hent]
  have htarget : boolTargetMat f xTrue xFalse = if f x then 1 else 0 := by
    unfold boolTargetMat intCastMat involIntMat
    simp only [xTrue, xFalse, basisBits_basisIndex, boolFlipBits_joinBits, Bool.false_bne]
    cases hfx : f x with
    | true => simp [intCast_one]
    | false =>
        have hne : basisIndex (joinBits x (fun _ : Fin 1 => true)) ≠
            basisIndex (joinBits x (fun _ : Fin 1 => false)) := by
          intro heq
          have hj := congrFun (basisIndex_injective heq) (Fin.last n)
          simp [joinBits] at hj
        simp [hne, intCast_zero]
  rw [htarget]
  cases f x with
  | true => simp
  | false => exact decide_eq_false one_ne_zero_dyadicQ.symm

/-- Every clean exact quantum Boolean circuit computes `f` with Born probability `1 ≥ 2/3`. -/
theorem ComputesBoolClean.toBornComputesBool {n a : Nat}
    {c : CircuitCode ((n + 1) + a)} {f : (Fin n → Bool) → Bool}
    (h : ComputesBoolClean n a c f) : BornComputesBool n a c f := by
  intro x
  let x0 := basisIndex (joinBits x (fun _ : Fin 1 => false))
  let yStar := basisIndex (joinBits x (fun _ : Fin 1 => f x))
  let rStar := packCleanIdx yStar (zeroBasis a)
  let col := cleanBoolInputIdx (a := a) x
  have hcol : col = packCleanIdx x0 (zeroBasis a) := rfl
  have hentStar : evalCircuitMat c rStar col = 1 := by
    rw [hcol]
    have hr := h yStar x0 (zeroBasis a)
    simp only [↓reduceIte] at hr
    rw [hr]
    unfold boolTargetMat intCastMat involIntMat
    simp only [yStar, x0, basisBits_basisIndex, boolFlipBits_joinBits, Bool.false_bne, ↓reduceIte]
    exact intCast_one
  have hsqStar : pathGapMat c rStar col * pathGapMat c rStar col =
      ((2 ^ hadamardCount c : Nat) : Int) := by
    have hb := (evalCircuitMat_born_scaled_int_bound c rStar col).1
    rw [hentStar, mul_one, mul_one] at hb
    exact (intCast_dyadicQ_inj hb).symm
  have houtStar : cleanBoolOutputBit rStar = f x := by
    unfold cleanBoolOutputBit
    dsimp only [rStar, yStar]
    rw [unpackCleanIdx_packCleanIdx, basisBits_basisIndex]
    simp [joinBits]
  have hnn_sum : ∀ {N : Nat} (g : Fin N → Int), (∀ i, 0 ≤ g i) → 0 ≤ finSum g := by
    intro N
    induction N with
    | zero => intro _ _; exact Int.le_refl 0
    | succ N ih =>
        intro g hg; simp only [finSum]
        have := ih (fun i : Fin N => g i.castSucc) (fun i : Fin N => hg i.castSucc)
        have := hg (Fin.last N); omega
  have hsingle_le : ∀ {N : Nat} (g : Fin N → Int), (∀ i, 0 ≤ g i) → ∀ k : Fin N,
      g k ≤ finSum g := by
    intro N
    induction N with
    | zero => intro _ _ k; exact k.elim0
    | succ N ih =>
        intro g hnn k; simp only [finSum]
        refine Fin.lastCases ?_ (fun j => ?_) k
        · have := hnn_sum (fun i : Fin N => g i.castSucc) (fun i => hnn i.castSucc); omega
        · have := ih (fun i : Fin N => g i.castSucc) (fun i => hnn i.castSucc) j
          have := hnn (Fin.last N); omega
  have hterm_le := hsingle_le
    (fun r : Fin (2 ^ ((n + 1) + a)) =>
      if cleanBoolOutputBit r == f x then pathGapMat c r col * pathGapMat c r col else 0)
    (fun r => by
      split
      · exact (evalCircuitMat_born_scaled_int_bound c r col).2.1
      · exact Int.le_refl 0)
    rStar
  have hmass_ge : ((2 ^ hadamardCount c : Nat) : Int) ≤ bornScaledMass c x (f x) := by
    unfold bornScaledMass
    dsimp only
    simp only [houtStar, beq_self_eq_true, ↓reduceIte, hsqStar] at hterm_le
    exact hterm_le
  have hpos : (0 : Int) ≤ ((2 ^ hadamardCount c : Nat) : Int) :=
    Int.ofNat_le.mpr (Nat.zero_le _)
  omega

/-- Hierarchy inclusions: `RevCleanMCSP ⊆ CleanMCSP ⊆ CMCSP` and `CleanMCSP ⊆ MQCSP`. -/
theorem InRevCleanMCSP.toCleanMCSP {n a s : Nat} {f : (Fin n → Bool) → Bool}
    (h : InRevCleanMCSP n a s f) : InCleanMCSP n a s f := by
  obtain ⟨c, hlen, _, hclean⟩ := h
  exact ⟨c, hlen, hclean⟩

theorem InCleanMCSP.toCMCSP {n a s : Nat} {f : (Fin n → Bool) → Bool}
    (h : InCleanMCSP n a s f) : InCMCSP n a 0 s f := by
  obtain ⟨c, hlen, hclean⟩ := h
  exact ⟨c, hlen, hclean.toCatalytic⟩

theorem InCleanMCSP.toMQCSP {n a s : Nat} {f : (Fin n → Bool) → Bool}
    (h : InCleanMCSP n a s f) : InMQCSP n a s f := by
  obtain ⟨c, hlen, hclean⟩ := h
  exact ⟨c, hlen, hclean.toBornComputesBool⟩

theorem InCleanMCSP_mono {n a s1 s2 : Nat} {f : (Fin n → Bool) → Bool}
    (hs : s1 ≤ s2) (h : InCleanMCSP n a s1 f) : InCleanMCSP n a s2 f := by
  obtain ⟨c, hlen, hc⟩ := h
  exact ⟨c, Nat.le_trans hlen hs, hc⟩

theorem InCMCSP_mono {n a cat s1 s2 : Nat} {f : (Fin n → Bool) → Bool}
    (hs : s1 ≤ s2) (h : InCMCSP n a cat s1 f) : InCMCSP n a cat s2 f := by
  obtain ⟨c, hlen, hc⟩ := h
  exact ⟨c, Nat.le_trans hlen hs, hc⟩

theorem InMQCSP_mono {n a s1 s2 : Nat} {f : (Fin n → Bool) → Bool}
    (hs : s1 ≤ s2) (h : InMQCSP n a s1 f) : InMQCSP n a s2 f := by
  obtain ⟨c, hlen, hc⟩ := h
  exact ⟨c, Nat.le_trans hlen hs, hc⟩

/-- Explicit 3-wire (`n = 2` inputs + `1` target, `a = 0` ancillas) size-`1` Toffoli witness
    for `AND_2` in `InRevCleanMCSP 2 0 1` and `InCleanMCSP 2 0 1`. -/
theorem and2_in_clean_mcsp_size_1 :
    InRevCleanMCSP 2 0 1 (fun x : Fin 2 → Bool => x 0 && x 1) := by
  let g : GateCode ((2 + 1) + 0) := .toffoli 0 1 2 (by decide) (by decide) (by decide)
  refine ⟨[g], Nat.le_refl 1, rfl, ?_⟩
  intro y x α
  have hα : α = zeroBasis 0 := by ext; omega
  subst hα
  simp only [↓reduceIte]
  revert y x
  decide

/-- **2-Wire Quantum Catalytic vs. Classical `S_4` Separation (`and2_in_quantum_catalytic_not_classical_2wire`)**:
    1. On `2` qubits (`1` clean output qubit + `0` clean ancillas + `1` catalyst qubit), for every
       input `(x1, x2) ∈ Bool × Bool`, the quantum controlled-Hadamard commutator
       `DyadicQ.matMk (chCommutatorS1C1 (pauliXBool x1) (pauliXBool x2))` is orthogonal and
       satisfies `RealizesCatalytic (k := 1) (a := 0) (c := 1)` for `X^{x1 && x2}`.
    2. By contrast, NO classical 2-wire program `prog : List Step2` over ALL of `S_4` and bit-flip
       queries computes `(x1, x2) ↦ X^{x1 && x2} ⊗ I_2` on any initial basis state `v : Fin 4`. -/
theorem and2_in_quantum_catalytic_not_classical_2wire :
    (∀ x1 x2 : Bool,
      let U := DyadicQ.matMk (pauliXBool (x1 && x2))
      let W := DyadicQ.matMk (chCommutatorS1C1 (pauliXBool x1) (pauliXBool x2))
      IsOrthogonalMat W ∧ RealizesCatalytic (k := 1) (a := 0) (c := 1) U W) ∧
    (∀ (prog : List Step2) (v : Fin 4),
      ¬ ∀ x1 x2 : Bool, prog2Eval (x1, x2) prog v = if x1 && x2 then flipWire 0 v else v) := by
  refine ⟨fun x1 x2 => ?_, no_s4_classical_2wire_catalytic_and⟩
  dsimp only
  have hEq : DyadicQ.matMk (chCommutatorS1C1 (pauliXBool x1) (pauliXBool x2)) =
      DyadicQ.matMk (kron2 (pauliXBool (x1 && x2)) (matId 2)) :=
    (DyadicQ.matMk_eq_iff _ _).mpr (ch_commutator_s1_c1_and_exact x1 x2)
  rw [hEq]
  cases x1 <;> cases x2 <;> refine ⟨⟨?_, ?_⟩, ?_⟩
  all_goals
    try (funext i j; revert i j; decide)
    try (intro y x α τ' τ; revert y x α τ' τ; decide)

/-! ### Part 2: Complete Computable Gate/Circuit Enumeration & Shannon Anti-Largeness -/

/-- Constructive 1-wire register `Fin 1 ↪ Fin n`. -/
def mkQReg1 {n : Nat} (q : Fin n) : QReg 1 n :=
  ⟨fun _ => q, fun i j _ => by ext; have := i.isLt; have := j.isLt; omega⟩

/-- Constructive 2-wire register `Fin 2 ↪ Fin n` from distinct wires `c ≠ t`. -/
def mkQReg2 {n : Nat} (c t : Fin n) (hne : c ≠ t) : QReg 2 n where
  wires i := if i.val = 0 then c else t
  inj i j hij := by
    have hi := i.isLt; have hj := j.isLt
    by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
    · ext; omega
    · simp only [hi0, hj0, ↓reduceIte] at hij; exact absurd hij hne
    · simp only [hi0, hj0, ↓reduceIte] at hij; exact absurd hij.symm hne
    · ext; omega

/-- Constructive 3-wire register `Fin 3 ↪ Fin n` from pairwise distinct wires `c1, c2, t`. -/
def mkQReg3 {n : Nat} (c1 c2 t : Fin n) (h12 : c1 ≠ c2) (h1t : c1 ≠ t) (h2t : c2 ≠ t) :
    QReg 3 n where
  wires i := if i.val = 0 then c1 else if i.val = 1 then c2 else t
  inj i j hij := by
    have hi := i.isLt; have hj := j.isLt
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => rfl
    | ⟨1, _⟩, ⟨1, _⟩ => rfl
    | ⟨2, _⟩, ⟨2, _⟩ => rfl
    | ⟨0, _⟩, ⟨1, _⟩ => exact absurd hij h12
    | ⟨0, _⟩, ⟨2, _⟩ => exact absurd hij h1t
    | ⟨1, _⟩, ⟨0, _⟩ => exact absurd hij.symm h12
    | ⟨1, _⟩, ⟨2, _⟩ => exact absurd hij h2t
    | ⟨2, _⟩, ⟨0, _⟩ => exact absurd hij.symm h1t
    | ⟨2, _⟩, ⟨1, _⟩ => exact absurd hij.symm h2t
    | ⟨k + 3, hk⟩, _ => omega
    | _, ⟨k + 3, hk⟩ => omega

/-- Computable enumeration of all 1-qubit registers `QReg 1 n`. -/
def allQRegs1 (n : Nat) : List (QReg 1 n) :=
  (List.finRange n).map mkQReg1

/-- Computable enumeration of all ordered 2-qubit registers `QReg 2 n`. -/
def allQRegs2 (n : Nat) : List (QReg 2 n) :=
  (List.finRange n).flatMap (fun c =>
    (List.finRange n).flatMap (fun t =>
      if hne : c ≠ t then [mkQReg2 c t hne] else []))

/-- Computable enumeration of all ordered 3-qubit registers `QReg 3 n`. -/
def allQRegs3 (n : Nat) : List (QReg 3 n) :=
  (List.finRange n).flatMap (fun c1 =>
    (List.finRange n).flatMap (fun c2 =>
      (List.finRange n).flatMap (fun t =>
        if h12 : c1 ≠ c2 then
          if h1t : c1 ≠ t then
            if h2t : c2 ≠ t then [mkQReg3 c1 c2 t h12 h1t h2t]
            else []
          else []
        else [])))

private theorem length_flatMap_le {α β : Type} (L : List α) (f : α → List β) (B : Nat)
    (hB : ∀ x ∈ L, (f x).length ≤ B) : (L.flatMap f).length ≤ L.length * B := by
  induction L with
  | nil => simp
  | cons a as ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have ha := hB a (List.mem_cons_self ..)
      have has := ih (fun x hx => hB x (List.mem_cons_of_mem a hx))
      omega

theorem length_allQRegs1 (n : Nat) : (allQRegs1 n).length = n := by
  simp [allQRegs1]

theorem length_allQRegs2_le (n : Nat) : (allQRegs2 n).length ≤ n ^ 2 := by
  unfold allQRegs2
  have h1 : (List.finRange n).length = n := List.length_finRange
  calc ((List.finRange n).flatMap _).length
      ≤ (List.finRange n).length * n := by
        apply length_flatMap_le
        intro c _
        calc ((List.finRange n).flatMap _).length
            ≤ (List.finRange n).length * 1 := by
              apply length_flatMap_le
              intro t _
              by_cases hne : c ≠ t <;> simp [hne]
          _ = n := by rw [h1, Nat.mul_one]
    _ = n ^ 2 := by rw [h1, Nat.pow_two]

theorem length_allQRegs3_le (n : Nat) : (allQRegs3 n).length ≤ n ^ 3 := by
  unfold allQRegs3
  have h1 : (List.finRange n).length = n := List.length_finRange
  calc ((List.finRange n).flatMap _).length
      ≤ (List.finRange n).length * (n * n) := by
        apply length_flatMap_le
        intro c1 _
        calc ((List.finRange n).flatMap _).length
            ≤ (List.finRange n).length * n := by
              apply length_flatMap_le
              intro c2 _
              calc ((List.finRange n).flatMap _).length
                  ≤ (List.finRange n).length * 1 := by
                    apply length_flatMap_le
                    intro t _
                    by_cases h12 : c1 ≠ c2 <;> by_cases h1t : c1 ≠ t <;> by_cases h2t : c2 ≠ t <;>
                      simp [h12, h1t, h2t]
                _ = n := by rw [h1, Nat.mul_one]
          _ = n * n := by rw [h1]
    _ = n ^ 3 := by
      rw [h1, Nat.pow_succ, Nat.pow_two, Nat.mul_comm (n * n) n]

theorem mem_allQRegs1 {n : Nat} (r : QReg 1 n) : r ∈ allQRegs1 n := by
  unfold allQRegs1
  rw [List.mem_map]
  refine ⟨r.wires ⟨0, by decide⟩, List.mem_finRange _, ?_⟩
  cases r with
  | mk w hinj =>
      unfold mkQReg1
      congr
      funext i
      match i with
      | ⟨0, _⟩ => rfl
      | ⟨k + 1, hk⟩ => omega

theorem mem_allQRegs2 {n : Nat} (r : QReg 2 n) : r ∈ allQRegs2 n := by
  unfold allQRegs2
  have hne : r.wires ⟨0, by decide⟩ ≠ r.wires ⟨1, by decide⟩ :=
    fun h => by have := r.inj ⟨0, by decide⟩ ⟨1, by decide⟩ h; cases this
  rw [List.mem_flatMap]
  refine ⟨r.wires ⟨0, by decide⟩, List.mem_finRange _, ?_⟩
  rw [List.mem_flatMap]
  refine ⟨r.wires ⟨1, by decide⟩, List.mem_finRange _, ?_⟩
  rw [dite_eq_left hne, List.mem_singleton]
  cases r with
  | mk w hinj =>
      unfold mkQReg2
      congr
      funext i
      match i with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
      | ⟨k + 2, hk⟩ => omega

theorem mem_allQRegs3 {n : Nat} (r : QReg 3 n) : r ∈ allQRegs3 n := by
  unfold allQRegs3
  have h12 : r.wires ⟨0, by decide⟩ ≠ r.wires ⟨1, by decide⟩ :=
    fun h => by have := r.inj ⟨0, by decide⟩ ⟨1, by decide⟩ h; cases this
  have h1t : r.wires ⟨0, by decide⟩ ≠ r.wires ⟨2, by decide⟩ :=
    fun h => by have := r.inj ⟨0, by decide⟩ ⟨2, by decide⟩ h; cases this
  have h2t : r.wires ⟨1, by decide⟩ ≠ r.wires ⟨2, by decide⟩ :=
    fun h => by have := r.inj ⟨1, by decide⟩ ⟨2, by decide⟩ h; cases this
  rw [List.mem_flatMap]
  refine ⟨r.wires ⟨0, by decide⟩, List.mem_finRange _, ?_⟩
  rw [List.mem_flatMap]
  refine ⟨r.wires ⟨1, by decide⟩, List.mem_finRange _, ?_⟩
  rw [List.mem_flatMap]
  refine ⟨r.wires ⟨2, by decide⟩, List.mem_finRange _, ?_⟩
  rw [dite_eq_left h12, dite_eq_left h1t, dite_eq_left h2t, List.mem_singleton]
  cases r with
  | mk w hinj =>
      unfold mkQReg3
      congr
      funext i
      match i with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
      | ⟨2, _⟩ => rfl
      | ⟨k + 3, hk⟩ => omega

/-- Computable enumeration of all gates `GateCode n` over `{H, X, Z, CNOT, Toffoli}` on `n` wires. -/
def allGateCodes (n : Nat) : List (GateCode n) :=
  let gH := (allQRegs1 n).map (fun r => GateCode.hadamard (r.wires ⟨0, by decide⟩))
  let gX := (allQRegs1 n).map (fun r => GateCode.pauliX (r.wires ⟨0, by decide⟩))
  let gZ := (allQRegs1 n).map (fun r => GateCode.pauliZ (r.wires ⟨0, by decide⟩))
  let gCnot := (allQRegs2 n).map (fun r =>
    GateCode.cnot (r.wires ⟨0, by decide⟩) (r.wires ⟨1, by decide⟩)
      (fun h => by have := r.inj ⟨0, by decide⟩ ⟨1, by decide⟩ h; cases this))
  let gToff := (allQRegs3 n).map (fun r =>
    GateCode.toffoli (r.wires ⟨0, by decide⟩) (r.wires ⟨1, by decide⟩) (r.wires ⟨2, by decide⟩)
      (fun h => by have := r.inj ⟨0, by decide⟩ ⟨1, by decide⟩ h; cases this)
      (fun h => by have := r.inj ⟨0, by decide⟩ ⟨2, by decide⟩ h; cases this)
      (fun h => by have := r.inj ⟨1, by decide⟩ ⟨2, by decide⟩ h; cases this))
  gH ++ gX ++ gZ ++ gCnot ++ gToff

/-- Completeness of `allGateCodes`: every `g : GateCode n` appears in `allGateCodes n`. -/
theorem mem_allGateCodes {n : Nat} (g : GateCode n) : g ∈ allGateCodes n := by
  unfold allGateCodes
  dsimp only
  simp only [List.mem_append, List.mem_map]
  cases g with
  | hadamard q =>
      exact Or.inl (Or.inl (Or.inl (Or.inl ⟨mkQReg1 q, mem_allQRegs1 _, rfl⟩)))
  | pauliX q =>
      exact Or.inl (Or.inl (Or.inl (Or.inr ⟨mkQReg1 q, mem_allQRegs1 _, rfl⟩)))
  | pauliZ q =>
      exact Or.inl (Or.inl (Or.inr ⟨mkQReg1 q, mem_allQRegs1 _, rfl⟩))
  | cnot c t hne =>
      exact Or.inl (Or.inr ⟨mkQReg2 c t hne, mem_allQRegs2 _, rfl⟩)
  | toffoli c1 c2 t h12 h1t h2t =>
      exact Or.inr ⟨mkQReg3 c1 c2 t h12 h1t h2t, mem_allQRegs3 _, rfl⟩

/-- Explicit cubic polynomial bound on the multi-qubit gate alphabet:
    `(allGateCodes n).length ≤ 3 * n + n ^ 2 + n ^ 3`. -/
theorem length_allGateCodes_bound (n : Nat) :
    (allGateCodes n).length ≤ 3 * n + n ^ 2 + n ^ 3 := by
  unfold allGateCodes
  simp only [List.length_append, List.length_map, length_allQRegs1]
  have h2 := length_allQRegs2_le n
  have h3 := length_allQRegs3_le n
  omega

/-- Computable enumeration of all circuits `c : CircuitCode n` of length `≤ s`. -/
def allCircuitsLe (n : Nat) : Nat → List (CircuitCode n)
  | 0 => [[]]
  | s + 1 =>
      [[]] ++ (allGateCodes n).flatMap (fun g => (allCircuitsLe n s).map (fun gs => g :: gs))

/-- Exact completeness characterization of `allCircuitsLe n s`:
    `c.length ≤ s ↔ c ∈ allCircuitsLe n s`. -/
theorem mem_allCircuitsLe {n s : Nat} (c : CircuitCode n) :
    c.length ≤ s ↔ c ∈ allCircuitsLe n s := by
  induction s generalizing c with
  | zero =>
      simp only [allCircuitsLe, List.mem_singleton]
      cases c with
      | nil => simp
      | cons g gs => simp
  | succ s ih =>
      simp only [allCircuitsLe, List.singleton_append, List.mem_cons, List.mem_flatMap,
        List.mem_map]
      cases c with
      | nil => simp
      | cons g gs =>
          simp only [List.length_cons, reduceCtorEq, false_or]
          constructor
          · intro hlen
            have hgs : gs ∈ allCircuitsLe n s := (ih gs).mp (by omega)
            exact ⟨g, mem_allGateCodes g, gs, hgs, rfl⟩
          · rintro ⟨g', _, gs', hgs', heq⟩
            injection heq with hg hgs_eq
            subst hgs_eq
            have hlen := (ih gs').mpr hgs'
            omega

/-- Explicit polynomial-base circuit count bound:
    `(allCircuitsLe n s).length ≤ (1 + (allGateCodes n).length) ^ s ≤ (1 + 3 * n + n ^ 2 + n ^ 3) ^ s`. -/
theorem length_allCircuitsLe_bound (n s : Nat) :
    (allCircuitsLe n s).length ≤ (1 + (allGateCodes n).length) ^ s ∧
    (allCircuitsLe n s).length ≤ (1 + 3 * n + n ^ 2 + n ^ 3) ^ s := by
  have hrec : ∀ k : Nat, (allCircuitsLe n k).length ≤ (1 + (allGateCodes n).length) ^ k := by
    intro k
    induction k with
    | zero => simp [allCircuitsLe]
    | succ k ih =>
        simp only [allCircuitsLe, List.singleton_append, List.length_cons]
        let G := (allGateCodes n).length
        have hflat : ((allGateCodes n).flatMap
            (fun g => (allCircuitsLe n k).map (fun gs => g :: gs))).length ≤
            G * (allCircuitsLe n k).length := by
          apply length_flatMap_le
          intro g _
          simp
        have h1 : 1 ≤ (1 + G) ^ k := Nat.one_le_pow k (1 + G) (by omega)
        have hmul : G * (allCircuitsLe n k).length ≤ G * (1 + G) ^ k :=
          Nat.mul_le_mul_left G ih
        have hstep : ((allGateCodes n).flatMap
            (fun g => (allCircuitsLe n k).map (fun gs => g :: gs))).length + 1 ≤
            (1 + G) ^ k + G * (1 + G) ^ k := by omega
        have hpow : (1 + G) ^ k + G * (1 + G) ^ k = (1 + G) ^ (k + 1) := by
          calc (1 + G) ^ k + G * (1 + G) ^ k
              = 1 * (1 + G) ^ k + G * (1 + G) ^ k := by rw [Nat.one_mul]
            _ = (1 + G) * (1 + G) ^ k := (Nat.add_mul 1 G ((1 + G) ^ k)).symm
            _ = (1 + G) ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [← hpow]
        exact hstep
  have hmain := hrec s
  refine ⟨hmain, Nat.le_trans hmain (Nat.pow_le_pow_left ?_ s)⟩
  have hg := length_allGateCodes_bound n
  omega

/-- Constructive tree-splitting / Cantor minority diagonalizer over `m` sequential query points
    starting at `offset` (100% computable, zero `Classical.choice`, zero `DecidableEq α`). -/
def hardSeq {α : Type} (evalIdx : α → Nat → Bool) (offset : Nat) :
    Nat → List α → (Nat → Bool)
  | 0, _ => fun _ => false
  | m + 1, L =>
      let Lf := L.filter (fun c => !(evalIdx c offset))
      let Lt := L.filter (fun c => evalIdx c offset)
      if Lf.length ≤ Lt.length then
        fun q => if q = offset then false else hardSeq evalIdx (offset + 1) m Lf q
      else
        fun q => if q = offset then true else hardSeq evalIdx (offset + 1) m Lt q

private theorem filter_neg_add_filter_length {α : Type} (p : α → Bool) (L : List α) :
    (L.filter (fun x => !(p x))).length + (L.filter p).length = L.length := by
  induction L with
  | nil => rfl
  | cons a as ih =>
      cases hp : p a <;> simp [List.filter, hp] <;> omega

/-- At every step of `hardSeq`, if `L.length < 2 ^ m`, every `c ∈ L` disagrees with
    `hardSeq evalIdx offset m L` at an explicit index `q ∈ [offset, offset + m)`. -/
theorem hardSeq_disagrees {α : Type} (evalIdx : α → Nat → Bool) :
    ∀ (m offset : Nat) (L : List α),
      L.length < 2 ^ m →
      ∀ c ∈ L, ∃ q : Nat, offset ≤ q ∧ q < offset + m ∧
        evalIdx c q ≠ hardSeq evalIdx offset m L q
  | 0, _, L, hL, c, hc => by
      simp only [Nat.pow_zero, Nat.lt_one_iff, List.length_eq_zero_iff] at hL
      subst hL
      cases hc
  | m + 1, offset, L, hL, c, hc => by
      let Lf := L.filter (fun x => !(evalIdx x offset))
      let Lt := L.filter (fun x => evalIdx x offset)
      have hpart : Lf.length + Lt.length = L.length :=
        filter_neg_add_filter_length (fun x => evalIdx x offset) L
      have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ, Nat.mul_two]
      unfold hardSeq
      dsimp only
      by_cases hle : (L.filter (fun x => !(evalIdx x offset))).length ≤
          (L.filter (fun x => evalIdx x offset)).length
      · rw [ite_eq_left hle]
        cases hval : evalIdx c offset with
        | true =>
            refine ⟨offset, Nat.le_refl offset, by omega, ?_⟩
            rw [hval, ite_eq_left rfl]
            decide
        | false =>
            have hLf_lt : Lf.length < 2 ^ m := by dsimp [Lf, Lt] at hpart ⊢; omega
            have hc_mem : c ∈ Lf := List.mem_filter.mpr ⟨hc, by simp [hval]⟩
            obtain ⟨q, hq_ge, hq_lt, hne⟩ := hardSeq_disagrees evalIdx m (offset + 1) Lf hLf_lt c hc_mem
            refine ⟨q, by omega, by omega, ?_⟩
            simp only [show q ≠ offset by omega, ↓reduceIte]
            exact hne
      · rw [ite_eq_right hle]
        cases hval : evalIdx c offset with
        | false =>
            refine ⟨offset, Nat.le_refl offset, by omega, ?_⟩
            rw [hval, ite_eq_left rfl]
            decide
        | true =>
            have hLt_lt : Lt.length < 2 ^ m := by dsimp [Lf, Lt] at hpart ⊢; omega
            have hc_mem : c ∈ Lt := List.mem_filter.mpr ⟨hc, hval⟩
            obtain ⟨q, hq_ge, hq_lt, hne⟩ := hardSeq_disagrees evalIdx m (offset + 1) Lt hLt_lt c hc_mem
            refine ⟨q, by omega, by omega, ?_⟩
            simp only [show q ≠ offset by omega, ↓reduceIte]
            exact hne

/-- **Constructive Hard Truth-Table Constructor (`hardTable`)**:
    Given any list `L : List α` of `< 2 ^ (2 ^ n)` circuits and any evaluator
    `eval : α → (Fin n → Bool) → Bool`, builds a concrete Boolean function `(Fin n → Bool) → Bool`
    not computed by any `c ∈ L`, using zero `Classical.choice`. -/
def hardTable {α : Type} {n : Nat} (L : List α) (eval : α → (Fin n → Bool) → Bool) :
    (Fin n → Bool) → Bool :=
  fun x =>
    hardSeq (fun c q => if h : q < 2 ^ n then eval c (basisBits ⟨q, h⟩) else false)
      0 (2 ^ n) L (basisIndex x).val

/-- Constructive input witness: when `L.length < 2 ^ (2 ^ n)`, for every `c ∈ L` there is an
    explicit input `x : Fin n → Bool` where `eval c x ≠ hardTable L eval x`. -/
theorem hardTable_disagrees_witness {α : Type} {n : Nat} (L : List α)
    (eval : α → (Fin n → Bool) → Bool) (hL : L.length < 2 ^ (2 ^ n)) :
    ∀ c ∈ L, ∃ x : Fin n → Bool, eval c x ≠ hardTable L eval x := by
  intro c hc
  obtain ⟨q, _, hq_lt, hne⟩ := hardSeq_disagrees
    (fun c' q' => if h : q' < 2 ^ n then eval c' (basisBits ⟨q', h⟩) else false)
    (2 ^ n) 0 L hL c hc
  have hq : q < 2 ^ n := by omega
  let x : Fin n → Bool := basisBits ⟨q, hq⟩
  refine ⟨x, ?_⟩
  simp only [hq, ↓reduceDIte] at hne
  unfold hardTable
  have hidx : (basisIndex x).val = q := by
    dsimp only [x]
    rw [basisIndex_basisBits]
  rw [hidx]
  exact hne

/-- **Combinatorial Pigeonhole / Constructive Shannon Diagonalization (`exists_bool_table_outside_circuit_list`)**:
    For any list `L` of circuits and evaluator `eval : α → (Fin n → Bool) → Bool`, if
    `L.length < 2 ^ (2 ^ n)`, then `hardTable L eval` is computed by NO circuit in `L`. -/
theorem hardTable_not_computed_by_list {α : Type} {n : Nat} (L : List α)
    (eval : α → (Fin n → Bool) → Bool) (hL : L.length < 2 ^ (2 ^ n)) :
    ∀ c ∈ L, eval c ≠ hardTable L eval := by
  intro c hc heq
  obtain ⟨x, hx⟩ := hardTable_disagrees_witness L eval hL c hc
  exact hx (congrFun heq x)

theorem exists_bool_table_outside_circuit_list {α : Type} {n : Nat} (L : List α)
    (eval : α → (Fin n → Bool) → Bool) (hL : L.length < 2 ^ (2 ^ n)) :
    ∃ f : (Fin n → Bool) → Bool, ∀ c ∈ L, eval c ≠ f :=
  ⟨hardTable L eval, hardTable_not_computed_by_list L eval hL⟩

/-- Computable enumeration of all `2 ^ m` Boolean vectors `Fin m → Bool`. -/
def allBoolVecs : (m : Nat) → List (Fin m → Bool)
  | 0 => [fun i => i.elim0]
  | m + 1 =>
      (allBoolVecs m).map (fun v => Fin.cases false v) ++
        (allBoolVecs m).map (fun v => Fin.cases true v)

theorem length_allBoolVecs (m : Nat) : (allBoolVecs m).length = 2 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [allBoolVecs, List.length_append, List.length_map, ih, Nat.pow_succ, Nat.mul_two]

theorem mem_allBoolVecs : {m : Nat} → (v : Fin m → Bool) → v ∈ allBoolVecs m
  | 0, v => by
      simp only [allBoolVecs, List.mem_singleton]
      exact funext (fun i => i.elim0)
  | m + 1, v => by
      simp only [allBoolVecs, List.mem_append, List.mem_map]
      let tail : Fin m → Bool := fun i => v i.succ
      cases hv0 : v 0 with
      | false =>
          left
          refine ⟨tail, mem_allBoolVecs tail, ?_⟩
          funext k
          exact Fin.cases hv0.symm (fun _ => rfl) k
      | true =>
          right
          refine ⟨tail, mem_allBoolVecs tail, ?_⟩
          funext k
          exact Fin.cases hv0.symm (fun _ => rfl) k

private theorem nodup_map_of_inj {α β : Type} {f : α → β} (hf : ∀ x y, f x = f y → x = y) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => by simp
  | a :: as, h => by
      rw [List.nodup_cons] at h
      simp only [List.map_cons, List.nodup_cons, List.mem_map]
      exact ⟨fun ⟨x, hx, heq⟩ => h.1 (hf x a heq ▸ hx), nodup_map_of_inj hf h.2⟩

theorem nodup_allBoolVecs : (m : Nat) → (allBoolVecs m).Nodup
  | 0 => by simp [allBoolVecs]
  | m + 1 => by
      unfold allBoolVecs
      rw [List.nodup_append]
      have ih := nodup_allBoolVecs m
      have hinjF : ∀ v1 v2 : Fin m → Bool,
          (Fin.cases false v1 : Fin (m + 1) → Bool) = Fin.cases false v2 → v1 = v2 :=
        fun v1 v2 h => funext (fun i => congrFun h i.succ)
      have hinjT : ∀ v1 v2 : Fin m → Bool,
          (Fin.cases true v1 : Fin (m + 1) → Bool) = Fin.cases true v2 → v1 = v2 :=
        fun v1 v2 h => funext (fun i => congrFun h i.succ)
      refine ⟨nodup_map_of_inj hinjF ih, nodup_map_of_inj hinjT ih, ?_⟩
      intro f hf g hg heq
      rw [List.mem_map] at hf hg
      obtain ⟨v1, _, rfl⟩ := hf
      obtain ⟨v2, _, rfl⟩ := hg
      have h0 := congrFun heq 0
      simp at h0

/-- Computable duplicate-free enumeration of all `2 ^ (2 ^ n)` Boolean functions `(Fin n → Bool) → Bool`. -/
def allBoolTables (n : Nat) : List ((Fin n → Bool) → Bool) :=
  (allBoolVecs (2 ^ n)).map (fun v x => v (basisIndex x))

theorem length_allBoolTables (n : Nat) : (allBoolTables n).length = 2 ^ (2 ^ n) := by
  simp [allBoolTables, length_allBoolVecs]

theorem mem_allBoolTables {n : Nat} (f : (Fin n → Bool) → Bool) : f ∈ allBoolTables n := by
  unfold allBoolTables
  rw [List.mem_map]
  refine ⟨fun idx => f (basisBits idx), mem_allBoolVecs _, ?_⟩
  funext x
  dsimp only
  rw [basisBits_basisIndex]

theorem nodup_allBoolTables (n : Nat) : (allBoolTables n).Nodup := by
  unfold allBoolTables
  refine nodup_map_of_inj (fun v1 v2 h => ?_) (nodup_allBoolVecs (2 ^ n))
  funext idx
  have hx := congrFun h (basisBits idx)
  rwa [basisIndex_basisBits] at hx

/-- Computable Boolean predicate checking whether SOME circuit in `L` computes `f`. -/
def isComputedByList {α : Type} {n : Nat} (L : List α)
    (eval : α → (Fin n → Bool) → Bool) (f : (Fin n → Bool) → Bool) : Bool :=
  L.any (fun c => boolFunEqBool (eval c) f)

private theorem filter_eq_nil_of_forall_false {β : Type} (p : β → Bool) :
    ∀ (l : List β), (∀ b ∈ l, p b = false) → l.filter p = []
  | [], _ => rfl
  | b :: bs, h => by
      have hb : p b = false := h b (List.mem_cons_self ..)
      have hbs : bs.filter p = [] :=
        filter_eq_nil_of_forall_false p bs (fun x hx => h x (List.mem_cons_of_mem b hx))
      simp [List.filter, hb, hbs]

private theorem countP_nodup_eq_le_one {β : Type} (T : List β) (hnd : T.Nodup)
    (p : β → Bool) (huniq : ∀ x y, p x = true → p y = true → x = y) :
    (T.filter p).length ≤ 1 := by
  induction T with
  | nil => simp
  | cons a as ih =>
      rw [List.nodup_cons] at hnd
      rcases hnd with ⟨ha_not_mem, has_nd⟩
      cases hpa : p a with
      | false =>
          simp only [List.filter, hpa]
          exact ih has_nd
      | true =>
          have hnil : as.filter p = [] :=
            filter_eq_nil_of_forall_false p as (fun b hb => by
              cases hpb : p b with
              | false => rfl
              | true =>
                  have hab := huniq a b hpa hpb
                  subst hab
                  exact absurd hb ha_not_mem)
          simp [List.filter, hpa, hnil]

private theorem filter_any_length_le {α β : Type} (T : List β) (hnd : T.Nodup)
    (L : List α) (rel : α → β → Bool)
    (huniq : ∀ c x y, rel c x = true → rel c y = true → x = y) :
    (T.filter (fun b => L.any (fun c => rel c b))).length ≤ L.length := by
  induction L with
  | nil =>
      have hnil : T.filter (fun b => ([] : List α).any (fun c => rel c b)) = [] :=
        filter_eq_nil_of_forall_false _ T (fun _ _ => rfl)
      rw [hnil]
      exact Nat.le_refl 0
  | cons c cs ih =>
      have hpred : (fun b => (c :: cs).any (fun c' => rel c' b)) =
          (fun b => rel c b || cs.any (fun c' => rel c' b)) :=
        funext (fun _ => List.any_cons)
      rw [hpred]
      have hsub : ∀ U : List β,
          (U.filter (fun b => rel c b || cs.any (fun c' => rel c' b))).length ≤
          (U.filter (fun b => rel c b)).length +
            (U.filter (fun b => cs.any (fun c' => rel c' b))).length := by
        intro U
        induction U with
        | nil => simp
        | cons u us ihu =>
            simp only [List.filter]
            cases rel c u <;> cases cs.any (fun c' => rel c' u) <;> simp <;> omega
      have h1 := countP_nodup_eq_le_one T hnd (fun b => rel c b) (huniq c)
      have h2 := hsub T
      simp only [List.length_cons]
      omega

/-- **Exact Anti-Largeness Counting Bound (`anti_largeness_count_le_circuit_list`)**:
    Among all `2 ^ (2 ^ n)` Boolean functions in `allBoolTables n`, the number of functions
    computed by any circuit in `L` is at most `L.length`. -/
theorem anti_largeness_count_le_circuit_list {α : Type} {n : Nat} (L : List α)
    (eval : α → (Fin n → Bool) → Bool) :
    ((allBoolTables n).filter (isComputedByList L eval)).length ≤ L.length := by
  unfold isComputedByList
  apply filter_any_length_le (allBoolTables n) (nodup_allBoolTables n) L
    (fun c f => boolFunEqBool (eval c) f)
  intro c x y hx hy
  have hx' := (boolFunEqBool_eq_true_iff (eval c) x).mp hx
  have hy' := (boolFunEqBool_eq_true_iff (eval c) y).mp hy
  exact hx'.symm.trans hy'

/-- **Shannon Anti-Largeness for Bounded-Error, Clean, & Catalytic Quantum MCSP**:
    1. Whenever `(1 + 3 * w + w^2 + w^3) ^ s < 2 ^ (2 ^ n)` (`w = (n + 1) + a`), the explicit
       computable function `hardTable (allCircuitsLe w s) (mqcspEval n a)` lies OUTSIDE `InMQCSP n a s`
       (and hence outside `InCleanMCSP n a s` and `InRevCleanMCSP n a s`).
    2. Whenever `2 * (1 + 3 * w + w^2 + w^3) ^ s < 2 ^ (2 ^ n)`, strictly fewer than HALF
       (`< 2 ^ (2 ^ n) / 2` in doubled form `2 * easyCount < 2 ^ (2 ^ n)`) of all `n`-bit Boolean
       truth tables admit size-`≤ s` bounded-error quantum circuits. -/
theorem shannon_quantum_mcsp_anti_largeness (n a s : Nat) :
    let w := (n + 1) + a
    let L := allCircuitsLe w s
    ((1 + 3 * w + w ^ 2 + w ^ 3) ^ s < 2 ^ (2 ^ n) →
      ¬ InMQCSP n a s (hardTable L (mqcspEval n a)) ∧
      ¬ InCleanMCSP n a s (hardTable L (mqcspEval n a))) ∧
    (2 * (1 + 3 * w + w ^ 2 + w ^ 3) ^ s < 2 ^ (2 ^ n) →
      2 * ((allBoolTables n).filter (isComputedByList L (mqcspEval n a))).length <
        (allBoolTables n).length) := by
  intro w L
  have hlen_bound := (length_allCircuitsLe_bound w s).2
  constructor
  · intro hlt
    have hL_lt : L.length < 2 ^ (2 ^ n) := Nat.lt_of_le_of_lt hlen_bound hlt
    have hnotMQ : ¬ InMQCSP n a s (hardTable L (mqcspEval n a)) := by
      rintro ⟨c, hclen, hborn⟩
      have hc_mem : c ∈ L := (mem_allCircuitsLe c).mp hclen
      exact hardTable_not_computed_by_list L (mqcspEval n a) hL_lt c hc_mem hborn.eq_mqcspEval
    exact ⟨hnotMQ, fun hclean => hnotMQ hclean.toMQCSP⟩
  · intro hlt2
    have hanti := anti_largeness_count_le_circuit_list L (mqcspEval n a)
    dsimp only [L] at hanti ⊢
    rw [length_allBoolTables]
    omega

/-- Constructive hard truth table against arbitrary-catalyst quantum catalytic circuits `InCMCSP`. -/
theorem shannon_catalytic_mcsp_hard_table (n a cat s : Nat)
    (hlt : (1 + 3 * ((n + 1) + a + cat) + ((n + 1) + a + cat) ^ 2 + ((n + 1) + a + cat) ^ 3) ^ s <
      2 ^ (2 ^ n)) :
    let L := allCircuitsLe ((n + 1) + a + cat) s
    ¬ InCMCSP n a cat s (hardTable L (cmcspEval n a cat)) := by
  intro L
  have hL_lt : L.length < 2 ^ (2 ^ n) :=
    Nat.lt_of_le_of_lt (length_allCircuitsLe_bound ((n + 1) + a + cat) s).2 hlt
  rintro ⟨c, hclen, hcat⟩
  have hc_mem : c ∈ L := (mem_allCircuitsLe c).mp hclen
  exact hardTable_not_computed_by_list L (cmcspEval n a cat) hL_lt c hc_mem hcat.eq_cmcspEval

/-! ### Part 3: Constructive Gate-Peeling Search-to-Decision for `UMCSP` (`arXiv:2108.03171`) -/

/-- **Gate-Peeling Search-to-Decision Synthesizer (`peelCircuit`)**:
    Given a `UMCSP` decision oracle `dec : Nat → Mat (2^n) (2^n) DyadicQ → Bool`, finds a
    minimum-size `{H, X, Z, CNOT, Toffoli}` circuit realizing `U` (if `InUMCSP n s U`). -/
def peelCircuit {n : Nat} (dec : Nat → Mat (2 ^ n) (2 ^ n) DyadicQ → Bool) :
    Nat → Mat (2 ^ n) (2 ^ n) DyadicQ → Option (CircuitCode n)
  | 0, U => if dec 0 U then some [] else none
  | s + 1, U =>
      if dec s U then
        peelCircuit dec s U
      else
        match (allGateCodes n).find? (fun g => dec s (matMul (transpose (evalGateMat g)) U)) with
        | none => none
        | some g =>
            match peelCircuit dec s (matMul (transpose (evalGateMat g)) U) with
            | none => none
            | some rest => some (rest ++ [g])

/-- Query-counting scan over a gate list, counting every invocation of `dec`. -/
def findGateTraced {n : Nat} (dec : Nat → Mat (2 ^ n) (2 ^ n) DyadicQ → Bool)
    (k : Nat) (U : Mat (2 ^ n) (2 ^ n) DyadicQ) :
    List (GateCode n) → Option (GateCode n) × Nat
  | [] => (none, 0)
  | g :: gs =>
      if dec k (matMul (transpose (evalGateMat g)) U) then
        (some g, 1)
      else
        let p := findGateTraced dec k U gs
        (p.1, 1 + p.2)

theorem findGateTraced_fst {n : Nat} (dec : Nat → Mat (2 ^ n) (2 ^ n) DyadicQ → Bool)
    (k : Nat) (U : Mat (2 ^ n) (2 ^ n) DyadicQ) (gs : List (GateCode n)) :
    (findGateTraced dec k U gs).1 =
      gs.find? (fun g => dec k (matMul (transpose (evalGateMat g)) U)) := by
  induction gs with
  | nil => rfl
  | cons g tail ih =>
      unfold findGateTraced List.find?
      cases dec k (matMul (transpose (evalGateMat g)) U) with
      | true => rfl
      | false => exact ih

theorem findGateTraced_queries_le {n : Nat} (dec : Nat → Mat (2 ^ n) (2 ^ n) DyadicQ → Bool)
    (k : Nat) (U : Mat (2 ^ n) (2 ^ n) DyadicQ) (gs : List (GateCode n)) :
    (findGateTraced dec k U gs).2 ≤ gs.length := by
  induction gs with
  | nil => simp [findGateTraced]
  | cons g tail ih =>
      unfold findGateTraced
      cases dec k (matMul (transpose (evalGateMat g)) U) with
      | true => simp
      | false => simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega

/-- Instrumented gate-peeling synthesizer returning `(peelCircuit dec s U, oracleQueryCount)`. -/
def peelCircuitTraced {n : Nat} (dec : Nat → Mat (2 ^ n) (2 ^ n) DyadicQ → Bool) :
    Nat → Mat (2 ^ n) (2 ^ n) DyadicQ → Option (CircuitCode n) × Nat
  | 0, U => (if dec 0 U then some [] else none, 1)
  | s + 1, U =>
      if dec s U then
        let p := peelCircuitTraced dec s U
        (p.1, 1 + p.2)
      else
        let scan := findGateTraced dec s U (allGateCodes n)
        match scan.1 with
        | none => (none, 1 + scan.2)
        | some g =>
            let recCall := peelCircuitTraced dec s (matMul (transpose (evalGateMat g)) U)
            (match recCall.1 with
              | none => none
              | some rest => some (rest ++ [g]),
             1 + scan.2 + recCall.2)

theorem peelCircuitTraced_fst {n : Nat} (dec : Nat → Mat (2 ^ n) (2 ^ n) DyadicQ → Bool) :
    ∀ (s : Nat) (U : Mat (2 ^ n) (2 ^ n) DyadicQ),
      (peelCircuitTraced dec s U).1 = peelCircuit dec s U
  | 0, U => rfl
  | s + 1, U => by
      unfold peelCircuitTraced peelCircuit
      cases dec s U with
      | true =>
          simp only [↓reduceIte]
          exact peelCircuitTraced_fst dec s U
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, findGateTraced_fst]
          cases (allGateCodes n).find? (fun g => dec s (matMul (transpose (evalGateMat g)) U)) with
          | none => rfl
          | some g =>
              simp only
              rw [peelCircuitTraced_fst dec s (matMul (transpose (evalGateMat g)) U)]

/-- Exact oracle query complexity bound for `peelCircuitTraced`:
    uses at most `1 + s * (1 + |allGateCodes n|) ≤ (s + 1) * (1 + |allGateCodes n|)` calls to `dec`. -/
theorem peelCircuitTraced_queries_bound {n : Nat} (dec : Nat → Mat (2 ^ n) (2 ^ n) DyadicQ → Bool)
    (s : Nat) (U : Mat (2 ^ n) (2 ^ n) DyadicQ) :
    (peelCircuitTraced dec s U).2 ≤ 1 + s * (1 + (allGateCodes n).length) ∧
    (peelCircuitTraced dec s U).2 ≤ (s + 1) * (1 + (allGateCodes n).length) ∧
    (peelCircuitTraced dec s U).2 ≤ (s + 1) * (1 + 3 * n + n ^ 2 + n ^ 3) := by
  have htight : ∀ (k : Nat) (V : Mat (2 ^ n) (2 ^ n) DyadicQ),
      (peelCircuitTraced dec k V).2 ≤ 1 + k * (1 + (allGateCodes n).length) := by
    intro k
    induction k with
    | zero => intro V; simp [peelCircuitTraced]
    | succ k ih =>
        intro V
        unfold peelCircuitTraced
        have hscan := findGateTraced_queries_le dec k V (allGateCodes n)
        cases dec k V with
        | true =>
            simp only [↓reduceIte]
            have hrec := ih V
            rw [Nat.succ_mul]
            omega
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases (findGateTraced dec k V (allGateCodes n)).1 with
            | none =>
                dsimp only
                rw [Nat.succ_mul]
                omega
            | some g =>
                dsimp only
                have hrec := ih (matMul (transpose (evalGateMat g)) V)
                rw [Nat.succ_mul]
                omega
  have h1 := htight s U
  have h2 : 1 + s * (1 + (allGateCodes n).length) ≤ (s + 1) * (1 + (allGateCodes n).length) := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hg := length_allGateCodes_bound n
  refine ⟨h1, Nat.le_trans h1 h2, Nat.le_trans (Nat.le_trans h1 h2) ?_⟩
  exact Nat.mul_le_mul_left (s + 1) (by omega)

private theorem list_eq_append_last {α : Type} :
    ∀ (l : List α), l ≠ [] → ∃ (init : List α) (last : α), l = init ++ [last]
  | [], h => absurd rfl h
  | [a], _ => ⟨[], a, rfl⟩
  | a :: b :: tail, _ => by
      obtain ⟨init, last, heq⟩ := list_eq_append_last (b :: tail) (fun h => by cases h)
      exact ⟨a :: init, last, by simp [heq]⟩

private theorem evalCircuitMat_singleton {n : Nat} (g : GateCode n) :
    evalCircuitMat [g] = evalGateMat g := by
  simp [evalCircuitMat, matMul_id_left]

/-- **Chia–Chou–Zhang–Zhang Gate-Peeling Search-to-Decision Theorem (`peelCircuit_sound_and_complete`)**:
    Assuming `dec` decides `InUMCSP n k` for all `k ≤ s`:
    1. **Soundness & Global Minimum-Length Optimality**: if `peelCircuit dec s U = some c`, then
       `c.length ≤ s`, `evalCircuitMat c = U`, and `c` has minimum gate count among ALL circuits
       realizing `U` (`∀ c', evalCircuitMat c' = U → c.length ≤ c'.length`).
    2. **Exact Tightness**: if additionally `0 < s → ¬ InUMCSP n (s - 1) U` (in particular whenever
       `¬ InUMCSP n (s - 1) U`), then `c.length = s`.
    3. **Completeness**: if `InUMCSP n s U`, then `peelCircuit dec s U` returns `some c`.
    4. **Polynomial Query Complexity**: the execution makes at most
       `(s + 1) * (1 + (allGateCodes n).length)` calls to `dec`. -/
theorem peelCircuit_sound_and_complete
    {n : Nat} (s : Nat) {dec : Nat → Mat (2 ^ n) (2 ^ n) DyadicQ → Bool}
    (hdec : ∀ k ≤ s, ∀ V : Mat (2 ^ n) (2 ^ n) DyadicQ, dec k V = true ↔ InUMCSP n k V)
    (U : Mat (2 ^ n) (2 ^ n) DyadicQ) :
    (∀ c : CircuitCode n, peelCircuit dec s U = some c →
      c.length ≤ s ∧ evalCircuitMat c = U ∧
      (∀ c' : CircuitCode n, evalCircuitMat c' = U → c.length ≤ c'.length) ∧
      ((0 < s → ¬ InUMCSP n (s - 1) U) → c.length = s) ∧
      (¬ InUMCSP n (s - 1) U → c.length = s)) ∧
    (InUMCSP n s U → ∃ c : CircuitCode n, peelCircuit dec s U = some c) ∧
    (peelCircuitTraced dec s U).1 = peelCircuit dec s U ∧
    (peelCircuitTraced dec s U).2 ≤ (s + 1) * (1 + (allGateCodes n).length) := by
  have hcore : ∀ (m : Nat), m ≤ s → ∀ (W : Mat (2 ^ n) (2 ^ n) DyadicQ),
      (∀ c : CircuitCode n, peelCircuit dec m W = some c →
        c.length ≤ m ∧ evalCircuitMat c = W ∧
        (∀ c' : CircuitCode n, evalCircuitMat c' = W → c.length ≤ c'.length)) ∧
      (InUMCSP n m W → ∃ c : CircuitCode n, peelCircuit dec m W = some c) := by
    intro m
    induction m with
    | zero =>
        intro hm W
        unfold peelCircuit
        constructor
        · intro c hsome
          cases hd : dec 0 W with
          | false => rw [hd] at hsome; cases hsome
          | true =>
              rw [hd] at hsome
              simp only [↓reduceIte, Option.some.injEq] at hsome
              subst hsome
              obtain ⟨c0, hlen0, heval0⟩ := (hdec 0 hm W).mp hd
              have hc0 : c0 = [] := List.length_eq_zero_iff.mp (by omega)
              subst hc0
              exact ⟨Nat.le_refl 0, heval0, fun _ _ => Nat.zero_le _⟩
        · intro hW
          have hd : dec 0 W = true := (hdec 0 hm W).mpr hW
          exact ⟨[], by rw [hd]; rfl⟩
    | succ m ih =>
        intro hm W
        have hm_le : m ≤ s := Nat.le_of_succ_le hm
        unfold peelCircuit
        cases hd : dec m W with
        | true =>
            simp only [↓reduceIte]
            obtain ⟨ihSound, ihComp⟩ := ih hm_le W
            refine ⟨fun c hc => ?_, fun _ => ihComp ((hdec m hm_le W).mp hd)⟩
            obtain ⟨hlen, heval, hmin⟩ := ihSound c hc
            exact ⟨Nat.le_succ_of_le hlen, heval, hmin⟩
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hnot_m : ¬ InUMCSP n m W := fun hIn => by
              have := (hdec m hm_le W).mpr hIn
              rw [hd] at this; cases this
            constructor
            · intro c hsome
              cases hfind : (allGateCodes n).find?
                  (fun g => dec m (matMul (transpose (evalGateMat g)) W)) with
              | none => rw [hfind] at hsome; cases hsome
              | some g =>
                  rw [hfind] at hsome
                  dsimp only at hsome
                  let W' := matMul (transpose (evalGateMat g)) W
                  cases hrec : peelCircuit dec m W' with
                  | none => rw [hrec] at hsome; cases hsome
                  | some rest =>
                      rw [hrec] at hsome
                      simp only [Option.some.injEq] at hsome
                      subst hsome
                      obtain ⟨hlenRest, hevalRest, _⟩ := (ih hm_le W').1 rest hrec
                      have hlenSucc : (rest ++ [g]).length ≤ m + 1 := by
                        rw [List.length_append, List.length_singleton]; omega
                      have hevalSucc : evalCircuitMat (rest ++ [g]) = W := by
                        rw [evalCircuitMat_append, evalCircuitMat_singleton, hevalRest]
                        dsimp only [W']
                        rw [← matMul_assoc, (evalGateMat_orthogonal g).2, matMul_id_left]
                      refine ⟨hlenSucc, hevalSucc, fun c' hc' => ?_⟩
                      by_cases hle' : c'.length ≤ m
                      · exact absurd ⟨c', hle', hc'⟩ hnot_m
                      · omega
            · rintro ⟨c0, hlen0, heval0⟩
              have hc0_ne : c0 ≠ [] := by
                intro hnil; subst hnil
                exact hnot_m ⟨[], Nat.zero_le m, heval0⟩
              obtain ⟨rest0, g0, rfl⟩ := list_eq_append_last c0 hc0_ne
              rw [List.length_append, List.length_singleton] at hlen0
              have hrest0_le : rest0.length ≤ m := by omega
              have hW'0 : evalCircuitMat rest0 = matMul (transpose (evalGateMat g0)) W := by
                rw [← heval0, evalCircuitMat_append, evalCircuitMat_singleton,
                  ← matMul_assoc, (evalGateMat_orthogonal g0).1, matMul_id_left]
              have hdec_g0 : dec m (matMul (transpose (evalGateMat g0)) W) = true :=
                (hdec m hm_le _).mpr ⟨rest0, hrest0_le, hW'0⟩
              cases hfind : (allGateCodes n).find?
                  (fun g => dec m (matMul (transpose (evalGateMat g)) W)) with
              | none =>
                  rw [List.find?_eq_none] at hfind
                  exact absurd hdec_g0 (hfind g0 (mem_allGateCodes g0))
              | some gStar =>
                  have hgStar_dec : dec m (matMul (transpose (evalGateMat gStar)) W) = true :=
                    @List.find?_some _
                      (fun g => dec m (matMul (transpose (evalGateMat g)) W)) _ _ hfind
                  have hInStar : InUMCSP n m (matMul (transpose (evalGateMat gStar)) W) :=
                    (hdec m hm_le _).mp hgStar_dec
                  obtain ⟨rest, hrest⟩ := (ih hm_le _).2 hInStar
                  refine ⟨rest ++ [gStar], ?_⟩
                  simp only [hrest]
  obtain ⟨hSound, hComp⟩ := hcore s (Nat.le_refl s) U
  refine ⟨fun c hc => ?_, hComp,
    peelCircuitTraced_fst dec s U,
    (peelCircuitTraced_queries_bound dec s U).2.1⟩
  obtain ⟨hlen, heval, hmin⟩ := hSound c hc
  have hexact : (0 < s → ¬ InUMCSP n (s - 1) U) → c.length = s := by
    intro hprev
    cases s with
    | zero => omega
    | succ s' =>
        have hn : ¬ InUMCSP n s' U := hprev (Nat.succ_pos s')
        by_cases hlt : c.length ≤ s'
        · exact absurd ⟨c, hlt, heval⟩ hn
        · omega
  exact ⟨hlen, heval, hmin, hexact, fun hn => hexact (fun _ => hn)⟩

/-- Computable reference `UMCSP` decision procedure scanning `allCircuitsLe n s`. -/
def decideUMCSP (n s : Nat) (U : Mat (2 ^ n) (2 ^ n) DyadicQ) : Bool :=
  (allCircuitsLe n s).any (fun c => matEqBool (evalCircuitMat c) U)

theorem decideUMCSP_eq_true_iff (n s : Nat) (U : Mat (2 ^ n) (2 ^ n) DyadicQ) :
    decideUMCSP n s U = true ↔ InUMCSP n s U := by
  unfold decideUMCSP InUMCSP
  simp only [List.any_eq_true, matEqBool_eq_true_iff]
  constructor
  · rintro ⟨c, hc_mem, heval⟩
    exact ⟨c, (mem_allCircuitsLe c).mpr hc_mem, heval⟩
  · rintro ⟨c, hlen, heval⟩
    exact ⟨c, (mem_allCircuitsLe c).mp hlen, heval⟩

/-- End-to-end executable minimum-circuit synthesis corollary (`umcsp_search_to_decision`). -/
theorem umcsp_search_to_decision (n s : Nat) (U : Mat (2 ^ n) (2 ^ n) DyadicQ) :
    (∀ c : CircuitCode n, peelCircuit (decideUMCSP n) s U = some c →
      c.length ≤ s ∧ evalCircuitMat c = U ∧
      (∀ c' : CircuitCode n, evalCircuitMat c' = U → c.length ≤ c'.length) ∧
      (¬ InUMCSP n (s - 1) U → c.length = s)) ∧
    (InUMCSP n s U ↔ (peelCircuit (decideUMCSP n) s U).isSome = true) := by
  have hmain := peelCircuit_sound_and_complete s
    (fun k _ V => decideUMCSP_eq_true_iff n k V) U
  refine ⟨fun c hc => ?_, ?_⟩
  · obtain ⟨hlen, heval, hmin, _, hexact⟩ := hmain.1 c hc
    exact ⟨hlen, heval, hmin, hexact⟩
  · constructor
    · intro hIn
      obtain ⟨c, hc⟩ := hmain.2.1 hIn
      simp [hc]
    · intro hisSome
      rw [Option.isSome_iff_exists] at hisSome
      obtain ⟨c, hc⟩ := hisSome
      obtain ⟨hlen, heval, _⟩ := hmain.1 c hc
      exact ⟨c, hlen, heval⟩

end PvPCore
