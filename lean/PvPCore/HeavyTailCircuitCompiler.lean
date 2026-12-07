/-
  PvPCore/HeavyTailCircuitCompiler.lean
  Constructive, `Classical.choice`-free gate-level compiler compiling the `HeavyTailQCL`
  constructions (`LMT00` oblivious catalytic-tape step `Φ = ρ ∘ α`, collision-free 4-case
  stall bijection `S_x`, Truncated Bennett Probe `P_x`, and Symmetric Shift-Counter Unitary
  `W_sym`) down to explicit elementary `{pauliX, cnot, toffoli}` `Syntax.CircuitCode` gate
  lists with closed-form polynomial gate-count bounds, exact `Syntax.evalCircuitMat`
  permutation semantics, `Syntax.RealizesCatalytic` contracts, and entangled reference-tensor
  (`evalCircuitMat c ⊗ I_{dR}`) exactness:

  - Part 1: Classical Toffoli-only circuit semantics (`isClassicalToffoliGate`,
            `isToffoliOnlyCircuit`, `evalCircuitMat_perm_of_basisAction`,
            `evalCircuitMat_reverse_inv`, `applyCircuitTensor_eq_applyBijectionTensor`),
            Barenco clean-ancilla Multi-Controlled NOT (`mcxClean`,
            `mcxClean_action_on_zero_scratch`, `mcxClean_length_le`), reversible LUT XOR
            (`compileLutXor`), register swap (`compileSwapReg`), and local bijection compiler.
  - Part 2: Zero-garbage involutive `LMT00` oblivious catalytic-tape step compiler
            (`obliviousReadWindow`, `obliviousXorCatBit`, `compileObliviousInvolution`,
            `compileObliviousCatStep`, `compileLocalPortRotation`, `compileLMTPhi`,
            `compileObliviousInvolution_exact_action`,
            `compileObliviousInvolution_gate_count_poly`).
  - Part 3: Gate-level 4-case collision-free stall bijection (`compileStallStep`),
            `T_cut`-fold walk (`compileStallWalk`), Truncated Bennett Probe
            (`compileBennettProbe`), Pauli-X shift conjugation (`compileXorShift`),
            clean `O(k^2)` controlled modular increment (`compileControlledModInc`),
            Symmetric Shift-Counter Circuit (`compileShiftCounterCircuit`), and end-to-end
            `Syntax.RealizesCatalytic` + entangled EPR theorems
            (`compiled_rclp_evalCircuitMat_exact`, `compiled_rclp_realizesCatalytic`,
            `compiled_cl_poly_realizesCatalytic`, `compiled_hsg_derandomizes_cl_to_equ_cl`).
-/

import PvPCore.Syntax
import PvPCore.HeavyTailQCL

namespace PvPCore

open CommRingOps

/-! ### Part 1: Classical `{X, CNOT, Toffoli}` Circuit Semantics & Clean-Ancilla `mcxClean` -/

section ClassicalToffoliSemantics

/-- Boolean predicate selecting strictly classical reversible gates `{pauliX, cnot, toffoli}`. -/
def isClassicalToffoliGate {n : Nat} : GateCode n → Bool
  | .pauliX _ => true
  | .cnot _ _ _ => true
  | .toffoli _ _ _ _ _ _ => true
  | .hadamard _ => false
  | .pauliZ _ => false

/-- Proposition asserting every gate in `c : CircuitCode n` lies in `{pauliX, cnot, toffoli}`. -/
def isToffoliOnlyCircuit {n : Nat} (c : CircuitCode n) : Prop :=
  ∀ g ∈ c, isClassicalToffoliGate g = true

theorem isToffoliOnlyCircuit_nil {n : Nat} : isToffoliOnlyCircuit ([] : CircuitCode n) :=
  fun _ h => nomatch h

theorem isToffoliOnlyCircuit_cons {n : Nat} {g : GateCode n} {gs : CircuitCode n}
    (hg : isClassicalToffoliGate g = true) (hgs : isToffoliOnlyCircuit gs) :
    isToffoliOnlyCircuit (g :: gs) := by
  intro g' hmem; rcases List.mem_cons.mp hmem with rfl | htl
  · exact hg
  · exact hgs g' htl

theorem isToffoliOnlyCircuit_append {n : Nat} {c1 c2 : CircuitCode n}
    (h1 : isToffoliOnlyCircuit c1) (h2 : isToffoliOnlyCircuit c2) :
    isToffoliOnlyCircuit (c1 ++ c2) := by
  intro g hmem; rcases List.mem_append.mp hmem with hm1 | hm2
  · exact h1 g hm1
  · exact h2 g hm2

theorem isToffoliOnlyCircuit_reverse {n : Nat} {c : CircuitCode n}
    (hc : isToffoliOnlyCircuit c) : isToffoliOnlyCircuit c.reverse :=
  fun g hmem => hc g (List.mem_reverse.mp hmem)

theorem isToffoliOnlyCircuit_flatMap {α : Type} {n : Nat} {l : List α} {f : α → CircuitCode n}
    (hf : ∀ a ∈ l, isToffoliOnlyCircuit (f a)) :
    isToffoliOnlyCircuit (l.flatMap f) := by
  intro g hmem; obtain ⟨a, ha, hg⟩ := List.mem_flatMap.mp hmem; exact hf a ha g hg

theorem isToffoliOnlyCircuit_mapReg {k n : Nat} (r : QReg k n) {c : CircuitCode k}
    (hc : isToffoliOnlyCircuit c) : isToffoliOnlyCircuit (c.mapReg r) := by
  intro g hmem; obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hmem
  have h0 := hc g0 hg0; cases g0 <;> simp [GateCode.mapReg, isClassicalToffoliGate] at h0 ⊢

theorem isClassicalToffoliGate_not_hadamard {n : Nat} {g : GateCode n}
    (hg : isClassicalToffoliGate g = true) : g.isHadamard = false := by
  cases g <;> simp [isClassicalToffoliGate, GateCode.isHadamard] at hg ⊢

theorem hadamardCount_eq_zero_of_toffoliOnly {n : Nat} {c : CircuitCode n}
    (hc : isToffoliOnlyCircuit c) : hadamardCount c = 0 := by
  induction c with
  | nil => rfl
  | cons g gs ih =>
      simp [hadamardCount, isClassicalToffoliGate_not_hadamard (hc g List.mem_cons_self),
        ih (fun g' h => hc g' (List.mem_cons_of_mem g h))]

/-- Computational-basis bit-vector action of a single `{X, CNOT, Toffoli}` gate. -/
def toffoliGateAction {n : Nat} : GateCode n → (Fin n → Bool) → (Fin n → Bool)
  | .pauliX q, x => toggleWireBit x q
  | .cnot c t _, x => cnotBits c t x
  | .toffoli c1 c2 t _ _ _, x => toffoliBits c1 c2 t x
  | .hadamard _, x => x
  | .pauliZ _, x => x

/-- Sequential computational-basis action of a circuit (`g₀` acts first, matching `evalCircuitMat`). -/
def toffoliCircuitAction {n : Nat} : CircuitCode n → (Fin n → Bool) → (Fin n → Bool)
  | [], x => x
  | g :: gs, x => toffoliCircuitAction gs (toffoliGateAction g x)

theorem toffoliGateAction_involutive {n : Nat} (g : GateCode n) (x : Fin n → Bool) :
    toffoliGateAction g (toffoliGateAction g x) = x := by
  cases g with
  | pauliX q => exact toggleWireBit_involutive x q
  | cnot c t hne => exact cnotBits_involutive c t hne x
  | toffoli c1 c2 t _ h1t h2t => exact toffoliBits_involutive c1 c2 t h1t h2t x
  | hadamard _ => rfl
  | pauliZ _ => rfl

theorem toffoliCircuitAction_append {n : Nat} (c1 c2 : CircuitCode n) (x : Fin n → Bool) :
    toffoliCircuitAction (c1 ++ c2) x = toffoliCircuitAction c2 (toffoliCircuitAction c1 x) := by
  induction c1 generalizing x with
  | nil => rfl
  | cons g gs ih => simp only [List.cons_append, toffoliCircuitAction, ih]

theorem toffoliCircuitAction_reverse_left {n : Nat} (c : CircuitCode n) (x : Fin n → Bool) :
    toffoliCircuitAction c.reverse (toffoliCircuitAction c x) = x := by
  induction c generalizing x with
  | nil => rfl
  | cons g gs ih =>
      simp only [List.reverse_cons, toffoliCircuitAction_append, toffoliCircuitAction]
      rw [ih, toffoliGateAction_involutive]

theorem toffoliCircuitAction_reverse_right {n : Nat} (c : CircuitCode n) (x : Fin n → Bool) :
    toffoliCircuitAction c (toffoliCircuitAction c.reverse x) = x := by
  have h := toffoliCircuitAction_reverse_left c.reverse x
  rwa [List.reverse_reverse] at h

/-- Reverse-circuit clean-bijection inversion principle: if a circuit `c` maps every clean-encoded
    state `encode a` to `encode (f a)` for a bijection `(f, fInv)`, then `c.reverse` automatically
    maps every `encode b` to `encode (fInv b)` with zero scratch garbage. -/
theorem toffoliCircuitAction_reverse_of_clean_bijection {α : Type} {n : Nat}
    (c : CircuitCode n) (encode : α → (Fin n → Bool)) (f fInv : α → α)
    (hright : ∀ b, f (fInv b) = b)
    (hact : ∀ a, toffoliCircuitAction c (encode a) = encode (f a))
    (b : α) :
    toffoliCircuitAction c.reverse (encode b) = encode (fInv b) := by
  calc toffoliCircuitAction c.reverse (encode b)
      = toffoliCircuitAction c.reverse (encode (f (fInv b))) := by rw [hright]
    _ = toffoliCircuitAction c.reverse (toffoliCircuitAction c (encode (fInv b))) := by rw [hact]
    _ = encode (fInv b) := toffoliCircuitAction_reverse_left c (encode (fInv b))

/-- Exact `{0, 1}` single-gate matrix semantics for any gate in `{pauliX, cnot, toffoli}`. -/
theorem evalGateMat_of_toffoliGate {n : Nat} {g : GateCode n}
    (hg : isClassicalToffoliGate g = true) :
    evalGateMat g =
      intCastMat (involIntMat (fun idx => basisIndex (toffoliGateAction g (basisBits idx)))) := by
  have hh : g.isHadamard = false := isClassicalToffoliGate_not_hadamard hg
  have h1 : ∀ M : Mat (2 ^ n) (2 ^ n) DyadicQ, matScale (1 : DyadicQ) M = M :=
    fun _ => funext (fun _ => funext (fun _ => one_mul _))
  cases g with
  | pauliX q =>
      simp only [evalGateMat, hh, Bool.false_eq_true, ↓reduceIte, h1, gateIntMat, toffoliGateAction]
      rfl
  | cnot c t _ =>
      simp only [evalGateMat, hh, Bool.false_eq_true, ↓reduceIte, h1, gateIntMat, toffoliGateAction]
  | toffoli c1 c2 t _ _ _ =>
      simp only [evalGateMat, hh, Bool.false_eq_true, ↓reduceIte, h1, gateIntMat, toffoliGateAction]
  | hadamard _ => cases hg
  | pauliZ _ => cases hg

/-- **Exact Permutation Matrix Theorem (`evalCircuitMat_perm_of_basisAction`)**:
    Every `{pauliX, cnot, toffoli}` circuit `c : CircuitCode n` evaluates under
    `Syntax.evalCircuitMat` to the exact `{0, 1}` permutation matrix of `toffoliCircuitAction c`. -/
theorem evalCircuitMat_perm_of_basisAction {n : Nat} {c : CircuitCode n}
    (hc : isToffoliOnlyCircuit c) (y x : Fin (2 ^ n)) :
    evalCircuitMat c y x =
      if y = basisIndex (toffoliCircuitAction c (basisBits x)) then 1 else 0 := by
  induction c generalizing x with
  | nil => simp only [evalCircuitMat, toffoliCircuitAction, basisIndex_basisBits, matId]
  | cons g gs ih =>
      have hg : isClassicalToffoliGate g = true := hc g List.mem_cons_self
      have hgs : isToffoliOnlyCircuit gs := fun g' h => hc g' (List.mem_cons_of_mem g h)
      simp only [evalCircuitMat, evalGateMat_of_toffoliGate hg, matMul, intCastMat, involIntMat,
        toffoliCircuitAction]
      let nextIdx := basisIndex (toffoliGateAction g (basisBits x))
      rw [finSum_congr (g := fun l =>
          if l = nextIdx then evalCircuitMat gs y nextIdx else 0) (fun l => by
        by_cases hl : l = nextIdx
        · subst hl; dsimp only [nextIdx]; simp only [↓reduceIte, intCast_one, mul_one]
        · have hl' : l ≠ basisIndex (toffoliGateAction g (basisBits x)) := hl
          simp only [hl, hl', ↓reduceIte, intCast_zero, mul_zero])]
      rw [finSum_single nextIdx, ih hgs nextIdx]
      have harg : basisIndex (toffoliCircuitAction gs (basisBits nextIdx)) =
          basisIndex (toffoliCircuitAction gs (toffoliGateAction g (basisBits x))) := by
        dsimp only [nextIdx]; rw [basisBits_basisIndex]
      by_cases hy : y = basisIndex (toffoliCircuitAction gs (toffoliGateAction g (basisBits x)))
      · simp [harg, hy]
      · simp [harg, hy]

/-- **Exact Reverse-Circuit Inverse Permutation Theorem (`evalCircuitMat_reverse_inv`)**:
    For any `{pauliX, cnot, toffoli}` circuit `c`, `c.reverse` evaluates to the exact inverse
    permutation matrix of `c` and satisfies both `U† U = I` and `U U† = I`. -/
theorem evalCircuitMat_reverse_inv {n : Nat} {c : CircuitCode n}
    (hc : isToffoliOnlyCircuit c) :
    (∀ y x : Fin (2 ^ n),
      evalCircuitMat c.reverse y x =
        if x = basisIndex (toffoliCircuitAction c (basisBits y)) then 1 else 0) ∧
    matMul (evalCircuitMat c.reverse) (evalCircuitMat c) = matId (2 ^ n) ∧
    matMul (evalCircuitMat c) (evalCircuitMat c.reverse) = matId (2 ^ n) := by
  refine ⟨fun y x => ?_, ?_, ?_⟩
  · rw [evalCircuitMat_reverse_eq_transpose, transpose, evalCircuitMat_perm_of_basisAction hc x y]
  · rw [evalCircuitMat_reverse_eq_transpose]; exact (evalCircuitMat_orthogonal c).1
  · rw [evalCircuitMat_reverse_eq_transpose]; exact (evalCircuitMat_orthogonal c).2

/-- Action of `(evalCircuitMat c ⊗ I_{Rdim})` on an arbitrary entangled amplitude tensor
    `psi : Fin (2 ^ n) × Fin Rdim → DyadicQ`. -/
def applyCircuitTensor {n Rdim : Nat} (c : CircuitCode n)
    (psi : Fin (2 ^ n) × Fin Rdim → DyadicQ) : Fin (2 ^ n) × Fin Rdim → DyadicQ :=
  fun (y, r) => finSum (fun x : Fin (2 ^ n) => evalCircuitMat c y x * psi (x, r))

/-- For any `{X, CNOT, Toffoli}` circuit `c`, `(evalCircuitMat c ⊗ I_{Rdim})` equals
    `HeavyTailQCL.applyBijectionTensor` along `toffoliCircuitAction c.reverse`. -/
theorem applyCircuitTensor_eq_applyBijectionTensor {n Rdim : Nat} {c : CircuitCode n}
    (hc : isToffoliOnlyCircuit c) (psi : Fin (2 ^ n) × Fin Rdim → DyadicQ) :
    applyCircuitTensor c psi =
      applyBijectionTensor (fun y => basisIndex (toffoliCircuitAction c.reverse (basisBits y))) psi := by
  funext ⟨y, r⟩
  simp only [applyCircuitTensor, applyBijectionTensor]
  let x0 : Fin (2 ^ n) := basisIndex (toffoliCircuitAction c.reverse (basisBits y))
  have hiff : ∀ x : Fin (2 ^ n),
      y = basisIndex (toffoliCircuitAction c (basisBits x)) ↔ x = x0 := by
    intro x; constructor
    · intro hy
      have hb := congrArg basisBits hy; rw [basisBits_basisIndex] at hb
      have hrev := congrArg (toffoliCircuitAction c.reverse) hb
      rw [toffoliCircuitAction_reverse_left] at hrev
      calc x = basisIndex (basisBits x) := (basisIndex_basisBits x).symm
        _ = x0 := congrArg basisIndex hrev.symm
    · intro hx; subst hx; dsimp only [x0]
      rw [basisBits_basisIndex, toffoliCircuitAction_reverse_right, basisIndex_basisBits]
  rw [finSum_congr (g := fun x : Fin (2 ^ n) => if x = x0 then psi (x0, r) else 0) (fun x => by
    rw [evalCircuitMat_perm_of_basisAction hc y x]
    by_cases hx : x = x0
    · have hy := (hiff x).mpr hx; subst hx; simp [hy, one_mul]
    · have hy : y ≠ basisIndex (toffoliCircuitAction c (basisBits x)) := fun h => hx ((hiff x).mp h)
      simp [hx, hy, zero_mul])]
  exact finSum_single x0 (psi (x0, r))

/-- Single-qubit Boolean XOR target matrix `X^{b} ∈ Mat 2 2 DyadicQ`. -/
def boolXorMat (b : Bool) : Mat (2 ^ 1) (2 ^ 1) DyadicQ :=
  if b then evalGateMat (.pauliX (0 : Fin 1)) else matId (2 ^ 1)

theorem boolXorMat_entry (b : Bool) (y x : Fin (2 ^ 1)) :
    boolXorMat b y x =
      if y = basisIndex (fun _ : Fin 1 => xor (basisBits x 0) b) then 1 else 0 := by
  cases b with
  | false =>
      have harg : basisIndex (fun _ : Fin 1 => xor (basisBits x 0) false) = x := by
        have hf : (fun _ : Fin 1 => xor (basisBits x 0) false) = basisBits x :=
          funext (fun i => by have hi : i = 0 := Fin.ext (by omega); simp [hi])
        rw [hf, basisIndex_basisBits]
      simp only [boolXorMat, Bool.false_eq_true, ↓reduceIte, matId, harg]
  | true =>
      have harg : basisIndex (toggleWireBit (basisBits x) 0) =
          basisIndex (fun _ : Fin 1 => xor (basisBits x 0) true) := by
        apply congrArg basisIndex; funext i
        have hi : i = 0 := Fin.ext (by omega); subst hi; simp [toggleWireBit]
      have hgate := evalGateMat_of_toffoliGate (g := .pauliX (0 : Fin 1)) rfl
      simp only [boolXorMat, ↓reduceIte, hgate, intCastMat, involIntMat, toffoliGateAction, harg]
      by_cases hy : y = basisIndex (fun _ : Fin 1 => !(basisBits x 0))
      · simp [hy, intCast_one]
      · simp [hy, intCast_zero]

/-! #### Smart Elementary Gate Constructors, Iteration, & `flatMap` Dispatch -/

def mkCnot {n : Nat} (c t : Fin n) : CircuitCode n :=
  if h : c ≠ t then [.cnot c t h] else []

def mkToffoli {n : Nat} (c1 c2 t : Fin n) : CircuitCode n :=
  if h : c1 ≠ c2 ∧ c1 ≠ t ∧ c2 ≠ t then [.toffoli c1 c2 t h.1 h.2.1 h.2.2] else []

theorem mkCnot_toffoliOnly {n : Nat} (c t : Fin n) : isToffoliOnlyCircuit (mkCnot c t) := by
  unfold mkCnot; split
  · exact isToffoliOnlyCircuit_cons rfl isToffoliOnlyCircuit_nil
  · exact isToffoliOnlyCircuit_nil

theorem mkToffoli_toffoliOnly {n : Nat} (c1 c2 t : Fin n) :
    isToffoliOnlyCircuit (mkToffoli c1 c2 t) := by
  unfold mkToffoli; split
  · exact isToffoliOnlyCircuit_cons rfl isToffoliOnlyCircuit_nil
  · exact isToffoliOnlyCircuit_nil

theorem mkCnot_length_le {n : Nat} (c t : Fin n) : (mkCnot c t).length ≤ 1 := by
  unfold mkCnot; split <;> simp

theorem mkToffoli_length_le {n : Nat} (c1 c2 t : Fin n) : (mkToffoli c1 c2 t).length ≤ 1 := by
  unfold mkToffoli; split <;> simp

theorem mkCnot_action {n : Nat} {c t : Fin n} (hne : c ≠ t) (x : Fin n → Bool) :
    toffoliCircuitAction (mkCnot c t) x = cnotBits c t x := by
  simp [mkCnot, hne, toffoliCircuitAction, toffoliGateAction]

theorem mkToffoli_action {n : Nat} {c1 c2 t : Fin n}
    (h12 : c1 ≠ c2) (h1t : c1 ≠ t) (h2t : c2 ≠ t) (x : Fin n → Bool) :
    toffoliCircuitAction (mkToffoli c1 c2 t) x = toffoliBits c1 c2 t x := by
  have h : c1 ≠ c2 ∧ c1 ≠ t ∧ c2 ≠ t := ⟨h12, h1t, h2t⟩
  simp [mkToffoli, h, toffoliCircuitAction, toffoliGateAction]

/-- Repeat a circuit `k` times sequentially (`c ++ c ++ ... ++ c`). -/
def repeatCircuit {n : Nat} : Nat → CircuitCode n → CircuitCode n
  | 0, _ => []
  | k + 1, c => c ++ repeatCircuit k c

theorem repeatCircuit_toffoliOnly {n : Nat} (k : Nat) {c : CircuitCode n}
    (hc : isToffoliOnlyCircuit c) : isToffoliOnlyCircuit (repeatCircuit k c) := by
  induction k with
  | zero => exact isToffoliOnlyCircuit_nil
  | succ k ih => exact isToffoliOnlyCircuit_append hc ih

theorem repeatCircuit_length {n : Nat} (k : Nat) (c : CircuitCode n) :
    (repeatCircuit k c).length = k * c.length := by
  induction k with
  | zero => simp [repeatCircuit]
  | succ k ih => simp only [repeatCircuit, List.length_append, ih, Nat.succ_mul]; omega

theorem repeatCircuit_action {n : Nat} (k : Nat) (c : CircuitCode n) (x : Fin n → Bool) :
    toffoliCircuitAction (repeatCircuit k c) x = htIter (toffoliCircuitAction c) k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp only [repeatCircuit, toffoliCircuitAction_append, ih, htIter_succ_inside]

theorem flatMap_length_le {α β : Type} (l : List α) (f : α → List β) (B : Nat)
    (hB : ∀ a ∈ l, (f a).length ≤ B) :
    (l.flatMap f).length ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a tl ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have ha := hB a List.mem_cons_self
      have htl := ih (fun a' h => hB a' (List.mem_cons_of_mem a h))
      omega

/-- Master dispatch theorem for `List.flatMap` reversible lookup sweeps. -/
theorem flatMap_dispatch_action {α : Type} [DecidableEq α] {n : Nat}
    (L : List α) (hnd : L.Nodup)
    (body : α → CircuitCode n)
    (Inv : (Fin n → Bool) → Prop)
    (key : (Fin n → Bool) → α)
    (update : α → (Fin n → Bool) → (Fin n → Bool))
    (hmatch : ∀ a ∈ L, ∀ x, Inv x → key x = a →
      toffoliCircuitAction (body a) x = update a x ∧ Inv (update a x) ∧ key (update a x) = a)
    (hmiss : ∀ a ∈ L, ∀ x, Inv x → key x ≠ a → toffoliCircuitAction (body a) x = x)
    (x : Fin n → Bool) (hInv : Inv x) :
    toffoliCircuitAction (L.flatMap body) x =
      if key x ∈ L then update (key x) x else x := by
  induction L generalizing x with
  | nil => simp [toffoliCircuitAction]
  | cons a tl ih =>
      have hnd_cons := List.nodup_cons.mp hnd
      simp only [List.flatMap_cons, toffoliCircuitAction_append]
      by_cases hka : key x = a
      · obtain ⟨hact, hInv', hkey'⟩ := hmatch a List.mem_cons_self x hInv hka
        rw [hact]
        have hih := ih hnd_cons.2
          (fun b hb => hmatch b (List.mem_cons_of_mem a hb))
          (fun b hb => hmiss b (List.mem_cons_of_mem a hb))
          (update a x) hInv'
        rw [hih, hkey']
        simp only [hnd_cons.1, ↓reduceIte, hka, List.mem_cons_self]
      · rw [hmiss a List.mem_cons_self x hInv hka]
        have hih := ih hnd_cons.2
          (fun b hb => hmatch b (List.mem_cons_of_mem a hb))
          (fun b hb => hmiss b (List.mem_cons_of_mem a hb))
          x hInv
        rw [hih]
        have hmem_iff : (key x ∈ a :: tl) ↔ (key x ∈ tl) := by simp [List.mem_cons, hka]
        by_cases ht : key x ∈ tl
        · simp [hmem_iff.mpr ht, ht]
        · simp [show ¬ (key x ∈ a :: tl) from fun h => ht (hmem_iff.mp h), ht]

/-! #### Barenco Clean-Ancilla Multi-Controlled NOT (`mcxClean`) -/

/-- Constructive single-wire `QReg 1 n` wrapper. -/
def qreg1 {n : Nat} (w : Fin n) : QReg 1 n :=
  ⟨fun _ => w, fun i j _ => Fin.ext (by omega)⟩

/-- Positive-controlled Barenco V-chain MCX flipping `target` iff all wires in `ctrls` are `true`,
    using `ctrls.length - 2` clean `|0⟩` wires from `scratch` and uncomputing every scratch wire
    back to `false`. -/
def mcxPosWires {n : Nat} : List (Fin n) → List (Fin n) → Fin n → CircuitCode n
  | [], _, t => [.pauliX t]
  | [c0], _, t => mkCnot c0 t
  | [c0, c1], _, t => mkToffoli c0 c1 t
  | c0 :: c1 :: c2 :: rest, s0 :: srest, t =>
      mkToffoli c0 c1 s0 ++ mcxPosWires (s0 :: c2 :: rest) srest t ++ mkToffoli c0 c1 s0
  | _ :: _ :: _ :: _, [], _ => []

theorem mcxPosWires_toffoliOnly {n : Nat} :
    ∀ (cs sc : List (Fin n)) (t : Fin n), isToffoliOnlyCircuit (mcxPosWires cs sc t)
  | [], _, t => by unfold mcxPosWires; exact isToffoliOnlyCircuit_cons rfl isToffoliOnlyCircuit_nil
  | [c0], _, t => by unfold mcxPosWires; exact mkCnot_toffoliOnly c0 t
  | [c0, c1], _, t => by unfold mcxPosWires; exact mkToffoli_toffoliOnly c0 c1 t
  | _ :: _ :: _ :: _, [], _ => by unfold mcxPosWires; exact isToffoliOnlyCircuit_nil
  | c0 :: c1 :: c2 :: rest, s0 :: srest, t => by
      unfold mcxPosWires
      exact isToffoliOnlyCircuit_append
        (isToffoliOnlyCircuit_append (mkToffoli_toffoliOnly c0 c1 s0)
          (mcxPosWires_toffoliOnly (s0 :: c2 :: rest) srest t))
        (mkToffoli_toffoliOnly c0 c1 s0)

theorem mcxPosWires_length_le {n : Nat} :
    ∀ (cs sc : List (Fin n)) (t : Fin n), (mcxPosWires cs sc t).length ≤ 2 * cs.length + 1
  | [], _, _ => by simp [mcxPosWires]
  | [c0], _, t => by have h := mkCnot_length_le c0 t; simp only [mcxPosWires, List.length_singleton]; omega
  | [c0, c1], _, t => by have h := mkToffoli_length_le c0 c1 t; simp only [mcxPosWires, List.length_cons, List.length_nil]; omega
  | _ :: _ :: _ :: _, [], _ => by simp [mcxPosWires]
  | c0 :: c1 :: c2 :: rest, s0 :: srest, t => by
      simp only [mcxPosWires, List.length_append]
      have h1 := mkToffoli_length_le c0 c1 s0
      have ih := mcxPosWires_length_le (s0 :: c2 :: rest) srest t
      simp only [List.length_cons] at ih ⊢; omega

/-- Tighter linear bound for `mcxPosWires`: `≤ 2 * k - 3` for `k ≥ 2`, `1` for `k ≤ 2`. -/
theorem mcxPosWires_length_tight {n : Nat} :
    ∀ (cs sc : List (Fin n)) (t : Fin n),
      (mcxPosWires cs sc t).length ≤ if cs.length ≤ 2 then 1 else 2 * cs.length - 3
  | [], _, _ => by simp [mcxPosWires]
  | [c0], _, t => by simpa [mcxPosWires] using mkCnot_length_le c0 t
  | [c0, c1], _, t => by simpa [mcxPosWires] using mkToffoli_length_le c0 c1 t
  | _ :: _ :: _ :: _, [], _ => by simp [mcxPosWires]
  | c0 :: c1 :: c2 :: rest, s0 :: srest, t => by
      simp only [mcxPosWires, List.length_append]
      have h1 := mkToffoli_length_le c0 c1 s0
      have ih := mcxPosWires_length_tight (s0 :: c2 :: rest) srest t
      simp only [List.length_cons] at ih ⊢
      have hgt : ¬ (rest.length + 1 + 1 + 1 ≤ 2) := by omega
      simp only [hgt, ↓reduceIte]
      split at ih <;> omega

/-- Exact basis-bit semantics of `mcxPosWires` on clean `|0⟩` scratch wires (zero garbage). -/
theorem mcxPosWires_action_on_zero_scratch {n : Nat} :
    ∀ (cs sc : List (Fin n)) (t : Fin n) (x : Fin n → Bool),
      cs.length ≤ sc.length + 2 →
      (cs ++ sc ++ [t]).Nodup →
      (∀ s ∈ sc, x s = false) →
      toffoliCircuitAction (mcxPosWires cs sc t) x =
        if cs.all x then toggleWireBit x t else x
  | [], _, t, x, _, _, _ => by simp [mcxPosWires, toffoliCircuitAction, toffoliGateAction]
  | [c0], sc, t, x, _, hnd, _ => by
      have hct : c0 ≠ t := by
        have h1 := List.nodup_cons.mp (by simpa using hnd : (c0 :: (sc ++ [t])).Nodup)
        intro heq; subst heq; exact h1.1 (List.mem_append_right sc List.mem_cons_self)
      simp only [mcxPosWires, mkCnot_action hct, cnotBits, List.all_cons, List.all_nil, Bool.and_true]
  | [c0, c1], sc, t, x, _, hnd, _ => by
      have hnd1 := List.nodup_cons.mp (by simpa using hnd : (c0 :: c1 :: (sc ++ [t])).Nodup)
      have hnd2 := List.nodup_cons.mp hnd1.2
      have h01 : c0 ≠ c1 := fun h => hnd1.1 (by simp [h])
      have h0t : c0 ≠ t := fun h => hnd1.1 (by simp [h])
      have h1t : c1 ≠ t := fun h => hnd2.1 (by simp [h])
      simp only [mcxPosWires, mkToffoli_action h01 h0t h1t, toffoliBits,
        List.all_cons, List.all_nil, Bool.and_true]
  | c0 :: c1 :: c2 :: rest, [], _, _, hlen, _, _ => by simp at hlen
  | c0 :: c1 :: c2 :: rest, s0 :: srest, t, x, hlen, hnd, hzero => by
      have hnd_all : (c0 :: c1 :: (c2 :: rest ++ s0 :: srest ++ [t])).Nodup := by
        simpa [List.cons_append, List.append_assoc] using hnd
      have hnd0 := List.nodup_cons.mp hnd_all
      have hnd1 := List.nodup_cons.mp hnd0.2
      have h01 : c0 ≠ c1 := fun h => hnd0.1 (by simp [h])
      have h0s : c0 ≠ s0 := fun h => hnd0.1 (by simp [h])
      have h1s : c1 ≠ s0 := fun h => hnd1.1 (by simp [h])
      have h0t : c0 ≠ t := fun h => hnd0.1 (by simp [h])
      have h1t : c1 ≠ t := fun h => hnd1.1 (by simp [h])
      have hnd_tail : (c2 :: rest ++ s0 :: (srest ++ [t])).Nodup := by
        simpa [List.append_assoc] using hnd1.2
      have hnd_sub : ((s0 :: c2 :: rest) ++ srest ++ [t]).Nodup := by
        have hmid := List.nodup_append.mp hnd_tail
        have hs0_cons := List.nodup_cons.mp hmid.2.1
        rw [show ((s0 :: c2 :: rest) ++ srest ++ [t]) = s0 :: ((c2 :: rest) ++ (srest ++ [t])) by
          simp [List.append_assoc], List.nodup_cons]
        refine ⟨fun hmem => ?_, List.nodup_append.mpr ⟨hmid.1, hs0_cons.2,
          fun a ha b hb => hmid.2.2 a ha b (List.mem_cons_of_mem s0 hb)⟩⟩
        rcases List.mem_append.mp hmem with hmL | hmR
        · exact hmid.2.2 s0 hmL s0 List.mem_cons_self rfl
        · exact hs0_cons.1 hmR
      have hs0_c := List.nodup_cons.mp (by
        simpa [List.cons_append, List.append_assoc] using hnd_sub :
          (s0 :: ((c2 :: rest) ++ srest ++ [t])).Nodup)
      have hs0_zero : x s0 = false := hzero s0 List.mem_cons_self
      have hs0_ne_t : s0 ≠ t := fun heq => hs0_c.1 (heq ▸ by simp)
      let x1 := toffoliBits c0 c1 s0 x
      have hx1_s0 : x1 s0 = (x c0 && x c1) := by
        unfold x1 toffoliBits; cases (x c0 && x c1) <;> simp [toggleWireBit, hs0_zero]
      have hx1_ne : ∀ w, w ≠ s0 → x1 w = x w := by
        intro w hw; unfold x1 toffoliBits; cases (x c0 && x c1) <;> simp [toggleWireBit, hw]
      have hx1_zero : ∀ s ∈ srest, x1 s = false := fun s hs => by
        have hne : s ≠ s0 := fun heq => hs0_c.1 (heq ▸ by simp [hs])
        rw [hx1_ne s hne]; exact hzero s (List.mem_cons_of_mem s0 hs)
      have hlen' : (s0 :: c2 :: rest).length ≤ srest.length + 2 := by
        simp only [List.length_cons] at hlen ⊢; omega
      have hih := mcxPosWires_action_on_zero_scratch (s0 :: c2 :: rest) srest t x1 hlen' hnd_sub hx1_zero
      have hall_rest : (c2 :: rest).all x1 = (c2 :: rest).all x := by
        have hs0_not_rest : s0 ∉ (c2 :: rest) := fun hmem =>
          hs0_c.1 (List.mem_append_left [t] (List.mem_append_left srest hmem))
        have hcongr : ∀ {l : List (Fin n)}, s0 ∉ l → l.all x1 = l.all x := by
          intro l hl
          induction l with
          | nil => rfl
          | cons a al ihl =>
              simp only [List.all_cons, hx1_ne a (fun h => hl (by simp [h])),
                ihl (fun h => hl (List.mem_cons_of_mem a h))]
        exact hcongr hs0_not_rest
      have hall_eq : (s0 :: c2 :: rest).all x1 = (c0 :: c1 :: c2 :: rest).all x := by
        simp only [List.all_cons, hx1_s0, hall_rest, Bool.and_assoc]
      simp only [mcxPosWires, toffoliCircuitAction_append, mkToffoli_action h01 h0s h1s]
      change toffoliBits c0 c1 s0 (toffoliCircuitAction (mcxPosWires (s0 :: c2 :: rest) srest t) x1) = _
      rw [hih, hall_eq]
      funext w
      cases hall : (c0 :: c1 :: c2 :: rest).all x with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact congrFun (toffoliBits_involutive c0 c1 s0 h0s h1s x) w
      | true =>
          simp only [↓reduceIte]
          have h01_true : (x c0 && x c1) = true := by
            simp only [List.all_cons, Bool.and_eq_true] at hall
            exact Bool.and_eq_true_iff.mpr ⟨hall.1, hall.2.1⟩
          have htog_c0 : toggleWireBit x1 t c0 = x c0 := by
            simp only [toggleWireBit, h0t, ↓reduceIte, hx1_ne c0 h0s]
          have htog_c1 : toggleWireBit x1 t c1 = x c1 := by
            simp only [toggleWireBit, h1t, ↓reduceIte, hx1_ne c1 h1s]
          simp only [toffoliBits, htog_c0, htog_c1, h01_true, ↓reduceIte]
          by_cases hws : w = s0
          · subst hws
            simp only [toggleWireBit, hs0_ne_t, ↓reduceIte, hx1_s0, h01_true, Bool.not_true, hs0_zero]
          · simp only [toggleWireBit, hws, ↓reduceIte]
            by_cases hwt : w = t
            · subst hwt; simp [hx1_ne w hws]
            · simp [hwt, hx1_ne w hws]

/-- Polarity-inversion mask: applies `.pauliX` to every active-low (`b = false`) control wire. -/
def polarityMaskWires {n : Nat} : List (Fin n × Bool) → CircuitCode n
  | [] => []
  | (w, b) :: rest => if b then polarityMaskWires rest else .pauliX w :: polarityMaskWires rest

theorem polarityMaskWires_toffoliOnly {n : Nat} :
    ∀ ctrls : List (Fin n × Bool), isToffoliOnlyCircuit (polarityMaskWires ctrls)
  | [] => isToffoliOnlyCircuit_nil
  | (_, true) :: rest => polarityMaskWires_toffoliOnly rest
  | (_, false) :: rest => isToffoliOnlyCircuit_cons rfl (polarityMaskWires_toffoliOnly rest)

theorem polarityMaskWires_length_le {n : Nat} :
    ∀ ctrls : List (Fin n × Bool), (polarityMaskWires ctrls).length ≤ ctrls.length
  | [] => Nat.le_refl 0
  | (_, true) :: rest => Nat.le_trans (polarityMaskWires_length_le rest) (Nat.le_succ _)
  | (_, false) :: rest => Nat.succ_le_succ (polarityMaskWires_length_le rest)

private theorem mem_polarityMaskWires {n : Nat} :
    ∀ (ctrls : List (Fin n × Bool)) (g : GateCode n),
      g ∈ polarityMaskWires ctrls → ∃ q, g = .pauliX q ∧ q ∈ ctrls.map Prod.fst
  | [], _, h => nomatch h
  | (w, true) :: rest, g, h => by
      obtain ⟨q, rfl, hq⟩ := mem_polarityMaskWires rest g h
      exact ⟨q, rfl, List.mem_cons_of_mem w hq⟩
  | (w, false) :: rest, g, h => by
      simp only [polarityMaskWires, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at h
      rcases h with rfl | htl
      · exact ⟨w, rfl, List.mem_cons_self⟩
      · obtain ⟨q, rfl, hq⟩ := mem_polarityMaskWires rest g htl
        exact ⟨q, rfl, List.mem_cons_of_mem w hq⟩

private theorem nodup_map_fst_unique {α β : Type} :
    ∀ {l : List (α × β)}, (l.map Prod.fst).Nodup →
      ∀ (a : α) (b1 b2 : β), (a, b1) ∈ l → (a, b2) ∈ l → b1 = b2
  | [], _, _, _, _, h, _ => nomatch h
  | p :: tl, hnd, a, b1, b2, h1, h2 => by
      have hnc := List.nodup_cons.mp hnd
      rcases List.mem_cons.mp h1 with h1e | h1t <;>
      rcases List.mem_cons.mp h2 with h2e | h2t
      · exact (Prod.mk.inj (h1e.trans h2e.symm)).2
      · exfalso; have ha : a = p.1 := (Prod.mk.inj h1e).1
        exact hnc.1 (ha ▸ List.mem_map.mpr ⟨(a, b2), h2t, rfl⟩)
      · exfalso; have ha : a = p.1 := (Prod.mk.inj h2e).1
        exact hnc.1 (ha ▸ List.mem_map.mpr ⟨(a, b1), h1t, rfl⟩)
      · exact nodup_map_fst_unique hnc.2 a b1 b2 h1t h2t

private def memFinBool {m : Nat} (a : Fin m) : List (Fin m) → Bool
  | [] => false
  | x :: xs => if a = x then true else memFinBool a xs

private theorem memFinBool_eq_true_iff {m : Nat} (a : Fin m) :
    ∀ (L : List (Fin m)), memFinBool a L = true ↔ a ∈ L
  | [] => by simp [memFinBool]
  | x :: xs => by
      simp only [memFinBool, List.mem_cons]
      by_cases hax : a = x
      · simp [hax]
      · simp only [hax, ↓reduceIte, false_or, memFinBool_eq_true_iff a xs]

private theorem memFinBool_eq_false_of_not_mem {m : Nat} {a : Fin m} {L : List (Fin m)}
    (h : a ∉ L) : memFinBool a L = false :=
  Bool.eq_false_iff.mpr (fun ht => h ((memFinBool_eq_true_iff a L).mp ht))

private theorem memFinBool_finRange {m : Nat} (a : Fin m) :
    memFinBool a (List.finRange m) = true :=
  (memFinBool_eq_true_iff a (List.finRange m)).mpr (List.mem_finRange a)

private def hasNegCtrlBool {n : Nat} (u : Fin n) : List (Fin n × Bool) → Bool
  | [] => false
  | (w, b) :: xs => if u = w then !b || hasNegCtrlBool u xs else hasNegCtrlBool u xs

private theorem hasNegCtrlBool_eq_true_iff {n : Nat} (u : Fin n) :
    ∀ (L : List (Fin n × Bool)), hasNegCtrlBool u L = true ↔ (u, false) ∈ L
  | [] => by simp [hasNegCtrlBool]
  | (w, b) :: xs => by
      simp only [hasNegCtrlBool, List.mem_cons]
      by_cases huw : u = w
      · subst huw
        simp only [↓reduceIte, Bool.or_eq_true, Bool.not_eq_true', hasNegCtrlBool_eq_true_iff u xs]
        constructor
        · rintro (rfl | htl)
          · exact Or.inl rfl
          · exact Or.inr htl
        · rintro (heq | htl)
          · exact Or.inl (Prod.mk.inj heq).2.symm
          · exact Or.inr htl
      · simp only [huw, ↓reduceIte, hasNegCtrlBool_eq_true_iff u xs]
        exact ⟨Or.inr, fun h => h.elim (fun heq => absurd (Prod.mk.inj heq).1 huw) id⟩

private theorem hasNegCtrlBool_eq_false_of_not_mem {n : Nat} {u : Fin n}
    {L : List (Fin n × Bool)} (h : (u, false) ∉ L) : hasNegCtrlBool u L = false :=
  Bool.eq_false_iff.mpr (fun ht => h ((hasNegCtrlBool_eq_true_iff u L).mp ht))

theorem polarityMaskWires_action {n : Nat} :
    ∀ (ctrls : List (Fin n × Bool)),
      (ctrls.map Prod.fst).Nodup →
      ∀ (x : Fin n → Bool) (u : Fin n),
        toffoliCircuitAction (polarityMaskWires ctrls) x u =
          if hasNegCtrlBool u ctrls then !(x u) else x u
  | [], _, x, u => by simp [polarityMaskWires, toffoliCircuitAction, hasNegCtrlBool]
  | (w, true) :: rest, hnd, x, u => by
      have hnd_c := List.nodup_cons.mp hnd
      simp only [polarityMaskWires, ↓reduceIte, hasNegCtrlBool, Bool.not_true, Bool.false_or]
      by_cases huw : u = w
      · subst huw; simp only [↓reduceIte]; exact polarityMaskWires_action rest hnd_c.2 x u
      · simp only [huw, ↓reduceIte]; exact polarityMaskWires_action rest hnd_c.2 x u
  | (w, false) :: rest, hnd, x, u => by
      have hnd_c := List.nodup_cons.mp hnd
      simp only [polarityMaskWires, Bool.false_eq_true, ↓reduceIte, toffoliCircuitAction,
        toffoliGateAction, hasNegCtrlBool, Bool.not_false, Bool.true_or]
      rw [polarityMaskWires_action rest hnd_c.2 (toggleWireBit x w) u]
      by_cases huw : u = w
      · subst huw
        have hnotmem : ¬ ((u, false) ∈ rest) := fun hm =>
          hnd_c.1 (List.mem_map.mpr ⟨(u, false), hm, rfl⟩)
        rw [hasNegCtrlBool_eq_false_of_not_mem hnotmem]
        simp [toggleWireBit]
      · simp only [toggleWireBit, huw, ↓reduceIte]

/-- Wire-level Barenco clean-ancilla Multi-Controlled NOT (`mcxCleanWires`). -/
def mcxCleanWires {n : Nat} (ctrls : List (Fin n × Bool)) (scratch : List (Fin n)) (target : Fin n) :
    CircuitCode n :=
  let mask := polarityMaskWires ctrls
  mask ++ mcxPosWires (ctrls.map Prod.fst) scratch target ++ mask.reverse

theorem mcxCleanWires_toffoliOnly {n : Nat}
    (ctrls : List (Fin n × Bool)) (scratch : List (Fin n)) (target : Fin n) :
    isToffoliOnlyCircuit (mcxCleanWires ctrls scratch target) :=
  isToffoliOnlyCircuit_append
    (isToffoliOnlyCircuit_append (polarityMaskWires_toffoliOnly ctrls)
      (mcxPosWires_toffoliOnly (ctrls.map Prod.fst) scratch target))
    (isToffoliOnlyCircuit_reverse (polarityMaskWires_toffoliOnly ctrls))

theorem mcxCleanWires_length_le_4k1 {n : Nat}
    (ctrls : List (Fin n × Bool)) (scratch : List (Fin n)) (target : Fin n) :
    (mcxCleanWires ctrls scratch target).length ≤ 4 * ctrls.length + 1 := by
  simp only [mcxCleanWires, List.length_append, List.length_reverse]
  have hm := polarityMaskWires_length_le ctrls
  have hp := mcxPosWires_length_le (ctrls.map Prod.fst) scratch target
  rw [List.length_map] at hp; omega

/-- Boolean match predicate checking whether basis vector `x` matches every `(w, b) ∈ ctrls`. -/
def ctrlsMatchWires {n : Nat} (ctrls : List (Fin n × Bool)) (x : Fin n → Bool) : Bool :=
  ctrls.all (fun wb => x wb.1 == wb.2)

theorem mcxCleanWires_action_on_zero_scratch {n : Nat}
    (ctrls : List (Fin n × Bool)) (scratch : List (Fin n)) (target : Fin n)
    (x : Fin n → Bool)
    (hlen : ctrls.length ≤ scratch.length + 2)
    (hnd : (ctrls.map Prod.fst ++ scratch ++ [target]).Nodup)
    (hzero : ∀ s ∈ scratch, x s = false) :
    toffoliCircuitAction (mcxCleanWires ctrls scratch target) x =
      if ctrlsMatchWires ctrls x then toggleWireBit x target else x := by
  have hnd_split := List.nodup_append.mp (by simpa [List.append_assoc] using hnd :
    (ctrls.map Prod.fst ++ (scratch ++ [target])).Nodup)
  have hnd_cs : (ctrls.map Prod.fst).Nodup := hnd_split.1
  have hdisj : ∀ w ∈ ctrls.map Prod.fst, ∀ v ∈ scratch ++ [target], w ≠ v := hnd_split.2.2
  let mask := polarityMaskWires ctrls
  let x1 := toffoliCircuitAction mask x
  have hx1_outside : ∀ v ∈ scratch ++ [target], x1 v = x v := fun v hv => by
    dsimp only [x1, mask]; rw [polarityMaskWires_action ctrls hnd_cs x v]
    have hnot : ¬ ((v, false) ∈ ctrls) := fun hm =>
      hdisj v (List.mem_map.mpr ⟨(v, false), hm, rfl⟩) v hv rfl
    rw [hasNegCtrlBool_eq_false_of_not_mem hnot]; rfl
  have hx1_zero : ∀ s ∈ scratch, x1 s = false := fun s hs => by
    rw [hx1_outside s (List.mem_append_left [target] hs)]; exact hzero s hs
  have hall_eq : (ctrls.map Prod.fst).all x1 = ctrlsMatchWires ctrls x := by
    unfold ctrlsMatchWires
    have huniq := nodup_map_fst_unique hnd_cs
    have haux : ∀ {l : List (Fin n × Bool)},
        (∀ p ∈ l, p ∈ ctrls) →
        (l.map Prod.fst).all x1 = l.all (fun wb => x wb.1 == wb.2) := by
      intro l hsub
      induction l with
      | nil => rfl
      | cons wb tl ihl =>
          rcases wb with ⟨w, b⟩
          simp only [List.map_cons, List.all_cons]
          have hmem : (w, b) ∈ ctrls := hsub (w, b) List.mem_cons_self
          have hw_eq : x1 w = (x w == b) := by
            dsimp only [x1, mask]; rw [polarityMaskWires_action ctrls hnd_cs x w]
            cases b with
            | false =>
                rw [(hasNegCtrlBool_eq_true_iff w ctrls).mpr hmem]
                simp only [↓reduceIte]; cases x w <;> rfl
            | true =>
                have hnotf : ¬ ((w, false) ∈ ctrls) := fun hf => by
                  have := huniq w true false hmem hf; cases this
                rw [hasNegCtrlBool_eq_false_of_not_mem hnotf]
                simp only [Bool.false_eq_true, ↓reduceIte]; cases x w <;> rfl
          rw [hw_eq, ihl (fun p hp => hsub p (List.mem_cons_of_mem _ hp))]
    exact haux (fun _ h => h)
  have hlen' : (ctrls.map Prod.fst).length ≤ scratch.length + 2 := by rw [List.length_map]; exact hlen
  simp only [mcxCleanWires, toffoliCircuitAction_append]
  change toffoliCircuitAction mask.reverse
    (toffoliCircuitAction (mcxPosWires (ctrls.map Prod.fst) scratch target) x1) = _
  rw [mcxPosWires_action_on_zero_scratch (ctrls.map Prod.fst) scratch target x1 hlen' hnd hx1_zero,
    hall_eq]
  cases ctrlsMatchWires ctrls x with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact toffoliCircuitAction_reverse_left mask x
  | true =>
      simp only [↓reduceIte]
      have hcomm : ∀ (m : CircuitCode n) (z : Fin n → Bool),
          (∀ g ∈ m, ∃ q, g = .pauliX q ∧ q ≠ target) →
          toffoliCircuitAction m (toggleWireBit z target) =
            toggleWireBit (toffoliCircuitAction m z) target := by
        intro m; induction m with
        | nil => intro _ _; rfl
        | cons g gs ihm =>
            intro z hpx
            obtain ⟨q, rfl, hqt⟩ := hpx g List.mem_cons_self
            simp only [toffoliCircuitAction, toffoliGateAction]
            have hswap : toggleWireBit (toggleWireBit z target) q =
                toggleWireBit (toggleWireBit z q) target := by
              funext u; unfold toggleWireBit
              by_cases huq : u = q <;> by_cases hut : u = target
              · exact absurd (huq.symm.trans hut) hqt
              · subst huq; simp [hqt]
              · subst hut; simp [hqt.symm]
              · simp [huq, hut]
            rw [hswap]
            exact ihm (toggleWireBit z q) (fun g' hg' => hpx g' (List.mem_cons_of_mem _ hg'))
      rw [hcomm mask.reverse x1 (fun g hg => by
        obtain ⟨q, hq, hqmem⟩ := mem_polarityMaskWires ctrls g (List.mem_reverse.mp hg)
        exact ⟨q, hq, hdisj q hqmem target (List.mem_append_right scratch List.mem_cons_self)⟩)]
      rw [toffoliCircuitAction_reverse_left mask x]

/-- **Barenco Clean-Ancilla Multi-Controlled NOT (`mcxClean`)** over `QReg 1 n` registers:
    flips `target` controlled on arbitrary active-high/active-low pattern `ctrls` using
    at most `k - 1` (in fact `k - 2`) clean `|0⟩` scratch wires, in `≤ 4 * k + 1 ≤ 6 * k + 2`
    elementary `{X, CNOT, Toffoli}` gates. -/
def mcxClean {n : Nat} (ctrls : List (QReg 1 n × Bool)) (scratch : List (QReg 1 n))
    (target : QReg 1 n) : CircuitCode n :=
  mcxCleanWires (ctrls.map (fun rb => (rb.1.wires 0, rb.2)))
    (scratch.map (fun r => r.wires 0)) (target.wires 0)

theorem mcxClean_toffoliOnly {n : Nat} (ctrls : List (QReg 1 n × Bool))
    (scratch : List (QReg 1 n)) (target : QReg 1 n) :
    isToffoliOnlyCircuit (mcxClean ctrls scratch target) :=
  mcxCleanWires_toffoliOnly _ _ _

/-- Linear elementary gate-count bound: `(mcxClean ctrls scratch target).length ≤ 6 * k + 2`. -/
theorem mcxClean_length_le {n : Nat} (ctrls : List (QReg 1 n × Bool))
    (scratch : List (QReg 1 n)) (target : QReg 1 n) :
    (mcxClean ctrls scratch target).length ≤ 6 * ctrls.length + 2 := by
  have h := mcxCleanWires_length_le_4k1
    (ctrls.map (fun rb => (rb.1.wires 0, rb.2)))
    (scratch.map (fun r => r.wires 0)) (target.wires 0)
  rw [List.length_map] at h; unfold mcxClean; omega

/-- Exact basis-bit semantics of `mcxClean` on clean `|0⟩` scratch wires (zero garbage). -/
theorem mcxClean_action_on_zero_scratch {n : Nat}
    (ctrls : List (QReg 1 n × Bool)) (scratch : List (QReg 1 n)) (target : QReg 1 n)
    (x : Fin n → Bool)
    (hlen : ctrls.length ≤ scratch.length + 1)
    (hnd : (ctrls.map (fun rb => rb.1.wires 0) ++ scratch.map (fun r => r.wires 0) ++ [target.wires 0]).Nodup)
    (hzero : ∀ r ∈ scratch, x (r.wires 0) = false) :
    toffoliCircuitAction (mcxClean ctrls scratch target) x =
      if ctrls.all (fun rb => x (rb.1.wires 0) == rb.2) then toggleWireBit x (target.wires 0) else x := by
  have hlen' : (ctrls.map (fun rb => (rb.1.wires 0, rb.2))).length ≤
      (scratch.map (fun r => r.wires 0)).length + 2 := by simp only [List.length_map]; omega
  have hmap : (ctrls.map (fun rb => (rb.1.wires 0, rb.2))).map Prod.fst =
      ctrls.map (fun rb => rb.1.wires 0) := by
    rw [List.map_map]; rfl
  have hnd' : ((ctrls.map (fun rb => (rb.1.wires 0, rb.2))).map Prod.fst ++
      scratch.map (fun r => r.wires 0) ++ [target.wires 0]).Nodup := by
    rw [hmap]; exact hnd
  have hzero' : ∀ s ∈ scratch.map (fun r => r.wires 0), x s = false := fun s hs => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs; exact hzero r hr
  have hmain := mcxCleanWires_action_on_zero_scratch
    (ctrls.map (fun rb => (rb.1.wires 0, rb.2)))
    (scratch.map (fun r => r.wires 0)) (target.wires 0) x hlen' hnd' hzero'
  have hall : ctrlsMatchWires (ctrls.map (fun rb => (rb.1.wires 0, rb.2))) x =
      ctrls.all (fun rb => x (rb.1.wires 0) == rb.2) := by
    unfold ctrlsMatchWires; rw [List.all_map]; rfl
  unfold mcxClean; rw [hmain, hall]

/-! #### Reversible Register Reading, Swapping, Constant XOR, & Lookup-Table (`compileLutXor`) Primitives -/

def readRegBits {k n : Nat} (reg : Fin k → Fin n) (x : Fin n → Bool) : Fin k → Bool :=
  fun i => x (reg i)

def regMatchPattern {k n : Nat} (reg : Fin k → Fin n) (pat : Fin k → Bool) : List (Fin n × Bool) :=
  (List.finRange k).map (fun i => (reg i, pat i))

theorem regMatchPattern_length {k n : Nat} (reg : Fin k → Fin n) (pat : Fin k → Bool) :
    (regMatchPattern reg pat).length = k := by simp [regMatchPattern]

theorem regMatchPattern_fst {k n : Nat} (reg : Fin k → Fin n) (pat : Fin k → Bool) :
    (regMatchPattern reg pat).map Prod.fst = (List.finRange k).map reg := by
  simp [regMatchPattern, List.map_map, Function.comp_def]

theorem ctrlsMatchWires_regMatchPattern {k n : Nat} (reg : Fin k → Fin n)
    (pat : Fin k → Bool) (x : Fin n → Bool) :
    ctrlsMatchWires (regMatchPattern reg pat) x = decide (readRegBits reg x = pat) := by
  unfold ctrlsMatchWires regMatchPattern
  by_cases h : readRegBits reg x = pat
  · rw [decide_eq_true h, List.all_eq_true]
    intro wb hwb; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hwb
    have hi := congrFun h i; simp [readRegBits] at hi; simp [hi]
  · rw [decide_eq_false h]
    cases ha : ((List.finRange k).map (fun i => (reg i, pat i))).all (fun wb => x wb.1 == wb.2) with
    | false => rfl
    | true =>
        exfalso; apply h; funext i
        exact beq_iff_eq.mp (List.all_eq_true.mp ha (reg i, pat i)
          (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))

def regWireList {k n : Nat} (reg : Fin k → Fin n) : List (Fin n) :=
  (List.finRange k).map reg

def findRegIndex {m n : Nat} (reg : Fin m → Fin n) (w : Fin n) : Option (Fin m) :=
  (List.finRange m).find? (fun j => decide (reg j = w))

theorem findRegIndex_some {m n : Nat} {reg : Fin m → Fin n} {w : Fin n} {j : Fin m}
    (h : findRegIndex reg w = some j) : reg j = w := by
  unfold findRegIndex at h
  exact of_decide_eq_true (List.find?_some (p := fun i => decide (reg i = w)) h)

theorem findRegIndex_apply {m n : Nat} {reg : Fin m → Fin n} (hinj : Function.Injective reg)
    (j : Fin m) : findRegIndex reg (reg j) = some j := by
  cases h : findRegIndex reg (reg j) with
  | none =>
      exfalso
      have hfalse := List.find?_eq_none.mp (by exact h : (List.finRange m).find? _ = none)
        j (List.mem_finRange j)
      simp at hfalse
  | some k => exact congrArg some (hinj (findRegIndex_some h))

theorem findRegIndex_none_of_forall_ne {m n : Nat} {reg : Fin m → Fin n} {w : Fin n}
    (hne : ∀ j : Fin m, reg j ≠ w) : findRegIndex reg w = none := by
  unfold findRegIndex; rw [List.find?_eq_none]; intro j _; simp [hne j]

/-- Constructively XOR `val : Fin m → Bool` into register `reg : Fin m → Fin n` of state `x`. -/
def xorRegBits {m n : Nat} (reg : Fin m → Fin n) (val : Fin m → Bool) (x : Fin n → Bool) :
    Fin n → Bool :=
  fun w => match findRegIndex reg w with
    | some j => xor (x w) (val j)
    | none => x w

/-- Constructively overwrite register `reg : Fin m → Fin n` of state `x` with `val`. -/
def setRegBits {m n : Nat} (reg : Fin m → Fin n) (val : Fin m → Bool) (x : Fin n → Bool) :
    Fin n → Bool :=
  fun w => match findRegIndex reg w with
    | some j => val j
    | none => x w

theorem xorRegBits_apply {m n : Nat} {reg : Fin m → Fin n} (hinj : Function.Injective reg)
    (val : Fin m → Bool) (x : Fin n → Bool) (j : Fin m) :
    xorRegBits reg val x (reg j) = xor (x (reg j)) (val j) := by
  simp [xorRegBits, findRegIndex_apply hinj j]

theorem xorRegBits_outside {m n : Nat} {reg : Fin m → Fin n} (val : Fin m → Bool)
    (x : Fin n → Bool) {w : Fin n} (hne : ∀ j : Fin m, reg j ≠ w) :
    xorRegBits reg val x w = x w := by
  simp [xorRegBits, findRegIndex_none_of_forall_ne hne]

theorem setRegBits_apply {m n : Nat} {reg : Fin m → Fin n} (hinj : Function.Injective reg)
    (val : Fin m → Bool) (x : Fin n → Bool) (j : Fin m) :
    setRegBits reg val x (reg j) = val j := by
  simp [setRegBits, findRegIndex_apply hinj j]

theorem setRegBits_outside {m n : Nat} {reg : Fin m → Fin n} (val : Fin m → Bool)
    (x : Fin n → Bool) {w : Fin n} (hne : ∀ j : Fin m, reg j ≠ w) :
    setRegBits reg val x w = x w := by
  simp [setRegBits, findRegIndex_none_of_forall_ne hne]

theorem readRegBits_xorRegBits {m n : Nat} {reg : Fin m → Fin n} (hinj : Function.Injective reg)
    (val : Fin m → Bool) (x : Fin n → Bool) :
    readRegBits reg (xorRegBits reg val x) = fun j => xor (readRegBits reg x j) (val j) :=
  funext (fun j => xorRegBits_apply hinj val x j)

theorem readRegBits_xorRegBits_disjoint {k m n : Nat} {r1 : Fin k → Fin n} {r2 : Fin m → Fin n}
    (hdisj : ∀ i j, r2 j ≠ r1 i) (val : Fin m → Bool) (x : Fin n → Bool) :
    readRegBits r1 (xorRegBits r2 val x) = readRegBits r1 x :=
  funext (fun i => xorRegBits_outside val x (fun j => hdisj i j))

theorem readRegBits_setRegBits {m n : Nat} {reg : Fin m → Fin n} (hinj : Function.Injective reg)
    (val : Fin m → Bool) (x : Fin n → Bool) :
    readRegBits reg (setRegBits reg val x) = val :=
  funext (fun j => setRegBits_apply hinj val x j)

theorem readRegBits_setRegBits_disjoint {k m n : Nat} {r1 : Fin k → Fin n} {r2 : Fin m → Fin n}
    (hdisj : ∀ i j, r2 j ≠ r1 i) (val : Fin m → Bool) (x : Fin n → Bool) :
    readRegBits r1 (setRegBits r2 val x) = readRegBits r1 x :=
  funext (fun i => setRegBits_outside val x (fun j => hdisj i j))

theorem xorRegBits_involutive {m n : Nat} (reg : Fin m → Fin n)
    (val : Fin m → Bool) (x : Fin n → Bool) :
    xorRegBits reg val (xorRegBits reg val x) = x := by
  funext w; unfold xorRegBits
  cases h : findRegIndex reg w with
  | none => simp
  | some j => simp only; cases x w <;> cases val j <;> rfl

theorem xorRegBits_eq_setRegBits_of_zero {m n : Nat} {reg : Fin m → Fin n}
    (val : Fin m → Bool) (x : Fin n → Bool) (hzero : ∀ j : Fin m, x (reg j) = false) :
    xorRegBits reg val x = setRegBits reg val x := by
  funext w; unfold xorRegBits setRegBits
  cases h : findRegIndex reg w with
  | none => rfl
  | some j => simp only; rw [← findRegIndex_some h, hzero j]; cases val j <;> rfl

theorem xorRegBits_eq_zero_of_eq {m n : Nat} {reg : Fin m → Fin n}
    (val : Fin m → Bool) (x : Fin n → Bool) (heq : ∀ j : Fin m, x (reg j) = val j) :
    xorRegBits reg val x = setRegBits reg (fun _ => false) x := by
  funext w; unfold xorRegBits setRegBits
  cases h : findRegIndex reg w with
  | none => rfl
  | some j => simp only; rw [← findRegIndex_some h, heq j]; cases val j <;> rfl

/-- Controlled constant-mask XOR: flips each `outReg j` where `val j = true`, controlled on `flag`. -/
def compileControlledXorMask {m n : Nat} (flag : Fin n) (outReg : Fin m → Fin n)
    (val : Fin m → Bool) : CircuitCode n :=
  (List.finRange m).flatMap (fun j => if val j then mkCnot flag (outReg j) else [])

theorem compileControlledXorMask_toffoliOnly {m n : Nat} (flag : Fin n)
    (outReg : Fin m → Fin n) (val : Fin m → Bool) :
    isToffoliOnlyCircuit (compileControlledXorMask flag outReg val) :=
  isToffoliOnlyCircuit_flatMap (fun j _ => by
    cases val j
    · exact isToffoliOnlyCircuit_nil
    · exact mkCnot_toffoliOnly flag (outReg j))

theorem compileControlledXorMask_length_le {m n : Nat} (flag : Fin n)
    (outReg : Fin m → Fin n) (val : Fin m → Bool) :
    (compileControlledXorMask flag outReg val).length ≤ m := by
  have h := flatMap_length_le (List.finRange m)
    (fun j => if val j then mkCnot flag (outReg j) else []) 1
    (fun j _ => by
      cases val j
      · simp
      · simp only [↓reduceIte]; exact mkCnot_length_le flag (outReg j))
  simpa [compileControlledXorMask] using h

private theorem cnot_flatMap_action {m n : Nat} (flag : Fin n) (outReg : Fin m → Fin n)
    (val : Fin m → Bool) (hinj : Function.Injective outReg)
    (hdisj : ∀ j : Fin m, flag ≠ outReg j) :
    ∀ (L : List (Fin m)), L.Nodup → ∀ (x : Fin n → Bool) (w : Fin n),
      toffoliCircuitAction (L.flatMap (fun j => if val j then mkCnot flag (outReg j) else [])) x w =
        if x flag then
          match findRegIndex outReg w with
          | some j => if memFinBool j L then xor (x w) (val j) else x w
          | none => x w
        else x w
  | [], _, x, w => by
      simp only [List.flatMap_nil, toffoliCircuitAction, memFinBool]
      cases x flag <;> (try rfl); cases findRegIndex outReg w <;> simp
  | j :: js, hnd, x, w => by
      have hnd_c := List.nodup_cons.mp hnd
      simp only [List.flatMap_cons, toffoliCircuitAction_append]
      let x1 := toffoliCircuitAction (if val j then mkCnot flag (outReg j) else []) x
      have hx1_flag : x1 flag = x flag := by
        dsimp only [x1]
        cases val j with
        | false => rfl
        | true =>
            simp only [↓reduceIte, mkCnot_action (hdisj j), cnotBits]
            cases hf : x flag <;> simp [hf, toggleWireBit, hdisj j]
      have hx1_w : ∀ u, x1 u =
          if u = outReg j then (if x flag then xor (x u) (val j) else x u) else x u := by
        intro u; dsimp only [x1]
        cases val j with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, toffoliCircuitAction, Bool.bne_false]
            by_cases hu : u = outReg j <;> cases x flag <;> simp [hu]
        | true =>
            simp only [↓reduceIte, mkCnot_action (hdisj j), cnotBits]
            by_cases hu : u = outReg j <;> cases x flag <;> simp [hu, toggleWireBit]
      rw [cnot_flatMap_action flag outReg val hinj hdisj js hnd_c.2 x1 w, hx1_flag]
      cases hf : x flag with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, hx1_w w, hf]
          by_cases hu : w = outReg j <;> simp [hu]
      | true =>
          simp only [↓reduceIte]
          cases hfind : findRegIndex outReg w with
          | none =>
              have hne : w ≠ outReg j := fun heq => by
                subst heq; rw [findRegIndex_apply hinj j] at hfind; cases hfind
              simp [hx1_w w, hne]
          | some k =>
              have hwk : outReg k = w := findRegIndex_some hfind
              by_cases hkj : k = j
              · subst hkj; dsimp only; rw [← hwk, hx1_w (outReg k), memFinBool_eq_false_of_not_mem hnd_c.1]
                simp [memFinBool, hf]
              · have hne : w ≠ outReg j := fun heq => hkj (hinj (hwk.trans heq))
                simp only [hx1_w w, hne, memFinBool, hkj, ↓reduceIte]

theorem compileControlledXorMask_action {m n : Nat} (flag : Fin n) (outReg : Fin m → Fin n)
    (val : Fin m → Bool) (x : Fin n → Bool)
    (hinj : Function.Injective outReg)
    (hdisj : ∀ j : Fin m, flag ≠ outReg j) :
    toffoliCircuitAction (compileControlledXorMask flag outReg val) x =
      if x flag then xorRegBits outReg val x else x := by
  funext w; unfold compileControlledXorMask
  rw [cnot_flatMap_action flag outReg val hinj hdisj (List.finRange m) (List.nodup_finRange m) x w]
  cases x flag with
  | false => rfl
  | true =>
      simp only [↓reduceIte, xorRegBits]
      cases findRegIndex outReg w with
      | none => rfl
      | some j => simp [memFinBool_finRange j]

/-- Unconditional constant Pauli-X mask XORing `val` into `outReg` (`≤ m` `.pauliX` gates). -/
def compileXorConst {m n : Nat} (outReg : Fin m → Fin n) (val : Fin m → Bool) : CircuitCode n :=
  (List.finRange m).flatMap (fun j => if val j then [GateCode.pauliX (outReg j)] else [])

theorem compileXorConst_toffoliOnly {m n : Nat} (outReg : Fin m → Fin n) (val : Fin m → Bool) :
    isToffoliOnlyCircuit (compileXorConst outReg val) :=
  isToffoliOnlyCircuit_flatMap (fun j _ => by
    cases val j
    · exact isToffoliOnlyCircuit_nil
    · exact isToffoliOnlyCircuit_cons rfl isToffoliOnlyCircuit_nil)

theorem compileXorConst_length_le {m n : Nat} (outReg : Fin m → Fin n) (val : Fin m → Bool) :
    (compileXorConst outReg val).length ≤ m := by
  have h := flatMap_length_le (List.finRange m)
    (fun j => if val j then [GateCode.pauliX (outReg j)] else []) 1
    (fun j _ => by cases val j <;> simp)
  simpa [compileXorConst] using h

private theorem pauliX_flatMap_action {m n : Nat} (outReg : Fin m → Fin n)
    (val : Fin m → Bool) (hinj : Function.Injective outReg) :
    ∀ (L : List (Fin m)), L.Nodup → ∀ (x : Fin n → Bool) (w : Fin n),
      toffoliCircuitAction (L.flatMap (fun j => if val j then [GateCode.pauliX (outReg j)] else [])) x w =
        match findRegIndex outReg w with
        | some j => if memFinBool j L then xor (x w) (val j) else x w
        | none => x w
  | [], _, x, w => by
      simp only [List.flatMap_nil, toffoliCircuitAction, memFinBool]
      cases findRegIndex outReg w <;> simp
  | j :: js, hnd, x, w => by
      have hnd_c := List.nodup_cons.mp hnd
      simp only [List.flatMap_cons, toffoliCircuitAction_append]
      let x1 := toffoliCircuitAction (if val j then [GateCode.pauliX (outReg j)] else []) x
      have hx1_w : ∀ u, x1 u = if u = outReg j then xor (x u) (val j) else x u := by
        intro u; dsimp only [x1]
        cases val j with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, toffoliCircuitAction, Bool.bne_false]
            by_cases hu : u = outReg j <;> simp [hu]
        | true =>
            simp only [↓reduceIte, toffoliCircuitAction, toffoliGateAction, toggleWireBit]
            by_cases hu : u = outReg j <;> simp [hu]
      rw [pauliX_flatMap_action outReg val hinj js hnd_c.2 x1 w]
      cases hfind : findRegIndex outReg w with
      | none =>
          have hne : w ≠ outReg j := fun heq => by
            subst heq; rw [findRegIndex_apply hinj j] at hfind; cases hfind
          simp [hx1_w w, hne]
      | some k =>
          have hwk : outReg k = w := findRegIndex_some hfind
          by_cases hkj : k = j
          · subst hkj; dsimp only; rw [← hwk, hx1_w (outReg k), memFinBool_eq_false_of_not_mem hnd_c.1]
            simp [memFinBool]
          · have hne : w ≠ outReg j := fun heq => hkj (hinj (hwk.trans heq))
            simp only [hx1_w w, hne, memFinBool, hkj, ↓reduceIte]

theorem compileXorConst_action {m n : Nat} (outReg : Fin m → Fin n) (val : Fin m → Bool)
    (hinj : Function.Injective outReg) (x : Fin n → Bool) :
    toffoliCircuitAction (compileXorConst outReg val) x = xorRegBits outReg val x := by
  funext w; unfold compileXorConst
  rw [pauliX_flatMap_action outReg val hinj (List.finRange m) (List.nodup_finRange m) x w]
  unfold xorRegBits
  cases findRegIndex outReg w with
  | none => rfl
  | some j => simp [memFinBool_finRange j]

/-- Single-wire SWAP via 3 CNOT gates (zero scratch wires). -/
def compileSwapWire {n : Nat} (a b : Fin n) : CircuitCode n :=
  mkCnot a b ++ mkCnot b a ++ mkCnot a b

theorem compileSwapWire_toffoliOnly {n : Nat} (a b : Fin n) :
    isToffoliOnlyCircuit (compileSwapWire a b) :=
  isToffoliOnlyCircuit_append
    (isToffoliOnlyCircuit_append (mkCnot_toffoliOnly a b) (mkCnot_toffoliOnly b a))
    (mkCnot_toffoliOnly a b)

theorem compileSwapWire_length_le {n : Nat} (a b : Fin n) : (compileSwapWire a b).length ≤ 3 := by
  simp only [compileSwapWire, List.length_append]
  have h1 := mkCnot_length_le a b; have h2 := mkCnot_length_le b a; omega

theorem compileSwapWire_action {n : Nat} {a b : Fin n} (hne : a ≠ b) (x : Fin n → Bool) :
    toffoliCircuitAction (compileSwapWire a b) x =
      fun w => if w = a then x b else if w = b then x a else x w := by
  simp only [compileSwapWire, toffoliCircuitAction_append, mkCnot_action hne, mkCnot_action hne.symm]
  funext w
  by_cases hwa : w = a
  · subst hwa; cases ha : x w <;> cases hb : x b <;> simp [cnotBits, toggleWireBit, ha, hb, hne]
  · by_cases hwb : w = b
    · subst hwb; cases ha : x a <;> cases hb : x w <;> simp [cnotBits, toggleWireBit, ha, hb, hne, hne.symm]
    · cases ha : x a <;> cases hb : x b <;> simp [cnotBits, toggleWireBit, ha, hb, hwa, hwb, hne]

/-- Register-wide SWAP of two disjoint `m`-bit registers `r1, r2` in `≤ 3 * m` CNOT gates. -/
def compileSwapReg {m n : Nat} (r1 r2 : Fin m → Fin n) : CircuitCode n :=
  (List.finRange m).flatMap (fun j => compileSwapWire (r1 j) (r2 j))

theorem compileSwapReg_toffoliOnly {m n : Nat} (r1 r2 : Fin m → Fin n) :
    isToffoliOnlyCircuit (compileSwapReg r1 r2) :=
  isToffoliOnlyCircuit_flatMap (fun j _ => compileSwapWire_toffoliOnly (r1 j) (r2 j))

theorem compileSwapReg_length_le {m n : Nat} (r1 r2 : Fin m → Fin n) :
    (compileSwapReg r1 r2).length ≤ 3 * m := by
  have h := flatMap_length_le (List.finRange m) (fun j => compileSwapWire (r1 j) (r2 j)) 3
    (fun j _ => compileSwapWire_length_le (r1 j) (r2 j))
  simpa [compileSwapReg, Nat.mul_comm] using h

private theorem swap_flatMap_action {m n : Nat} (r1 r2 : Fin m → Fin n)
    (h1 : Function.Injective r1) (h2 : Function.Injective r2)
    (hdisj : ∀ i j : Fin m, r1 i ≠ r2 j) :
    ∀ (L : List (Fin m)), L.Nodup → ∀ (x : Fin n → Bool) (w : Fin n),
      toffoliCircuitAction (L.flatMap (fun j => compileSwapWire (r1 j) (r2 j))) x w =
        match findRegIndex r1 w with
        | some j => if memFinBool j L then x (r2 j) else x w
        | none =>
            match findRegIndex r2 w with
            | some j => if memFinBool j L then x (r1 j) else x w
            | none => x w
  | [], _, x, w => by
      simp only [List.flatMap_nil, toffoliCircuitAction, memFinBool]
      cases findRegIndex r1 w <;> cases findRegIndex r2 w <;> simp
  | j :: js, hnd, x, w => by
      have hnd_c := List.nodup_cons.mp hnd
      simp only [List.flatMap_cons, toffoliCircuitAction_append,
        compileSwapWire_action (hdisj j j)]
      let x1 : Fin n → Bool := fun u => if u = r1 j then x (r2 j) else if u = r2 j then x (r1 j) else x u
      rw [swap_flatMap_action r1 r2 h1 h2 hdisj js hnd_c.2 x1 w]
      cases hf1 : findRegIndex r1 w with
      | some k =>
          have hwk : r1 k = w := findRegIndex_some hf1
          by_cases hkj : k = j
          · subst hkj; dsimp only; rw [memFinBool_eq_false_of_not_mem hnd_c.1]; simp [x1, memFinBool, hwk.symm]
          · have hne1 : w ≠ r1 j := fun h => hkj (h1 (hwk.trans h))
            have hne2 : w ≠ r2 j := fun h => hdisj k j (hwk.trans h)
            have hne21 : r2 k ≠ r1 j := fun h => hdisj j k h.symm
            have hne22 : r2 k ≠ r2 j := fun h => hkj (h2 h)
            simp only [x1, hne1, hne2, hne21, hne22, memFinBool, hkj, ↓reduceIte]
      | none =>
          cases hf2 : findRegIndex r2 w with
          | some k =>
              have hwk : r2 k = w := findRegIndex_some hf2
              by_cases hkj : k = j
              · subst hkj; dsimp only; rw [memFinBool_eq_false_of_not_mem hnd_c.1]
                simp [x1, memFinBool, hwk.symm, (hdisj k k).symm]
              · have hne1 : w ≠ r1 j := fun h => hdisj j k (h.symm.trans hwk.symm)
                have hne2 : w ≠ r2 j := fun h => hkj (h2 (hwk.trans h))
                have hne11 : r1 k ≠ r1 j := fun h => hkj (h1 h)
                have hne12 : r1 k ≠ r2 j := hdisj k j
                simp only [x1, hne1, hne2, hne11, hne12, memFinBool, hkj, ↓reduceIte]
          | none =>
              have hne1 : w ≠ r1 j := fun h => by subst h; rw [findRegIndex_apply h1 j] at hf1; cases hf1
              have hne2 : w ≠ r2 j := fun h => by subst h; rw [findRegIndex_apply h2 j] at hf2; cases hf2
              simp [x1, hne1, hne2]

theorem compileSwapReg_action {m n : Nat} (r1 r2 : Fin m → Fin n)
    (h1 : Function.Injective r1) (h2 : Function.Injective r2)
    (hdisj : ∀ i j : Fin m, r1 i ≠ r2 j) (x : Fin n → Bool) :
    toffoliCircuitAction (compileSwapReg r1 r2) x =
      setRegBits r1 (readRegBits r2 x) (setRegBits r2 (readRegBits r1 x) x) := by
  funext w; unfold compileSwapReg
  rw [swap_flatMap_action r1 r2 h1 h2 hdisj (List.finRange m) (List.nodup_finRange m) x w]
  unfold setRegBits readRegBits
  cases findRegIndex r1 w with
  | some j => simp [memFinBool_finRange j]
  | none =>
      cases findRegIndex r2 w with
      | none => rfl
      | some j => simp [memFinBool_finRange j]

/-- **Zero-Garbage Reversible Lookup-Table XOR Compiler (`compileLutXor`)**:
    For any Boolean function `F : (Fin k → Bool) → (Fin m → Bool)`, compiles
    `outReg ← outReg ⊕ F(inReg)` using a 1-bit clean `flag` wire plus clean `scratch`
    (`scratch.length + 2 ≥ k`), in `≤ 2^k * (8 * k + m + 2)` elementary `{X, CNOT, Toffoli}`
    gates, restoring `flag` and all `scratch` wires back to `false`. -/
def compileLutXor {k m n : Nat} (inReg : Fin k → Fin n) (outReg : Fin m → Fin n)
    (flag : Fin n) (scratch : List (Fin n)) (F : (Fin k → Bool) → (Fin m → Bool)) :
    CircuitCode n :=
  (List.finRange (2 ^ k)).flatMap (fun idx =>
    let pat := basisBits idx
    let matchCirc := mcxCleanWires (regMatchPattern inReg pat) scratch flag
    matchCirc ++ compileControlledXorMask flag outReg (F pat) ++ matchCirc)

theorem compileLutXor_toffoliOnly {k m n : Nat} (inReg : Fin k → Fin n) (outReg : Fin m → Fin n)
    (flag : Fin n) (scratch : List (Fin n)) (F : (Fin k → Bool) → (Fin m → Bool)) :
    isToffoliOnlyCircuit (compileLutXor inReg outReg flag scratch F) :=
  isToffoliOnlyCircuit_flatMap (fun _ _ =>
    isToffoliOnlyCircuit_append
      (isToffoliOnlyCircuit_append (mcxCleanWires_toffoliOnly _ _ _)
        (compileControlledXorMask_toffoliOnly _ _ _))
      (mcxCleanWires_toffoliOnly _ _ _))

theorem compileLutXor_length_le {k m n : Nat} (inReg : Fin k → Fin n) (outReg : Fin m → Fin n)
    (flag : Fin n) (scratch : List (Fin n)) (F : (Fin k → Bool) → (Fin m → Bool)) :
    (compileLutXor inReg outReg flag scratch F).length ≤ 2 ^ k * (8 * k + m + 2) := by
  have h := flatMap_length_le (List.finRange (2 ^ k))
    (fun idx =>
      let pat := basisBits idx
      let matchCirc := mcxCleanWires (regMatchPattern inReg pat) scratch flag
      matchCirc ++ compileControlledXorMask flag outReg (F pat) ++ matchCirc)
    (8 * k + m + 2)
    (fun idx _ => by
      simp only [List.length_append]
      have h1 := mcxCleanWires_length_le_4k1 (regMatchPattern inReg (basisBits idx)) scratch flag
      rw [regMatchPattern_length] at h1
      have h2 := compileControlledXorMask_length_le flag outReg (F (basisBits idx))
      omega)
  simpa [compileLutXor] using h

theorem compileLutXor_action {k m n : Nat} (inReg : Fin k → Fin n) (outReg : Fin m → Fin n)
    (flag : Fin n) (scratch : List (Fin n)) (F : (Fin k → Bool) → (Fin m → Bool))
    (x : Fin n → Bool)
    (hlen : k ≤ scratch.length + 2)
    (hnd_in : (regWireList inReg ++ scratch ++ [flag]).Nodup)
    (hout_inj : Function.Injective outReg)
    (hdisj_in_out : ∀ i : Fin k, ∀ j : Fin m, outReg j ≠ inReg i)
    (hdisj_flag_out : ∀ j : Fin m, flag ≠ outReg j)
    (hdisj_sc_out : ∀ s ∈ scratch, ∀ j : Fin m, outReg j ≠ s)
    (hflag0 : x flag = false)
    (hzero : ∀ s ∈ scratch, x s = false) :
    toffoliCircuitAction (compileLutXor inReg outReg flag scratch F) x =
      xorRegBits outReg (F (readRegBits inReg x)) x := by
  let Inv : (Fin n → Bool) → Prop := fun z => z flag = false ∧ ∀ s ∈ scratch, z s = false
  let key : (Fin n → Bool) → Fin (2 ^ k) := fun z => basisIndex (readRegBits inReg z)
  let body : Fin (2 ^ k) → CircuitCode n := fun idx =>
    let pat := basisBits idx
    let matchCirc := mcxCleanWires (regMatchPattern inReg pat) scratch flag
    matchCirc ++ compileControlledXorMask flag outReg (F pat) ++ matchCirc
  have hbody_len : ∀ pat, (regMatchPattern inReg pat).length ≤ scratch.length + 2 := fun pat => by
    rw [regMatchPattern_length]; exact hlen
  have hbody_nd : ∀ pat,
      ((regMatchPattern inReg pat).map Prod.fst ++ scratch ++ [flag]).Nodup := fun pat => by
    rw [regMatchPattern_fst]; exact hnd_in
  have hflag_notin_sc : flag ∉ scratch := fun hm =>
    (List.nodup_append.mp hnd_in).2.2 flag (List.mem_append_right _ hm) flag List.mem_cons_self rfl
  have hflag_ne_in : ∀ i : Fin k, inReg i ≠ flag := fun i heq =>
    (List.nodup_append.mp hnd_in).2.2 (inReg i) (List.mem_append_left scratch (by simp [regWireList]))
      flag List.mem_cons_self heq
  have hstep := flatMap_dispatch_action (List.finRange (2 ^ k)) (List.nodup_finRange (2 ^ k))
    body Inv key (fun idx z => xorRegBits outReg (F (basisBits idx)) z)
    (by
      intro idx _ z hz hkey
      have hread : readRegBits inReg z = basisBits idx := by
        rw [← hkey]; exact (basisBits_basisIndex _).symm
      dsimp only [body]
      simp only [toffoliCircuitAction_append]
      rw [mcxCleanWires_action_on_zero_scratch _ _ _ z (hbody_len _) (hbody_nd _) hz.2,
        ctrlsMatchWires_regMatchPattern, decide_eq_true hread]
      simp only [↓reduceIte]
      have htf : toggleWireBit z flag flag = true := by simp [toggleWireBit, hz.1]
      rw [compileControlledXorMask_action flag outReg (F (basisBits idx))
        (toggleWireBit z flag) hout_inj hdisj_flag_out, htf]
      simp only [↓reduceIte]
      let z2 := xorRegBits outReg (F (basisBits idx)) (toggleWireBit z flag)
      have hz2_sc : ∀ s ∈ scratch, z2 s = false := fun s hs => by
        have hne : s ≠ flag := fun h => hflag_notin_sc (h ▸ hs)
        dsimp only [z2]; rw [xorRegBits_outside _ _ (fun j => hdisj_sc_out s hs j)]
        simp [toggleWireBit, hne, hz.2 s hs]
      have hz2_in : readRegBits inReg z2 = basisBits idx := by
        dsimp only [z2]; rw [readRegBits_xorRegBits_disjoint hdisj_in_out]
        funext i; simp [readRegBits, toggleWireBit, hflag_ne_in i, ← hread]
      rw [mcxCleanWires_action_on_zero_scratch _ _ _ z2 (hbody_len _) (hbody_nd _) hz2_sc,
        ctrlsMatchWires_regMatchPattern, decide_eq_true hz2_in]
      simp only [↓reduceIte]
      have hfinal : toggleWireBit z2 flag = xorRegBits outReg (F (basisBits idx)) z := by
        funext w; dsimp only [z2]
        by_cases hwf : w = flag
        · subst hwf
          simp only [toggleWireBit, ↓reduceIte,
            xorRegBits_outside _ _ (fun j => (hdisj_flag_out j).symm)]
          simp [hz.1]
        · simp only [toggleWireBit, hwf, ↓reduceIte, xorRegBits]
      rw [hfinal]
      refine ⟨rfl, ⟨?_, ?_⟩, ?_⟩
      · rw [xorRegBits_outside _ _ (fun j => (hdisj_flag_out j).symm)]; exact hz.1
      · intro s hs; rw [xorRegBits_outside _ _ (fun j => hdisj_sc_out s hs j)]; exact hz.2 s hs
      · dsimp only [key]
        rw [readRegBits_xorRegBits_disjoint hdisj_in_out, hread, basisIndex_basisBits])
    (by
      intro idx _ z hz hkey
      have hne_read : readRegBits inReg z ≠ basisBits idx := fun heq =>
        hkey (by dsimp only [key]; rw [heq, basisIndex_basisBits])
      dsimp only [body]
      simp only [toffoliCircuitAction_append]
      rw [mcxCleanWires_action_on_zero_scratch _ _ _ z (hbody_len _) (hbody_nd _) hz.2,
        ctrlsMatchWires_regMatchPattern, decide_eq_false hne_read]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [compileControlledXorMask_action flag outReg (F (basisBits idx)) z hout_inj hdisj_flag_out, hz.1]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [mcxCleanWires_action_on_zero_scratch _ _ _ z (hbody_len _) (hbody_nd _) hz.2,
        ctrlsMatchWires_regMatchPattern, decide_eq_false hne_read]
      simp only [Bool.false_eq_true, ↓reduceIte])
    x ⟨hflag0, hzero⟩
  unfold compileLutXor
  change toffoliCircuitAction ((List.finRange (2 ^ k)).flatMap body) x = _
  rw [hstep]
  simp only [List.mem_finRange, ↓reduceIte, key, basisBits_basisIndex]

/-- **Local Reversible Bijection Compiler (`compileLocalBijection`)**:
    Given any bijection `(f, fInv)` on `(Fin k → Bool)` (`fInv (f a) = a`), compiles
    `reg ↦ f(reg)` in-place using a `k`-bit clean `|0⟩` temp register `tmpReg`, a 1-bit `flag`,
    and clean `scratch`, in `≤ 2 * 2^k * (9 * k + 2) + 3 * k` `{X, CNOT, Toffoli}` gates. -/
def compileLocalBijection {k n : Nat} (reg tmpReg : Fin k → Fin n)
    (flag : Fin n) (scratch : List (Fin n))
    (f fInv : (Fin k → Bool) → (Fin k → Bool)) : CircuitCode n :=
  compileLutXor reg tmpReg flag scratch f ++
  compileSwapReg reg tmpReg ++
  compileLutXor reg tmpReg flag scratch fInv

theorem compileLocalBijection_toffoliOnly {k n : Nat} (reg tmpReg : Fin k → Fin n)
    (flag : Fin n) (scratch : List (Fin n))
    (f fInv : (Fin k → Bool) → (Fin k → Bool)) :
    isToffoliOnlyCircuit (compileLocalBijection reg tmpReg flag scratch f fInv) :=
  isToffoliOnlyCircuit_append
    (isToffoliOnlyCircuit_append (compileLutXor_toffoliOnly _ _ _ _ _)
      (compileSwapReg_toffoliOnly _ _))
    (compileLutXor_toffoliOnly _ _ _ _ _)

theorem compileLocalBijection_length_le {k n : Nat} (reg tmpReg : Fin k → Fin n)
    (flag : Fin n) (scratch : List (Fin n))
    (f fInv : (Fin k → Bool) → (Fin k → Bool)) :
    (compileLocalBijection reg tmpReg flag scratch f fInv).length ≤
      2 * (2 ^ k * (9 * k + 2)) + 3 * k := by
  simp only [compileLocalBijection, List.length_append]
  have h1 := compileLutXor_length_le reg tmpReg flag scratch f
  have h2 := compileSwapReg_length_le reg tmpReg
  have h3 := compileLutXor_length_le reg tmpReg flag scratch fInv
  have h9 : 8 * k + k + 2 = 9 * k + 2 := by omega
  rw [h9] at h1 h3; omega

theorem compileLocalBijection_action {k n : Nat} (reg tmpReg : Fin k → Fin n)
    (flag : Fin n) (scratch : List (Fin n))
    (f fInv : (Fin k → Bool) → (Fin k → Bool))
    (hleft : ∀ a, fInv (f a) = a)
    (x : Fin n → Bool)
    (hlen : k ≤ scratch.length + 2)
    (hnd_in : (regWireList reg ++ scratch ++ [flag]).Nodup)
    (hreg_inj : Function.Injective reg)
    (htmp_inj : Function.Injective tmpReg)
    (hdisj_reg_tmp : ∀ i j : Fin k, tmpReg j ≠ reg i)
    (hdisj_flag_tmp : ∀ j : Fin k, flag ≠ tmpReg j)
    (hdisj_sc_tmp : ∀ s ∈ scratch, ∀ j : Fin k, tmpReg j ≠ s)
    (htmp0 : ∀ j : Fin k, x (tmpReg j) = false)
    (hflag0 : x flag = false)
    (hzero : ∀ s ∈ scratch, x s = false) :
    toffoliCircuitAction (compileLocalBijection reg tmpReg flag scratch f fInv) x =
      setRegBits reg (f (readRegBits reg x)) x := by
  have hflag_ne_reg : ∀ i : Fin k, reg i ≠ flag := fun i heq =>
    (List.nodup_append.mp hnd_in).2.2 (reg i) (List.mem_append_left scratch (by simp [regWireList]))
      flag List.mem_cons_self heq
  have hsc_ne_reg : ∀ s ∈ scratch, ∀ i : Fin k, reg i ≠ s := fun s hs i heq =>
    (List.nodup_append.mp (List.nodup_append.mp hnd_in).1).2.2 (reg i) (by simp [regWireList]) s hs heq
  unfold compileLocalBijection
  simp only [toffoliCircuitAction_append]
  rw [compileLutXor_action reg tmpReg flag scratch f x hlen hnd_in htmp_inj
    hdisj_reg_tmp hdisj_flag_tmp hdisj_sc_tmp hflag0 hzero,
    xorRegBits_eq_setRegBits_of_zero _ x htmp0,
    compileSwapReg_action reg tmpReg hreg_inj htmp_inj (fun i j => (hdisj_reg_tmp i j).symm)]
  let x2 := setRegBits reg (readRegBits tmpReg (setRegBits tmpReg (f (readRegBits reg x)) x))
      (setRegBits tmpReg (readRegBits reg (setRegBits tmpReg (f (readRegBits reg x)) x))
        (setRegBits tmpReg (f (readRegBits reg x)) x))
  have hx2_reg : readRegBits reg x2 = f (readRegBits reg x) := by
    dsimp only [x2]; rw [readRegBits_setRegBits hreg_inj, readRegBits_setRegBits htmp_inj]
  have hx2_tmp : ∀ j : Fin k, x2 (tmpReg j) = readRegBits reg x j := fun j => by
    dsimp only [x2]
    rw [setRegBits_outside _ _ (fun i => (hdisj_reg_tmp i j).symm),
      setRegBits_apply htmp_inj, readRegBits_setRegBits_disjoint hdisj_reg_tmp]
  have hx2_flag : x2 flag = false := by
    dsimp only [x2]
    rw [setRegBits_outside _ _ hflag_ne_reg,
      setRegBits_outside _ _ (fun j => (hdisj_flag_tmp j).symm),
      setRegBits_outside _ _ (fun j => (hdisj_flag_tmp j).symm), hflag0]
  have hx2_sc : ∀ s ∈ scratch, x2 s = false := fun s hs => by
    dsimp only [x2]
    rw [setRegBits_outside _ _ (hsc_ne_reg s hs),
      setRegBits_outside _ _ (hdisj_sc_tmp s hs),
      setRegBits_outside _ _ (hdisj_sc_tmp s hs), hzero s hs]
  rw [compileLutXor_action reg tmpReg flag scratch fInv x2 hlen hnd_in htmp_inj
    hdisj_reg_tmp hdisj_flag_tmp hdisj_sc_tmp hx2_flag hx2_sc,
    hx2_reg, hleft, xorRegBits_eq_zero_of_eq _ x2 hx2_tmp]
  funext w; dsimp only [x2]
  by_cases hregw : ∃ i : Fin k, reg i = w
  · obtain ⟨i, rfl⟩ := hregw
    rw [setRegBits_outside _ _ (fun j => hdisj_reg_tmp i j),
      setRegBits_apply hreg_inj, readRegBits_setRegBits htmp_inj, setRegBits_apply hreg_inj]
  · by_cases htmpw : ∃ j : Fin k, tmpReg j = w
    · obtain ⟨j, rfl⟩ := htmpw
      rw [setRegBits_apply htmp_inj,
        setRegBits_outside _ _ (fun i => (hdisj_reg_tmp i j).symm), htmp0 j]
    · have hnr : ∀ i : Fin k, reg i ≠ w := fun i h => hregw ⟨i, h⟩
      have hnt : ∀ j : Fin k, tmpReg j ≠ w := fun j h => htmpw ⟨j, h⟩
      rw [setRegBits_outside _ _ hnt, setRegBits_outside _ _ hnr,
        setRegBits_outside _ _ hnt, setRegBits_outside _ _ hnt, setRegBits_outside _ _ hnr]

end ClassicalToffoliSemantics

/-! ### Part 2: Zero-Garbage Involutive `LMT00` Oblivious Catalytic-Tape Step Compiler -/

section ObliviousCatStepCompiler

/-! #### Register Concatenation, `Nodup` Disjointness Helpers, & Bitwise Window Primitives -/

/-- Concatenate two wire registers `r1 : Fin k1 → Fin n` and `r2 : Fin k2 → Fin n`. -/
def concatReg {k1 k2 n : Nat} (r1 : Fin k1 → Fin n) (r2 : Fin k2 → Fin n) :
    Fin (k1 + k2) → Fin n :=
  fun i => if h : i.val < k1 then r1 ⟨i.val, h⟩ else r2 ⟨i.val - k1, by omega⟩

/-- Prepend a single wire `w : Fin n` to a register `r : Fin k → Fin n`. -/
def consReg {k n : Nat} (w : Fin n) (r : Fin k → Fin n) : Fin (k + 1) → Fin n :=
  Fin.cases w r

theorem readRegBits_concatReg {k1 k2 n : Nat} (r1 : Fin k1 → Fin n) (r2 : Fin k2 → Fin n)
    (x : Fin n → Bool) :
    readRegBits (concatReg r1 r2) x = joinBits (readRegBits r1 x) (readRegBits r2 x) := by
  funext i; unfold readRegBits concatReg joinBits
  by_cases h : i.val < k1 <;> simp [h]

theorem readRegBits_consReg {k n : Nat} (w : Fin n) (r : Fin k → Fin n) (x : Fin n → Bool) :
    readRegBits (consReg w r) x = Fin.cases (x w) (readRegBits r x) := by
  funext i; refine Fin.cases rfl (fun j => rfl) i

private theorem finRange_append_eq (k1 k2 : Nat) :
    (List.finRange (k1 + k2)) =
      (List.finRange k1).map (Fin.castAdd k2) ++ (List.finRange k2).map (Fin.natAdd k1) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_finRange]
    by_cases hi : i < k1
    · rw [List.getElem_append_left (by simp [hi]), List.getElem_map, List.getElem_finRange]
      ext; rfl
    · rw [List.getElem_append_right (by simp; omega), List.getElem_map, List.getElem_finRange]
      ext; simp [Fin.natAdd]; omega

theorem regWireList_concatReg {k1 k2 n : Nat} (r1 : Fin k1 → Fin n) (r2 : Fin k2 → Fin n) :
    regWireList (concatReg r1 r2) = regWireList r1 ++ regWireList r2 := by
  unfold regWireList
  rw [finRange_append_eq, List.map_append, List.map_map, List.map_map]
  congr 1
  · apply List.map_congr_left
    intro i _; simp [concatReg, i.isLt]
  · apply List.map_congr_left
    intro j _
    simp only [Function.comp_def, concatReg, Fin.val_natAdd, show ¬ (k1 + j.val < k1) by omega,
      ↓reduceDIte]
    congr 1; ext; dsimp only; omega

theorem regWireList_consReg {k n : Nat} (w : Fin n) (r : Fin k → Fin n) :
    regWireList (consReg w r) = w :: regWireList r := by
  unfold regWireList
  rw [List.finRange_succ, List.map_cons, List.map_map]
  simp [consReg, Function.comp_def]

theorem concatReg_injective {k1 k2 n : Nat} {r1 : Fin k1 → Fin n} {r2 : Fin k2 → Fin n}
    (h1 : Function.Injective r1) (h2 : Function.Injective r2)
    (hdisj : ∀ i j, r1 i ≠ r2 j) : Function.Injective (concatReg r1 r2) := by
  intro a b hab
  unfold concatReg at hab
  by_cases ha : a.val < k1 <;> by_cases hb : b.val < k1
  · simp only [ha, hb, ↓reduceDIte] at hab
    have := congrArg Fin.val (h1 hab); exact Fin.ext this
  · simp only [ha, hb, ↓reduceDIte] at hab
    exact absurd hab (hdisj _ _)
  · simp only [ha, hb, ↓reduceDIte] at hab
    exact absurd hab.symm (hdisj _ _)
  · simp only [ha, hb, ↓reduceDIte] at hab
    have := congrArg Fin.val (h2 hab); dsimp only at this; exact Fin.ext (by omega)

theorem xorRegBits_concatReg {k1 k2 n : Nat} {r1 : Fin k1 → Fin n} {r2 : Fin k2 → Fin n}
    (h1 : Function.Injective r1) (h2 : Function.Injective r2)
    (hdisj : ∀ i j, r1 i ≠ r2 j) (v1 : Fin k1 → Bool) (v2 : Fin k2 → Bool) (x : Fin n → Bool) :
    xorRegBits (concatReg r1 r2) (joinBits v1 v2) x =
      xorRegBits r2 v2 (xorRegBits r1 v1 x) := by
  have h12 := concatReg_injective h1 h2 hdisj
  funext w
  by_cases hm1 : ∃ i : Fin k1, r1 i = w
  · obtain ⟨i, rfl⟩ := hm1
    have hcat : concatReg r1 r2 (Fin.castAdd k2 i) = r1 i := by simp [concatReg, i.isLt]
    rw [← hcat, xorRegBits_apply h12, hcat,
      xorRegBits_outside _ _ (fun j => (hdisj i j).symm), xorRegBits_apply h1]
    simp [joinBits, i.isLt]
  · by_cases hm2 : ∃ j : Fin k2, r2 j = w
    · obtain ⟨j, rfl⟩ := hm2
      have hcat : concatReg r1 r2 (Fin.natAdd k1 j) = r2 j := by
        simp only [concatReg, Fin.val_natAdd, show ¬ (k1 + j.val < k1) by omega, ↓reduceDIte]
        congr 1; ext; dsimp only; omega
      rw [← hcat, xorRegBits_apply h12, hcat, xorRegBits_apply h2,
        xorRegBits_outside _ _ (fun i => hdisj i j)]
      simp only [joinBits, Fin.val_natAdd, show ¬ (k1 + j.val < k1) by omega, ↓reduceDIte]
      congr 2; ext; dsimp only; omega
    · have hne1 : ∀ i : Fin k1, r1 i ≠ w := fun i h => hm1 ⟨i, h⟩
      have hne2 : ∀ j : Fin k2, r2 j ≠ w := fun j h => hm2 ⟨j, h⟩
      have hne12 : ∀ idx : Fin (k1 + k2), concatReg r1 r2 idx ≠ w := fun idx => by
        unfold concatReg; split
        · exact hne1 _
        · exact hne2 _
      rw [xorRegBits_outside _ _ hne12, xorRegBits_outside _ _ hne2, xorRegBits_outside _ _ hne1]

theorem nodup_map_injective {α β : Type} :
    ∀ {L : List α} {f : α → β}, (L.map f).Nodup →
      ∀ a ∈ L, ∀ b ∈ L, f a = f b → a = b
  | [], _, _, _, h, _, _, _ => nomatch h
  | x :: xs, f, hnd, a, ha, b, hb, hfab => by
      have hnc := List.nodup_cons.mp hnd
      rcases List.mem_cons.mp ha with rfl | hat <;>
      rcases List.mem_cons.mp hb with rfl | hbt
      · rfl
      · exfalso; exact hnc.1 (hfab ▸ List.mem_map.mpr ⟨b, hbt, rfl⟩)
      · exfalso; exact hnc.1 (hfab.symm ▸ List.mem_map.mpr ⟨a, hat, rfl⟩)
      · exact nodup_map_injective hnc.2 a hat b hbt hfab

theorem nodup_regWireList_inj {k n : Nat} {reg : Fin k → Fin n}
    (hnd : (regWireList reg).Nodup) : Function.Injective reg :=
  fun i j hij => nodup_map_injective hnd i (List.mem_finRange i) j (List.mem_finRange j) hij

theorem regWireList_nodup_of_inj {k n : Nat} {reg : Fin k → Fin n}
    (hinj : Function.Injective reg) : (regWireList reg).Nodup := by
  unfold regWireList
  have haux : ∀ (L : List (Fin k)), L.Nodup → (L.map reg).Nodup := by
    intro L hL
    induction L with
    | nil => exact List.nodup_nil
    | cons a tl ih =>
        have hnc := List.nodup_cons.mp hL
        rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih hnc.2⟩
        obtain ⟨b, hb, hba⟩ := List.mem_map.mp hm
        exact hnc.1 (hinj hba ▸ hb)
  exact haux (List.finRange k) (List.nodup_finRange k)

private theorem nodup_single {α : Type} (a : α) : [a].Nodup := by simp

/-! #### Oblivious Catalytic-Tape Read (`obliviousReadBit`, `obliviousReadWindow`) & XOR (`obliviousXorCatBit`) -/

/-- Left neighbor index `i - 1` (clamped `none` at `0`). -/
def leftNeighborIdx (c : Nat) (i : Fin c) : Option (Fin c) :=
  if h : 0 < i.val then some ⟨i.val - 1, by omega⟩ else none

/-- Center index `i`. -/
def centerIdx (c : Nat) (i : Fin c) : Option (Fin c) := some i

/-- Right neighbor index `i + 1` (clamped `none` at `c - 1`). -/
def rightNeighborIdx (c : Nat) (i : Fin c) : Option (Fin c) :=
  if h : i.val + 1 < c then some ⟨i.val + 1, by omega⟩ else none

/-- Exact 3-bit catalytic tape window `(τ[h-1], τ[h], τ[h+1])` around `h = basisIndex head`. -/
def readWindow3 {hBits c : Nat} (head : Fin hBits → Bool) (tau : Fin c → Bool) : Fin 3 → Bool :=
  let h := (basisIndex head).val
  if hh : h < c then
    fun k => match k.val with
      | 0 => match leftNeighborIdx c ⟨h, hh⟩ with | some j => tau j | none => false
      | 1 => tau ⟨h, hh⟩
      | _ => match rightNeighborIdx c ⟨h, hh⟩ with | some j => tau j | none => false
  else fun _ => false

/-- Flip bit `flipAddr` of catalytic tape `tau` iff `flipBit = true` and `flipAddr < c`. -/
def applyFlipBit {hBits c : Nat} (tau : Fin c → Bool)
    (flipAddr : Fin hBits → Bool) (flipBit : Bool) : Fin c → Bool :=
  if flipBit then
    let idx := (basisIndex flipAddr).val
    if h : idx < c then toggleWireBit tau ⟨idx, h⟩ else tau
  else tau

theorem applyFlipBit_involutive {hBits c : Nat} (tau : Fin c → Bool)
    (flipAddr : Fin hBits → Bool) (flipBit : Bool) :
    applyFlipBit (applyFlipBit tau flipAddr flipBit) flipAddr flipBit = tau := by
  unfold applyFlipBit
  cases flipBit with
  | false => rfl
  | true =>
      simp only [↓reduceIte]
      by_cases h : (basisIndex flipAddr).val < c
      · simp only [h, ↓reduceDIte, toggleWireBit_involutive]
      · simp only [h, ↓reduceDIte]

/-- **Oblivious Single-Bit Catalytic Read (`obliviousReadBit`)**:
    Sweeps `i ∈ Fin c`, matching `addrReg == i` via `mcxCleanWires` and XORing `catReg (idxMap i)`
    into `dst`, in `≤ c * (4 * hBits + 5)` elementary `{X, CNOT, Toffoli}` gates with zero garbage. -/
def obliviousReadBit {hBits c n : Nat} (hc : c ≤ 2 ^ hBits)
    (addrReg : Fin hBits → Fin n) (catReg : Fin c → Fin n)
    (idxMap : Fin c → Option (Fin c)) (dst : Fin n) (scratch : List (Fin n)) :
    CircuitCode n :=
  (List.finRange c).flatMap (fun i =>
    match idxMap i with
    | none => []
    | some j =>
        let pat := basisBits (⟨i.val, Nat.lt_of_lt_of_le i.isLt hc⟩ : Fin (2 ^ hBits))
        mcxCleanWires ((catReg j, true) :: regMatchPattern addrReg pat) scratch dst)

theorem obliviousReadBit_toffoliOnly {hBits c n : Nat} (hc : c ≤ 2 ^ hBits)
    (addrReg : Fin hBits → Fin n) (catReg : Fin c → Fin n)
    (idxMap : Fin c → Option (Fin c)) (dst : Fin n) (scratch : List (Fin n)) :
    isToffoliOnlyCircuit (obliviousReadBit hc addrReg catReg idxMap dst scratch) := by
  apply isToffoliOnlyCircuit_flatMap
  intro i _
  cases idxMap i with
  | none => exact isToffoliOnlyCircuit_nil
  | some j => exact mcxCleanWires_toffoliOnly _ _ _

theorem obliviousReadBit_length_le {hBits c n : Nat} (hc : c ≤ 2 ^ hBits)
    (addrReg : Fin hBits → Fin n) (catReg : Fin c → Fin n)
    (idxMap : Fin c → Option (Fin c)) (dst : Fin n) (scratch : List (Fin n)) :
    (obliviousReadBit hc addrReg catReg idxMap dst scratch).length ≤ c * (4 * hBits + 5) := by
  have h := flatMap_length_le (List.finRange c)
    (fun i =>
      match idxMap i with
      | none => []
      | some j =>
          let pat := basisBits (⟨i.val, Nat.lt_of_lt_of_le i.isLt hc⟩ : Fin (2 ^ hBits))
          mcxCleanWires ((catReg j, true) :: regMatchPattern addrReg pat) scratch dst)
    (4 * hBits + 5)
    (fun i _ => by
      cases idxMap i with
      | none => simp
      | some j =>
          have h1 := mcxCleanWires_length_le_4k1
            ((catReg j, true) :: regMatchPattern addrReg
              (basisBits (⟨i.val, Nat.lt_of_lt_of_le i.isLt hc⟩ : Fin (2 ^ hBits))))
            scratch dst
          simp only [List.length_cons, regMatchPattern_length] at h1
          omega)
  simpa [obliviousReadBit] using h

/-- Exact zero-garbage semantics of `obliviousReadBit`: flips `dst` iff `addr < c` and
    `cat[idxMap addr] = true`, leaving `addrReg`, `catReg`, and all `scratch` wires untouched. -/
theorem obliviousReadBit_action {hBits c n : Nat} (hc : c ≤ 2 ^ hBits)
    (addrReg : Fin hBits → Fin n) (catReg : Fin c → Fin n)
    (idxMap : Fin c → Option (Fin c)) (dst : Fin n) (scratch : List (Fin n))
    (x : Fin n → Bool)
    (hlen : hBits + 1 ≤ scratch.length + 2)
    (hnd_addr : (regWireList addrReg ++ scratch ++ [dst]).Nodup)
    (hdisj_cat_addr : ∀ j : Fin c, ∀ k : Fin hBits, catReg j ≠ addrReg k)
    (hdisj_cat_sc : ∀ j : Fin c, ∀ s ∈ scratch, catReg j ≠ s)
    (hdisj_cat_dst : ∀ j : Fin c, catReg j ≠ dst)
    (hzero : ∀ s ∈ scratch, x s = false) :
    toffoliCircuitAction (obliviousReadBit hc addrReg catReg idxMap dst scratch) x =
      let h := (basisIndex (readRegBits addrReg x)).val
      if hh : h < c then
        match idxMap ⟨h, hh⟩ with
        | some j => if x (catReg j) then toggleWireBit x dst else x
        | none => x
      else x := by
  have hdst_ne_addr : ∀ k : Fin hBits, addrReg k ≠ dst := fun k heq =>
    (List.nodup_append.mp hnd_addr).2.2 (addrReg k)
      (List.mem_append_left scratch (by simp [regWireList])) dst List.mem_cons_self heq
  have hdst_notin_sc : dst ∉ scratch := fun hm =>
    (List.nodup_append.mp hnd_addr).2.2 dst (List.mem_append_right _ hm) dst List.mem_cons_self rfl
  let body : Fin c → CircuitCode n := fun i =>
    match idxMap i with
    | none => []
    | some j =>
        let pat := basisBits (⟨i.val, Nat.lt_of_lt_of_le i.isLt hc⟩ : Fin (2 ^ hBits))
        mcxCleanWires ((catReg j, true) :: regMatchPattern addrReg pat) scratch dst
  have hbody_step : ∀ (i : Fin c) (z : Fin n → Bool),
      (∀ s ∈ scratch, z s = false) →
      toffoliCircuitAction (body i) z =
        if (basisIndex (readRegBits addrReg z)).val = i.val then
          match idxMap i with
          | some j => if z (catReg j) then toggleWireBit z dst else z
          | none => z
        else z := by
    intro i z hz
    dsimp only [body]
    cases hm : idxMap i with
    | none => simp [toffoliCircuitAction]
    | some j =>
        let idxH : Fin (2 ^ hBits) := ⟨i.val, Nat.lt_of_lt_of_le i.isLt hc⟩
        let ctrls := (catReg j, true) :: regMatchPattern addrReg (basisBits idxH)
        have hclen : ctrls.length ≤ scratch.length + 2 := by
          simp only [ctrls, List.length_cons, regMatchPattern_length]; exact hlen
        have hcnd : (ctrls.map Prod.fst ++ scratch ++ [dst]).Nodup := by
          simp only [ctrls, List.map_cons, regMatchPattern_fst, List.cons_append]
          rw [List.nodup_cons]
          refine ⟨fun hmem => ?_, hnd_addr⟩
          rcases List.mem_append.mp hmem with hmL | hmR
          · rcases List.mem_append.mp hmL with hmA | hmS
            · obtain ⟨k, _, hk⟩ := List.mem_map.mp hmA
              exact hdisj_cat_addr j k hk.symm
            · exact hdisj_cat_sc j (catReg j) hmS rfl
          · simp only [List.mem_singleton] at hmR
            exact hdisj_cat_dst j hmR
        rw [mcxCleanWires_action_on_zero_scratch ctrls scratch dst z hclen hcnd hz]
        have hcm : ctrlsMatchWires ctrls z =
            (z (catReg j) && decide (readRegBits addrReg z = basisBits idxH)) := by
          unfold ctrlsMatchWires; simp only [ctrls, List.all_cons, beq_true]
          congr 1; exact ctrlsMatchWires_regMatchPattern addrReg (basisBits idxH) z
        rw [hcm]
        have heq_iff : (readRegBits addrReg z = basisBits idxH) ↔
            (basisIndex (readRegBits addrReg z)).val = i.val := by
          constructor
          · intro h; rw [h, basisIndex_basisBits]
          · intro h
            have hf : basisIndex (readRegBits addrReg z) = idxH := Fin.ext h
            rw [← basisBits_basisIndex (readRegBits addrReg z), hf]
        by_cases hi : (basisIndex (readRegBits addrReg z)).val = i.val
        · rw [decide_eq_true (heq_iff.mpr hi), Bool.and_true]; simp [hi]
        · rw [decide_eq_false (fun h => hi (heq_iff.mp h)), Bool.and_false]; simp [hi]
  -- Dispatch over `L = List.finRange c` using `key z := (basisIndex (readRegBits addrReg z)).val`
  let L : List (Fin c) := List.finRange c
  have hdisp : ∀ (M : List (Fin c)), M.Nodup → ∀ (z : Fin n → Bool),
      (∀ s ∈ scratch, z s = false) →
      toffoliCircuitAction (M.flatMap body) z =
        let h := (basisIndex (readRegBits addrReg z)).val
        if hh : h < c then
          if memFinBool (⟨h, hh⟩ : Fin c) M then
            match idxMap ⟨h, hh⟩ with
            | some j => if z (catReg j) then toggleWireBit z dst else z
            | none => z
          else z
        else z := by
    intro M hndM
    induction M with
    | nil => intro z _; simp [toffoliCircuitAction, memFinBool]
    | cons a tl ih =>
        intro z hz
        have hnc := List.nodup_cons.mp hndM
        simp only [List.flatMap_cons, toffoliCircuitAction_append, hbody_step a z hz]
        by_cases ha : (basisIndex (readRegBits addrReg z)).val = a.val
        · simp only [ha, ↓reduceIte]
          have hha : (basisIndex (readRegBits addrReg z)).val < c := ha ▸ a.isLt
          have hfin_eq : (⟨(basisIndex (readRegBits addrReg z)).val, hha⟩ : Fin c) = a := Fin.ext ha
          let z1 := match idxMap a with | some j => if z (catReg j) then toggleWireBit z dst else z | none => z
          have hz1_sc : ∀ s ∈ scratch, z1 s = false := fun s hs => by
            have hne : s ≠ dst := fun h => hdst_notin_sc (h ▸ hs)
            dsimp only [z1]; cases idxMap a with
            | none => exact hz s hs
            | some j => cases hc : z (catReg j) <;> simp [hc, toggleWireBit, hne, hz s hs]
          have hz1_addr : readRegBits addrReg z1 = readRegBits addrReg z := by
            funext k; dsimp only [readRegBits, z1]
            cases idxMap a with
            | none => rfl
            | some j => cases hc : z (catReg j) <;> simp [hc, toggleWireBit, hdst_ne_addr k]
          rw [ih hnc.2 z1 hz1_sc, hz1_addr]
          simp only [hha, ↓reduceDIte, hfin_eq, memFinBool_eq_false_of_not_mem hnc.1,
            memFinBool, Bool.false_eq_true, ↓reduceIte, a.isLt]
          rfl
        · simp only [ha, ↓reduceIte]
          rw [ih hnc.2 z hz]
          by_cases hh : (basisIndex (readRegBits addrReg z)).val < c
          · have hne : (⟨(basisIndex (readRegBits addrReg z)).val, hh⟩ : Fin c) ≠ a :=
              fun heq => ha (congrArg Fin.val heq)
            simp only [hh, ↓reduceDIte, memFinBool, hne, ↓reduceIte]
          · simp only [hh, ↓reduceDIte]
  unfold obliviousReadBit
  change toffoliCircuitAction (L.flatMap body) x = _
  rw [hdisp L (List.nodup_finRange c) x hzero]
  dsimp only
  by_cases hh : (basisIndex (readRegBits addrReg x)).val < c
  · simp only [hh, ↓reduceDIte, L, memFinBool_finRange, ↓reduceIte]
  · simp only [hh, ↓reduceDIte]

/-- **Oblivious 3-Bit Window Read (`obliviousReadWindow`)**:
    XORs `(τ[h-1], τ[h], τ[h+1])` into `winReg : Fin 3 → Fin n` in `≤ 3 * c * (4 * hBits + 5)` gates. -/
def obliviousReadWindow {hBits c n : Nat} (hc : c ≤ 2 ^ hBits)
    (addrReg : Fin hBits → Fin n) (catReg : Fin c → Fin n)
    (winReg : Fin 3 → Fin n) (scratch : List (Fin n)) : CircuitCode n :=
  obliviousReadBit hc addrReg catReg (leftNeighborIdx c) (winReg 0) scratch ++
  obliviousReadBit hc addrReg catReg (centerIdx c) (winReg 1) scratch ++
  obliviousReadBit hc addrReg catReg (rightNeighborIdx c) (winReg 2) scratch

theorem obliviousReadWindow_toffoliOnly {hBits c n : Nat} (hc : c ≤ 2 ^ hBits)
    (addrReg : Fin hBits → Fin n) (catReg : Fin c → Fin n)
    (winReg : Fin 3 → Fin n) (scratch : List (Fin n)) :
    isToffoliOnlyCircuit (obliviousReadWindow hc addrReg catReg winReg scratch) :=
  isToffoliOnlyCircuit_append
    (isToffoliOnlyCircuit_append (obliviousReadBit_toffoliOnly hc _ _ _ _ _)
      (obliviousReadBit_toffoliOnly hc _ _ _ _ _))
    (obliviousReadBit_toffoliOnly hc _ _ _ _ _)

theorem obliviousReadWindow_length_le {hBits c n : Nat} (hc : c ≤ 2 ^ hBits)
    (addrReg : Fin hBits → Fin n) (catReg : Fin c → Fin n)
    (winReg : Fin 3 → Fin n) (scratch : List (Fin n)) :
    (obliviousReadWindow hc addrReg catReg winReg scratch).length ≤ 3 * c * (4 * hBits + 5) := by
  simp only [obliviousReadWindow, List.length_append]
  have h0 := obliviousReadBit_length_le hc addrReg catReg (leftNeighborIdx c) (winReg 0) scratch
  have h1 := obliviousReadBit_length_le hc addrReg catReg (centerIdx c) (winReg 1) scratch
  have h2 := obliviousReadBit_length_le hc addrReg catReg (rightNeighborIdx c) (winReg 2) scratch
  have h3 : c * (4 * hBits + 5) + c * (4 * hBits + 5) + c * (4 * hBits + 5) =
      3 * c * (4 * hBits + 5) := by
    rw [Nat.mul_assoc]; omega
  omega

theorem obliviousReadWindow_action {hBits c n : Nat} (hc : c ≤ 2 ^ hBits)
    (addrReg : Fin hBits → Fin n) (catReg : Fin c → Fin n)
    (winReg : Fin 3 → Fin n) (scratch : List (Fin n))
    (x : Fin n → Bool)
    (hlen : hBits + 1 ≤ scratch.length + 2)
    (hnd_addr_sc : (regWireList addrReg ++ scratch).Nodup)
    (hwin_inj : Function.Injective winReg)
    (hdisj_win_addr : ∀ k : Fin 3, ∀ i : Fin hBits, winReg k ≠ addrReg i)
    (hdisj_win_sc : ∀ k : Fin 3, ∀ s ∈ scratch, winReg k ≠ s)
    (hdisj_cat_addr : ∀ j : Fin c, ∀ i : Fin hBits, catReg j ≠ addrReg i)
    (hdisj_cat_sc : ∀ j : Fin c, ∀ s ∈ scratch, catReg j ≠ s)
    (hdisj_cat_win : ∀ j : Fin c, ∀ k : Fin 3, catReg j ≠ winReg k)
    (hzero : ∀ s ∈ scratch, x s = false) :
    toffoliCircuitAction (obliviousReadWindow hc addrReg catReg winReg scratch) x =
      xorRegBits winReg (readWindow3 (readRegBits addrReg x) (readRegBits catReg x)) x := by
  have hnd_dst : ∀ k : Fin 3, (regWireList addrReg ++ scratch ++ [winReg k]).Nodup := fun k => by
    rw [List.nodup_append]
    refine ⟨hnd_addr_sc, nodup_single _, fun a ha b hb => ?_⟩
    simp only [List.mem_singleton] at hb; subst hb
    rcases List.mem_append.mp ha with haA | haS
    · obtain ⟨i, _, hi⟩ := List.mem_map.mp haA; exact hi ▸ (hdisj_win_addr k i).symm
    · exact (hdisj_win_sc k a haS).symm
  let w0 := readWindow3 (readRegBits addrReg x) (readRegBits catReg x) 0
  let w1 := readWindow3 (readRegBits addrReg x) (readRegBits catReg x) 1
  let w2 := readWindow3 (readRegBits addrReg x) (readRegBits catReg x) 2
  have hstep_toggle : ∀ (k : Fin 3) (b : Bool) (z : Fin n → Bool),
      readRegBits addrReg (if b then toggleWireBit z (winReg k) else z) = readRegBits addrReg z ∧
      readRegBits catReg (if b then toggleWireBit z (winReg k) else z) = readRegBits catReg z ∧
      (∀ s ∈ scratch, (if b then toggleWireBit z (winReg k) else z) s = z s) := fun k b z => by
    refine ⟨funext (fun i => ?_), funext (fun j => ?_), fun s hs => ?_⟩
    · cases b <;> simp [readRegBits, toggleWireBit, (hdisj_win_addr k i).symm]
    · cases b <;> simp [readRegBits, toggleWireBit, hdisj_cat_win j k]
    · cases b <;> simp [toggleWireBit, (hdisj_win_sc k s hs).symm]
  unfold obliviousReadWindow
  simp only [toffoliCircuitAction_append]
  -- Bit 0
  rw [obliviousReadBit_action hc addrReg catReg (leftNeighborIdx c) (winReg 0) scratch x
    hlen (hnd_dst 0) hdisj_cat_addr hdisj_cat_sc (fun j => hdisj_cat_win j 0) hzero]
  have hx1_eq :
      (let h := (basisIndex (readRegBits addrReg x)).val
       if hh : h < c then
         match leftNeighborIdx c ⟨h, hh⟩ with
         | some j => if x (catReg j) then toggleWireBit x (winReg 0) else x
         | none => x
       else x) = (if w0 then toggleWireBit x (winReg 0) else x) := by
    dsimp only [w0, readWindow3]
    by_cases hh : (basisIndex (readRegBits addrReg x)).val < c
    · simp only [hh, ↓reduceDIte]
      cases leftNeighborIdx c ⟨(basisIndex (readRegBits addrReg x)).val, hh⟩ with
      | none => rfl
      | some j => rfl
    · simp only [hh, ↓reduceDIte]; rfl
  rw [hx1_eq]
  let x1 := if w0 then toggleWireBit x (winReg 0) else x
  have h1 := hstep_toggle 0 w0 x
  -- Bit 1
  rw [obliviousReadBit_action hc addrReg catReg (centerIdx c) (winReg 1) scratch x1
    hlen (hnd_dst 1) hdisj_cat_addr hdisj_cat_sc (fun j => hdisj_cat_win j 1)
    (fun s hs => by dsimp only [x1]; rw [h1.2.2 s hs, hzero s hs])]
  have hx2_eq :
      (let h := (basisIndex (readRegBits addrReg x1)).val
       if hh : h < c then
         match centerIdx c ⟨h, hh⟩ with
         | some j => if x1 (catReg j) then toggleWireBit x1 (winReg 1) else x1
         | none => x1
       else x1) = (if w1 then toggleWireBit x1 (winReg 1) else x1) := by
    have hcat1 : ∀ j, x1 (catReg j) = x (catReg j) := fun j => congrFun h1.2.1 j
    dsimp only [w1, readWindow3, centerIdx]
    have haddr1 : readRegBits addrReg x1 = readRegBits addrReg x := h1.1
    rw [haddr1]
    by_cases hh : (basisIndex (readRegBits addrReg x)).val < c
    · simp only [hh, ↓reduceDIte, hcat1]; rfl
    · simp only [hh, ↓reduceDIte]; rfl
  rw [hx2_eq]
  let x2 := if w1 then toggleWireBit x1 (winReg 1) else x1
  have h2 := hstep_toggle 1 w1 x1
  -- Bit 2
  rw [obliviousReadBit_action hc addrReg catReg (rightNeighborIdx c) (winReg 2) scratch x2
    hlen (hnd_dst 2) hdisj_cat_addr hdisj_cat_sc (fun j => hdisj_cat_win j 2)
    (fun s hs => by dsimp only [x2]; rw [h2.2.2 s hs]; dsimp only [x1]; rw [h1.2.2 s hs, hzero s hs])]
  have hx3_eq :
      (let h := (basisIndex (readRegBits addrReg x2)).val
       if hh : h < c then
         match rightNeighborIdx c ⟨h, hh⟩ with
         | some j => if x2 (catReg j) then toggleWireBit x2 (winReg 2) else x2
         | none => x2
       else x2) = (if w2 then toggleWireBit x2 (winReg 2) else x2) := by
    have hcat2 : ∀ j, x2 (catReg j) = x (catReg j) := fun j =>
      (congrFun h2.2.1 j).trans (congrFun h1.2.1 j)
    dsimp only [w2, readWindow3]
    have haddr2 : readRegBits addrReg x2 = readRegBits addrReg x := h2.1.trans h1.1
    rw [haddr2]
    by_cases hh : (basisIndex (readRegBits addrReg x)).val < c
    · simp only [hh, ↓reduceDIte]
      cases rightNeighborIdx c ⟨(basisIndex (readRegBits addrReg x)).val, hh⟩ with
      | none => rfl
      | some j => simp only [hcat2 j]; rfl
    · simp only [hh, ↓reduceDIte]; rfl
  rw [hx3_eq]
  -- Compare wire-by-wire with `xorRegBits winReg (readWindow3 ...) x`
  funext u
  by_cases hu0 : u = winReg 0
  · subst hu0
    have h01 : winReg 0 ≠ winReg 1 := fun h => by have := hwin_inj h; cases this
    have h02 : winReg 0 ≠ winReg 2 := fun h => by have := hwin_inj h; cases this
    rw [xorRegBits_apply hwin_inj]
    change (if w2 then toggleWireBit x2 (winReg 2) else x2) (winReg 0) = xor (x (winReg 0)) w0
    dsimp only [x2, x1]
    cases w0 <;> cases w1 <;> cases w2 <;> simp [toggleWireBit, h01, h02]
  · by_cases hu1 : u = winReg 1
    · subst hu1
      have h10 : winReg 1 ≠ winReg 0 := fun h => by have := hwin_inj h; cases this
      have h12 : winReg 1 ≠ winReg 2 := fun h => by have := hwin_inj h; cases this
      rw [xorRegBits_apply hwin_inj]
      change (if w2 then toggleWireBit x2 (winReg 2) else x2) (winReg 1) = xor (x (winReg 1)) w1
      dsimp only [x2, x1]
      cases w0 <;> cases w1 <;> cases w2 <;> simp [toggleWireBit, h10, h12]
    · by_cases hu2 : u = winReg 2
      · subst hu2
        have h20 : winReg 2 ≠ winReg 0 := fun h => by have := hwin_inj h; cases this
        have h21 : winReg 2 ≠ winReg 1 := fun h => by have := hwin_inj h; cases this
        rw [xorRegBits_apply hwin_inj]
        change (if w2 then toggleWireBit x2 (winReg 2) else x2) (winReg 2) = xor (x (winReg 2)) w2
        dsimp only [x2, x1]
        cases w0 <;> cases w1 <;> cases w2 <;> simp [toggleWireBit, h20, h21]
      · have hne : ∀ k : Fin 3, winReg k ≠ u := fun k => by
          match k with
          | ⟨0, _⟩ => exact Ne.symm hu0
          | ⟨1, _⟩ => exact Ne.symm hu1
          | ⟨2, _⟩ => exact Ne.symm hu2
        rw [xorRegBits_outside _ _ hne]
        dsimp only [x2, x1]
        cases w0 <;> cases w1 <;> cases w2 <;> simp [toggleWireBit, hu0, hu1, hu2]

/-- **Oblivious Catalytic-Tape Bit XOR (`obliviousXorCatBit`)**:
    Sweeps `i ∈ Fin c`, flipping `catReg i` iff `flipBitWire = true` and `flipAddrReg == i`,
    in `≤ c * (4 * hBits + 5)` elementary `{X, CNOT, Toffoli}` gates with zero garbage. -/
def obliviousXorCatBit {hBits c n : Nat} (hc : c ≤ 2 ^ hBits)
    (flipAddrReg : Fin hBits → Fin n) (flipBitWire : Fin n)
    (catReg : Fin c → Fin n) (scratch : List (Fin n)) : CircuitCode n :=
  (List.finRange c).flatMap (fun i =>
    let pat := basisBits (⟨i.val, Nat.lt_of_lt_of_le i.isLt hc⟩ : Fin (2 ^ hBits))
    mcxCleanWires ((flipBitWire, true) :: regMatchPattern flipAddrReg pat) scratch (catReg i))

theorem obliviousXorCatBit_toffoliOnly {hBits c n : Nat} (hc : c ≤ 2 ^ hBits)
    (flipAddrReg : Fin hBits → Fin n) (flipBitWire : Fin n)
    (catReg : Fin c → Fin n) (scratch : List (Fin n)) :
    isToffoliOnlyCircuit (obliviousXorCatBit hc flipAddrReg flipBitWire catReg scratch) :=
  isToffoliOnlyCircuit_flatMap (fun _ _ => mcxCleanWires_toffoliOnly _ _ _)

theorem obliviousXorCatBit_length_le {hBits c n : Nat} (hc : c ≤ 2 ^ hBits)
    (flipAddrReg : Fin hBits → Fin n) (flipBitWire : Fin n)
    (catReg : Fin c → Fin n) (scratch : List (Fin n)) :
    (obliviousXorCatBit hc flipAddrReg flipBitWire catReg scratch).length ≤ c * (4 * hBits + 5) := by
  have h := flatMap_length_le (List.finRange c)
    (fun i =>
      let pat := basisBits (⟨i.val, Nat.lt_of_lt_of_le i.isLt hc⟩ : Fin (2 ^ hBits))
      mcxCleanWires ((flipBitWire, true) :: regMatchPattern flipAddrReg pat) scratch (catReg i))
    (4 * hBits + 5)
    (fun i _ => by
      have h1 := mcxCleanWires_length_le_4k1
        ((flipBitWire, true) :: regMatchPattern flipAddrReg
          (basisBits (⟨i.val, Nat.lt_of_lt_of_le i.isLt hc⟩ : Fin (2 ^ hBits))))
        scratch (catReg i)
      simp only [List.length_cons, regMatchPattern_length] at h1; omega)
  simpa [obliviousXorCatBit] using h

theorem obliviousXorCatBit_action {hBits c n : Nat} (hc : c ≤ 2 ^ hBits)
    (flipAddrReg : Fin hBits → Fin n) (flipBitWire : Fin n)
    (catReg : Fin c → Fin n) (scratch : List (Fin n))
    (x : Fin n → Bool)
    (hlen : hBits + 1 ≤ scratch.length + 2)
    (hnd_ctrl : (flipBitWire :: regWireList flipAddrReg ++ scratch).Nodup)
    (hcat_inj : Function.Injective catReg)
    (hdisj_cat_addr : ∀ j : Fin c, ∀ k : Fin hBits, catReg j ≠ flipAddrReg k)
    (hdisj_cat_fb : ∀ j : Fin c, catReg j ≠ flipBitWire)
    (hdisj_cat_sc : ∀ j : Fin c, ∀ s ∈ scratch, catReg j ≠ s)
    (hzero : ∀ s ∈ scratch, x s = false) :
    toffoliCircuitAction (obliviousXorCatBit hc flipAddrReg flipBitWire catReg scratch) x =
      setRegBits catReg
        (applyFlipBit (readRegBits catReg x) (readRegBits flipAddrReg x) (x flipBitWire)) x := by
  let body : Fin c → CircuitCode n := fun i =>
    let pat := basisBits (⟨i.val, Nat.lt_of_lt_of_le i.isLt hc⟩ : Fin (2 ^ hBits))
    mcxCleanWires ((flipBitWire, true) :: regMatchPattern flipAddrReg pat) scratch (catReg i)
  have hbody_step : ∀ (i : Fin c) (z : Fin n → Bool),
      (∀ s ∈ scratch, z s = false) →
      toffoliCircuitAction (body i) z =
        if z flipBitWire && decide ((basisIndex (readRegBits flipAddrReg z)).val = i.val) then
          toggleWireBit z (catReg i)
        else z := by
    intro i z hz
    dsimp only [body]
    let idxH : Fin (2 ^ hBits) := ⟨i.val, Nat.lt_of_lt_of_le i.isLt hc⟩
    let ctrls := (flipBitWire, true) :: regMatchPattern flipAddrReg (basisBits idxH)
    have hclen : ctrls.length ≤ scratch.length + 2 := by
      simp only [ctrls, List.length_cons, regMatchPattern_length]; exact hlen
    have hcnd : (ctrls.map Prod.fst ++ scratch ++ [catReg i]).Nodup := by
      have hmap : ctrls.map Prod.fst ++ scratch = flipBitWire :: regWireList flipAddrReg ++ scratch := by
        simp [ctrls, regMatchPattern_fst, regWireList]
      rw [hmap, List.nodup_append]
      refine ⟨hnd_ctrl, nodup_single _, fun a ha b hb => ?_⟩
      simp only [List.mem_singleton] at hb; subst hb
      rcases List.mem_append.mp ha with ha1 | haS
      · rcases List.mem_cons.mp ha1 with rfl | haR
        · exact (hdisj_cat_fb i).symm
        · obtain ⟨k, _, hk⟩ := List.mem_map.mp haR; exact hk ▸ (hdisj_cat_addr i k).symm
      · exact (hdisj_cat_sc i a haS).symm
    rw [mcxCleanWires_action_on_zero_scratch ctrls scratch (catReg i) z hclen hcnd hz]
    have hcm : ctrlsMatchWires ctrls z =
        (z flipBitWire && decide (readRegBits flipAddrReg z = basisBits idxH)) := by
      unfold ctrlsMatchWires; simp only [ctrls, List.all_cons, beq_true]
      congr 1; exact ctrlsMatchWires_regMatchPattern flipAddrReg (basisBits idxH) z
    have heq_iff : (readRegBits flipAddrReg z = basisBits idxH) ↔
        (basisIndex (readRegBits flipAddrReg z)).val = i.val := by
      constructor
      · intro h; rw [h, basisIndex_basisBits]
      · intro h; rw [← basisBits_basisIndex (readRegBits flipAddrReg z), show basisIndex (readRegBits flipAddrReg z) = idxH from Fin.ext h]
    rw [hcm]
    by_cases hi : (basisIndex (readRegBits flipAddrReg z)).val = i.val
    · rw [decide_eq_true (heq_iff.mpr hi), decide_eq_true hi]
    · rw [decide_eq_false (fun h => hi (heq_iff.mp h)), decide_eq_false hi]
  have hdisp : ∀ (M : List (Fin c)), M.Nodup → ∀ (z : Fin n → Bool),
      (∀ s ∈ scratch, z s = false) →
      toffoliCircuitAction (M.flatMap body) z =
        if z flipBitWire then
          let h := (basisIndex (readRegBits flipAddrReg z)).val
          if hh : h < c then
            if memFinBool (⟨h, hh⟩ : Fin c) M then toggleWireBit z (catReg ⟨h, hh⟩) else z
          else z
        else z := by
    intro M hndM
    induction M with
    | nil => intro z _; simp [toffoliCircuitAction, memFinBool]
    | cons a tl ih =>
        intro z hz
        have hnc := List.nodup_cons.mp hndM
        simp only [List.flatMap_cons, toffoliCircuitAction_append, hbody_step a z hz]
        cases hfb : z flipBitWire with
        | false =>
            simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            rw [ih hnc.2 z hz, hfb]; simp
        | true =>
            simp only [Bool.true_and]
            by_cases ha : (basisIndex (readRegBits flipAddrReg z)).val = a.val
            · rw [decide_eq_true ha]; simp only [↓reduceIte]
              have hha : (basisIndex (readRegBits flipAddrReg z)).val < c := ha ▸ a.isLt
              have hfin : (⟨(basisIndex (readRegBits flipAddrReg z)).val, hha⟩ : Fin c) = a := Fin.ext ha
              let z1 := toggleWireBit z (catReg a)
              have hz1_sc : ∀ s ∈ scratch, z1 s = false := fun s hs => by
                simp [z1, toggleWireBit, (hdisj_cat_sc a s hs).symm, hz s hs]
              have hz1_fb : z1 flipBitWire = true := by
                simp [z1, toggleWireBit, (hdisj_cat_fb a).symm, hfb]
              have hz1_addr : readRegBits flipAddrReg z1 = readRegBits flipAddrReg z :=
                funext (fun k => by simp [readRegBits, z1, toggleWireBit, (hdisj_cat_addr a k).symm])
              rw [ih hnc.2 z1 hz1_sc, hz1_fb, hz1_addr]
              simp only [↓reduceIte, hha, ↓reduceDIte, hfin, memFinBool_eq_false_of_not_mem hnc.1,
                memFinBool, Bool.false_eq_true]
              rfl
            · rw [decide_eq_false ha]; simp only [Bool.false_eq_true, ↓reduceIte]
              rw [ih hnc.2 z hz, hfb]; simp only [↓reduceIte]
              by_cases hh : (basisIndex (readRegBits flipAddrReg z)).val < c
              · have hne : (⟨(basisIndex (readRegBits flipAddrReg z)).val, hh⟩ : Fin c) ≠ a :=
                  fun h => ha (congrArg Fin.val h)
                simp only [hh, ↓reduceDIte, memFinBool, hne, ↓reduceIte]
              · simp only [hh, ↓reduceDIte]
  unfold obliviousXorCatBit
  change toffoliCircuitAction ((List.finRange c).flatMap body) x = _
  rw [hdisp (List.finRange c) (List.nodup_finRange c) x hzero]
  funext w
  unfold applyFlipBit
  cases x flipBitWire with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hm : ∃ j : Fin c, catReg j = w
      · obtain ⟨j, rfl⟩ := hm; rw [setRegBits_apply hcat_inj]; rfl
      · rw [setRegBits_outside _ _ (fun j h => hm ⟨j, h⟩)]
  | true =>
      simp only [↓reduceIte]
      by_cases hh : (basisIndex (readRegBits flipAddrReg x)).val < c
      · simp only [hh, ↓reduceDIte, memFinBool_finRange, ↓reduceIte]
        by_cases hm : ∃ j : Fin c, catReg j = w
        · obtain ⟨j, rfl⟩ := hm
          rw [setRegBits_apply hcat_inj]
          by_cases hj : j = ⟨(basisIndex (readRegBits flipAddrReg x)).val, hh⟩
          · subst hj; simp [toggleWireBit, readRegBits]
          · have hne : catReg j ≠ catReg ⟨(basisIndex (readRegBits flipAddrReg x)).val, hh⟩ :=
              fun heq => hj (hcat_inj heq)
            simp [toggleWireBit, readRegBits, hj, hne]
        · have hne : ∀ j : Fin c, catReg j ≠ w := fun j h => hm ⟨j, h⟩
          rw [setRegBits_outside _ _ hne]
          simp [toggleWireBit, (hne _).symm]
      · simp only [hh, ↓reduceDIte]
        by_cases hm : ∃ j : Fin c, catReg j = w
        · obtain ⟨j, rfl⟩ := hm; rw [setRegBits_apply hcat_inj]; rfl
        · rw [setRegBits_outside _ _ (fun j h => hm ⟨j, h⟩)]

/-! #### Local Catalytic Involution (`LocalCatInvolution`) & Zero-Garbage `compileObliviousInvolution` -/

/-- A local oblivious catalytic involution `α` on `s` clean bits + `c` catalytic bits
    (`hBits` bits of `cfg` store the catalytic head position via `headReg : QReg hBits s`).
    Satisfies Lemma 1.1(5)'s exact local involutive erasure law:
    evaluating `localStep` on the updated `(cfg', win')` reproduces `(cfg, flipAddr, flipBit)`. -/
structure LocalCatInvolution (s hBits c : Nat) where
  headReg : QReg hBits s
  localStep : (Fin s → Bool) → (Fin 3 → Bool) → (Fin s → Bool) × (Fin hBits → Bool) × Bool
  involution_local : ∀ (cfg : Fin s → Bool) (tau : Fin c → Bool),
    let head := fun j => cfg (headReg.wires j)
    let win := readWindow3 head tau
    let res := localStep cfg win
    let tau' := applyFlipBit tau res.2.1 res.2.2
    let head' := fun j => res.1 (headReg.wires j)
    let win' := readWindow3 head' tau'
    localStep res.1 win' = (cfg, res.2.1, res.2.2)

/-- Global semantic action of a `LocalCatInvolution` on `(Fin s → Bool) × (Fin c → Bool)`. -/
def evalLocalCatInvolution {s hBits c : Nat} (inv : LocalCatInvolution s hBits c)
    (st : (Fin s → Bool) × (Fin c → Bool)) : (Fin s → Bool) × (Fin c → Bool) :=
  let head := fun j => st.1 (inv.headReg.wires j)
  let win := readWindow3 head st.2
  let res := inv.localStep st.1 win
  (res.1, applyFlipBit st.2 res.2.1 res.2.2)

theorem evalLocalCatInvolution_involutive {s hBits c : Nat} (inv : LocalCatInvolution s hBits c)
    (st : (Fin s → Bool) × (Fin c → Bool)) :
    evalLocalCatInvolution inv (evalLocalCatInvolution inv st) = st := by
  rcases st with ⟨cfg, tau⟩
  dsimp only [evalLocalCatInvolution]
  rw [inv.involution_local cfg tau, applyFlipBit_involutive]

/-- Wire-register allocation for a zero-garbage oblivious catalytic step on `N` ambient qubits. -/
structure ObliviousStepRegs (N s hBits c : Nat) where
  cfg : Fin s → Fin N
  cat : Fin c → Fin N
  win : Fin 3 → Fin N
  cfgNext : Fin s → Fin N
  flipAddr : Fin hBits → Fin N
  flipBit : Fin N
  lutFlag : Fin N
  mcxScratch : List (Fin N)

def ObliviousStepRegs.allWires {N s hBits c : Nat} (R : ObliviousStepRegs N s hBits c) :
    List (Fin N) :=
  regWireList R.cfg ++ regWireList R.cat ++ regWireList R.win ++ regWireList R.cfgNext ++
  regWireList R.flipAddr ++ [R.flipBit, R.lutFlag] ++ R.mcxScratch

/-- Validity predicate for `ObliviousStepRegs`: all allocated wires are pairwise distinct and
    `mcxScratch` has at least `max (s + 1) hBits` clean scratch wires (`s + 3 ≤ len + 2`,
    `hBits + 1 ≤ len + 2`). -/
def ObliviousStepRegs.Valid {N s hBits c : Nat} (R : ObliviousStepRegs N s hBits c) : Prop :=
  R.allWires.Nodup ∧ s + 3 ≤ R.mcxScratch.length + 2 ∧ hBits + 1 ≤ R.mcxScratch.length + 2

/-- Predicate asserting all clean scratch wires of `R` are initialized to `|0⟩` (`false`). -/
def ObliviousStepRegs.ScratchZero {N s hBits c : Nat} (R : ObliviousStepRegs N s hBits c)
    (x : Fin N → Bool) : Prop :=
  (∀ k : Fin 3, x (R.win k) = false) ∧
  (∀ i : Fin s, x (R.cfgNext i) = false) ∧
  (∀ j : Fin hBits, x (R.flipAddr j) = false) ∧
  x R.flipBit = false ∧
  x R.lutFlag = false ∧
  (∀ s0 ∈ R.mcxScratch, x s0 = false)

/-- Pack `(cfg', flipAddr, flipBit)` into a single `(s + hBits + 1)`-bit vector. -/
def packLocalStepOut {s hBits : Nat}
    (res : (Fin s → Bool) × (Fin hBits → Bool) × Bool) : Fin (s + hBits + 1) → Bool :=
  joinBits (joinBits res.1 res.2.1) (fun _ : Fin 1 => res.2.2)

/-- Unpack `(cfg, win)` from a single `(s + 3)`-bit vector and apply `localStep`. -/
def packLocalStep {s hBits : Nat}
    (localStep : (Fin s → Bool) → (Fin 3 → Bool) → (Fin s → Bool) × (Fin hBits → Bool) × Bool)
    (cw : Fin (s + 3) → Bool) : Fin (s + hBits + 1) → Bool :=
  let cfg : Fin s → Bool := fun i => cw (Fin.castAdd 3 i)
  let win : Fin 3 → Bool := fun k => cw (Fin.natAdd s k)
  packLocalStepOut (localStep cfg win)

/-- Controlled version of `packLocalStep`: executes `localStep` when `en = true` and returns the
    identity step `(cfg, 0, false)` when `en = false`. -/
def packControlledLocalStep {s hBits : Nat}
    (localStep : (Fin s → Bool) → (Fin 3 → Bool) → (Fin s → Bool) × (Fin hBits → Bool) × Bool)
    (ecw : Fin (s + 3 + 1) → Bool) : Fin (s + hBits + 1) → Bool :=
  let en := ecw 0
  let cw : Fin (s + 3) → Bool := fun i => ecw i.succ
  let cfg : Fin s → Bool := fun i => cw (Fin.castAdd 3 i)
  let win : Fin 3 → Bool := fun k => cw (Fin.natAdd s k)
  if en then packLocalStepOut (localStep cfg win)
  else packLocalStepOut (cfg, fun _ => false, false)

theorem packLocalStep_joinBits {s hBits : Nat}
    (localStep : (Fin s → Bool) → (Fin 3 → Bool) → (Fin s → Bool) × (Fin hBits → Bool) × Bool)
    (cfg : Fin s → Bool) (win : Fin 3 → Bool) :
    packLocalStep localStep (joinBits cfg win) = packLocalStepOut (localStep cfg win) := by
  unfold packLocalStep
  have h1 : (fun i : Fin s => joinBits cfg win (Fin.castAdd 3 i)) = cfg :=
    funext (fun i => by simp [joinBits, i.isLt])
  have h2 : (fun k : Fin 3 => joinBits cfg win (Fin.natAdd s k)) = win :=
    funext (fun k => by
      simp only [joinBits, Fin.val_natAdd, show ¬ (s + k.val < s) by omega, ↓reduceDIte]
      congr 1; ext; dsimp only; omega)
  rw [h1, h2]

theorem packControlledLocalStep_cases {s hBits : Nat}
    (localStep : (Fin s → Bool) → (Fin 3 → Bool) → (Fin s → Bool) × (Fin hBits → Bool) × Bool)
    (en : Bool) (cfg : Fin s → Bool) (win : Fin 3 → Bool) :
    packControlledLocalStep localStep (Fin.cases en (joinBits cfg win)) =
      if en then packLocalStepOut (localStep cfg win)
      else packLocalStepOut (cfg, fun _ => false, false) := by
  unfold packControlledLocalStep
  have h1 : (fun i : Fin s => (Fin.cases en (joinBits cfg win) : Fin (s + 3 + 1) → Bool) (Fin.castAdd 3 i).succ) = cfg :=
    funext (fun i => by simp [joinBits, i.isLt])
  have h2 : (fun k : Fin 3 => (Fin.cases en (joinBits cfg win) : Fin (s + 3 + 1) → Bool) (Fin.natAdd s k).succ) = win :=
    funext (fun k => by
      simp only [Fin.cases_succ, joinBits, Fin.val_natAdd, show ¬ (s + k.val < s) by omega, ↓reduceDIte]
      congr 1; ext; dsimp only; omega)
  simp only [Fin.cases_zero]
  change (if en then packLocalStepOut (localStep
      (fun i : Fin s => (Fin.cases en (joinBits cfg win) : Fin (s + 3 + 1) → Bool) (Fin.castAdd 3 i).succ)
      (fun k : Fin 3 => (Fin.cases en (joinBits cfg win) : Fin (s + 3 + 1) → Bool) (Fin.natAdd s k).succ))
    else packLocalStepOut (
      (fun i : Fin s => (Fin.cases en (joinBits cfg win) : Fin (s + 3 + 1) → Bool) (Fin.castAdd 3 i).succ),
      fun _ => false, false)) = _
  rw [h1, h2]

/-- **Zero-Garbage Involutive `LMT00` Oblivious Catalytic Involution Compiler
    (`compileObliviousInvolution`)** — exact 8-step realization of Lemma 1.1(5):
    1. Obliviously read 3-bit window around `head(cfg)` from `cat` into `win`.
    2. Compute `(cfg', flipAddr, flipBit) = localStep(cfg, win)` into `(cfgNext, flipAddr, flipBit)`.
    3. Uncompute `win` back to `0`.
    4. Obliviously XOR `cat[flipAddr] ← cat[flipAddr] ⊕ flipBit`.
    5. Obliviously read new 3-bit window around `head(cfgNext)` from `cat` into `win`.
    6. Apply identical `localStep(cfgNext, win')` to XOR-erase `(cfg, flipAddr, flipBit)` to `0`.
    7. Uncompute `win'` back to `0`.
    8. Swap `cfg` (`0`) and `cfgNext` (`cfg'`), leaving ALL scratch wires at `0`. -/
def compileObliviousInvolution {N s hBits c : Nat} (hc : c ≤ 2 ^ hBits)
    (R : ObliviousStepRegs N s hBits c) (inv : LocalCatInvolution s hBits c) : CircuitCode N :=
  let headCfg : Fin hBits → Fin N := fun j => R.cfg (inv.headReg.wires j)
  let headNext : Fin hBits → Fin N := fun j => R.cfgNext (inv.headReg.wires j)
  let read1 := obliviousReadWindow hc headCfg R.cat R.win R.mcxScratch
  let read2 := obliviousReadWindow hc headNext R.cat R.win R.mcxScratch
  let in1 := concatReg R.cfg R.win
  let in2 := concatReg R.cfgNext R.win
  let out1 := concatReg (concatReg R.cfgNext R.flipAddr) (fun _ : Fin 1 => R.flipBit)
  let out2 := concatReg (concatReg R.cfg R.flipAddr) (fun _ : Fin 1 => R.flipBit)
  let F := packLocalStep inv.localStep
  read1 ++
  compileLutXor in1 out1 R.lutFlag R.mcxScratch F ++
  read1 ++
  obliviousXorCatBit hc R.flipAddr R.flipBit R.cat R.mcxScratch ++
  read2 ++
  compileLutXor in2 out2 R.lutFlag R.mcxScratch F ++
  read2 ++
  compileSwapReg R.cfg R.cfgNext

theorem compileObliviousInvolution_toffoliOnly {N s hBits c : Nat} (hc : c ≤ 2 ^ hBits)
    (R : ObliviousStepRegs N s hBits c) (inv : LocalCatInvolution s hBits c) :
    isToffoliOnlyCircuit (compileObliviousInvolution hc R inv) := by
  unfold compileObliviousInvolution
  exact isToffoliOnlyCircuit_append
    (isToffoliOnlyCircuit_append
      (isToffoliOnlyCircuit_append
        (isToffoliOnlyCircuit_append
          (isToffoliOnlyCircuit_append
            (isToffoliOnlyCircuit_append
              (isToffoliOnlyCircuit_append
                (obliviousReadWindow_toffoliOnly hc _ _ _ _)
                (compileLutXor_toffoliOnly _ _ _ _ _))
              (obliviousReadWindow_toffoliOnly hc _ _ _ _))
            (obliviousXorCatBit_toffoliOnly hc _ _ _ _))
          (obliviousReadWindow_toffoliOnly hc _ _ _ _))
        (compileLutXor_toffoliOnly _ _ _ _ _))
      (obliviousReadWindow_toffoliOnly hc _ _ _ _))
    (compileSwapReg_toffoliOnly _ _)

/-- **Explicit Closed-Form Polynomial Gate-Count Bound (`compileObliviousInvolution_gate_count_poly`)**:
    `length ≤ 13 * c * (4 * hBits + 5) + 16 * 2^s * (9 * s + hBits + 27) + 3 * s`
    (explicit polynomial in `S = 2^s` and `c`). -/
theorem compileObliviousInvolution_gate_count_poly {N s hBits c : Nat} (hc : c ≤ 2 ^ hBits)
    (R : ObliviousStepRegs N s hBits c) (inv : LocalCatInvolution s hBits c) :
    (compileObliviousInvolution hc R inv).length ≤
      13 * c * (4 * hBits + 5) + 16 * 2 ^ s * (9 * s + hBits + 27) + 3 * s := by
  unfold compileObliviousInvolution
  simp only [List.length_append]
  have hr1 := obliviousReadWindow_length_le hc (fun j => R.cfg (inv.headReg.wires j)) R.cat R.win R.mcxScratch
  have hr2 := obliviousReadWindow_length_le hc (fun j => R.cfgNext (inv.headReg.wires j)) R.cat R.win R.mcxScratch
  have hl1 := compileLutXor_length_le (concatReg R.cfg R.win)
    (concatReg (concatReg R.cfgNext R.flipAddr) (fun _ : Fin 1 => R.flipBit))
    R.lutFlag R.mcxScratch (packLocalStep inv.localStep)
  have hl2 := compileLutXor_length_le (concatReg R.cfgNext R.win)
    (concatReg (concatReg R.cfg R.flipAddr) (fun _ : Fin 1 => R.flipBit))
    R.lutFlag R.mcxScratch (packLocalStep inv.localStep)
  have hx := obliviousXorCatBit_length_le hc R.flipAddr R.flipBit R.cat R.mcxScratch
  have hs := compileSwapReg_length_le R.cfg R.cfgNext
  have hpow : 2 ^ (s + 3) = 8 * 2 ^ s := by
    rw [Nat.pow_add]; change 2 ^ s * 8 = 8 * 2 ^ s; exact Nat.mul_comm _ _
  have hcoef : 8 * (s + 3) + (s + hBits + 1) + 2 = 9 * s + hBits + 27 := by omega
  rw [hpow, hcoef] at hl1 hl2
  have h13 : 3 * c * (4 * hBits + 5) + 3 * c * (4 * hBits + 5) + c * (4 * hBits + 5) +
      3 * c * (4 * hBits + 5) + 3 * c * (4 * hBits + 5) = 13 * c * (4 * hBits + 5) := by
    have : 3 * c = c + c + c := by omega
    rw [Nat.mul_assoc 3 c, Nat.mul_assoc 13 c]; omega
  have h16 : 8 * 2 ^ s * (9 * s + hBits + 27) + 8 * 2 ^ s * (9 * s + hBits + 27) =
      16 * 2 ^ s * (9 * s + hBits + 27) := by
    rw [Nat.mul_assoc 8, Nat.mul_assoc 16]; omega
  omega

/-- Helper extracting pairwise distinctness of all sub-blocks from `R.allWires.Nodup`. -/
private theorem nodup_split_blocks {α : Type} {A B C D E F G : List α}
    (h : (A ++ B ++ C ++ D ++ E ++ F ++ G).Nodup) :
    A.Nodup ∧ B.Nodup ∧ C.Nodup ∧ D.Nodup ∧ E.Nodup ∧ F.Nodup ∧ G.Nodup ∧
    (∀ x ∈ A, ∀ y ∈ B, x ≠ y) ∧ (∀ x ∈ A, ∀ y ∈ C, x ≠ y) ∧ (∀ x ∈ A, ∀ y ∈ D, x ≠ y) ∧
    (∀ x ∈ A, ∀ y ∈ E, x ≠ y) ∧ (∀ x ∈ A, ∀ y ∈ F, x ≠ y) ∧ (∀ x ∈ A, ∀ y ∈ G, x ≠ y) ∧
    (∀ x ∈ B, ∀ y ∈ C, x ≠ y) ∧ (∀ x ∈ B, ∀ y ∈ D, x ≠ y) ∧ (∀ x ∈ B, ∀ y ∈ E, x ≠ y) ∧
    (∀ x ∈ B, ∀ y ∈ F, x ≠ y) ∧ (∀ x ∈ B, ∀ y ∈ G, x ≠ y) ∧
    (∀ x ∈ C, ∀ y ∈ D, x ≠ y) ∧ (∀ x ∈ C, ∀ y ∈ E, x ≠ y) ∧ (∀ x ∈ C, ∀ y ∈ F, x ≠ y) ∧
    (∀ x ∈ C, ∀ y ∈ G, x ≠ y) ∧
    (∀ x ∈ D, ∀ y ∈ E, x ≠ y) ∧ (∀ x ∈ D, ∀ y ∈ F, x ≠ y) ∧ (∀ x ∈ D, ∀ y ∈ G, x ≠ y) ∧
    (∀ x ∈ E, ∀ y ∈ F, x ≠ y) ∧ (∀ x ∈ E, ∀ y ∈ G, x ≠ y) ∧
    (∀ x ∈ F, ∀ y ∈ G, x ≠ y) := by
  have h6 := List.nodup_append.mp h
  have h5 := List.nodup_append.mp h6.1
  have h4 := List.nodup_append.mp h5.1
  have h3 := List.nodup_append.mp h4.1
  have h2 := List.nodup_append.mp h3.1
  have h1 := List.nodup_append.mp h2.1
  refine ⟨h1.1, h1.2.1, h2.2.1, h3.2.1, h4.2.1, h5.2.1, h6.2.1,
    h1.2.2,
    fun x hx y hy => h2.2.2 x (by simp [hx]) y hy,
    fun x hx y hy => h3.2.2 x (by simp [hx]) y hy,
    fun x hx y hy => h4.2.2 x (by simp [hx]) y hy,
    fun x hx y hy => h5.2.2 x (by simp [hx]) y hy,
    fun x hx y hy => h6.2.2 x (by simp [hx]) y hy,
    fun x hx y hy => h2.2.2 x (by simp [hx]) y hy,
    fun x hx y hy => h3.2.2 x (by simp [hx]) y hy,
    fun x hx y hy => h4.2.2 x (by simp [hx]) y hy,
    fun x hx y hy => h5.2.2 x (by simp [hx]) y hy,
    fun x hx y hy => h6.2.2 x (by simp [hx]) y hy,
    fun x hx y hy => h3.2.2 x (by simp [hx]) y hy,
    fun x hx y hy => h4.2.2 x (by simp [hx]) y hy,
    fun x hx y hy => h5.2.2 x (by simp [hx]) y hy,
    fun x hx y hy => h6.2.2 x (by simp [hx]) y hy,
    fun x hx y hy => h4.2.2 x (by simp [hx]) y hy,
    fun x hx y hy => h5.2.2 x (by simp [hx]) y hy,
    fun x hx y hy => h6.2.2 x (by simp [hx]) y hy,
    fun x hx y hy => h5.2.2 x (by simp [hx]) y hy,
    fun x hx y hy => h6.2.2 x (by simp [hx]) y hy,
    fun x hx y hy => h6.2.2 x (by simp [hx]) y hy⟩

/-- **Exact Zero-Garbage Action Theorem (`compileObliviousInvolution_exact_action`)**:
    Starting from any state `x` with clean scratch wires `R.ScratchZero x`,
    `compileObliviousInvolution` updates `(cfg, cat)` to `evalLocalCatInvolution inv (cfg, cat)`
    and restores every clean scratch wire back to `false` while leaving all external wires untouched. -/
theorem compileObliviousInvolution_exact_action {N s hBits c : Nat} (hc : c ≤ 2 ^ hBits)
    (R : ObliviousStepRegs N s hBits c) (hV : R.Valid)
    (inv : LocalCatInvolution s hBits c) (x : Fin N → Bool) (hZ : R.ScratchZero x) :
    let st' := evalLocalCatInvolution inv (readRegBits R.cfg x, readRegBits R.cat x)
    toffoliCircuitAction (compileObliviousInvolution hc R inv) x =
      setRegBits R.cfg st'.1 (setRegBits R.cat st'.2 x) := by
  obtain ⟨hndAll, hscS, hscH⟩ := hV
  have hB := nodup_split_blocks (A := regWireList R.cfg) (B := regWireList R.cat)
    (C := regWireList R.win) (D := regWireList R.cfgNext) (E := regWireList R.flipAddr)
    (F := [R.flipBit, R.lutFlag]) (G := R.mcxScratch) hndAll
  obtain ⟨hndCfg, hndCat, hndWin, hndNext, hndFA, hndF, hndSc,
    hCfgCat, hCfgWin, hCfgNext, hCfgFA, hCfgF, hCfgSc,
    hCatWin, hCatNext, hCatFA, hCatF, hCatSc,
    hWinNext, hWinFA, hWinF, hWinSc,
    hNextFA, hNextF, hNextSc,
    hFAF, hFASc, hFSc⟩ := hB
  have hCfgInj : Function.Injective R.cfg := nodup_regWireList_inj hndCfg
  have hCatInj : Function.Injective R.cat := nodup_regWireList_inj hndCat
  have hWinInj : Function.Injective R.win := nodup_regWireList_inj hndWin
  have hNextInj : Function.Injective R.cfgNext := nodup_regWireList_inj hndNext
  have hFAInj : Function.Injective R.flipAddr := nodup_regWireList_inj hndFA
  have hFB_ne_LF : R.flipBit ≠ R.lutFlag := by
    have h := List.nodup_cons.mp hndF; intro heq; exact h.1 (by simp [heq])
  have mCfg : ∀ i, R.cfg i ∈ regWireList R.cfg := fun i => by simp [regWireList]
  have mCat : ∀ j, R.cat j ∈ regWireList R.cat := fun j => by simp [regWireList]
  have mWin : ∀ k, R.win k ∈ regWireList R.win := fun k => by simp [regWireList]
  have mNext : ∀ i, R.cfgNext i ∈ regWireList R.cfgNext := fun i => by simp [regWireList]
  have mFA : ∀ j, R.flipAddr j ∈ regWireList R.flipAddr := fun j => by simp [regWireList]
  have mFB : R.flipBit ∈ ([R.flipBit, R.lutFlag] : List (Fin N)) := by simp
  have mLF : R.lutFlag ∈ ([R.flipBit, R.lutFlag] : List (Fin N)) := by simp
  let headCfg : Fin hBits → Fin N := fun j => R.cfg (inv.headReg.wires j)
  let headNext : Fin hBits → Fin N := fun j => R.cfgNext (inv.headReg.wires j)
  have hHeadCfgInj : Function.Injective headCfg := fun a b h => inv.headReg.inj a b (hCfgInj h)
  have hHeadNextInj : Function.Injective headNext := fun a b h => inv.headReg.inj a b (hNextInj h)
  have hndHeadCfgSc : (regWireList headCfg ++ R.mcxScratch).Nodup :=
    List.nodup_append.mpr ⟨regWireList_nodup_of_inj hHeadCfgInj, hndSc, fun a ha b hb => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha; exact hCfgSc _ (mCfg _) b hb⟩
  have hndHeadNextSc : (regWireList headNext ++ R.mcxScratch).Nodup :=
    List.nodup_append.mpr ⟨regWireList_nodup_of_inj hHeadNextInj, hndSc, fun a ha b hb => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha; exact hNextSc _ (mNext _) b hb⟩
  -- Abbreviations for semantic values
  let cfg0 := readRegBits R.cfg x
  let tau0 := readRegBits R.cat x
  let win0 := readWindow3 (fun j => cfg0 (inv.headReg.wires j)) tau0
  let res := inv.localStep cfg0 win0
  let cfg1 := res.1
  let fa1 := res.2.1
  let fb1 := res.2.2
  let tau1 := applyFlipBit tau0 fa1 fb1
  let win1 := readWindow3 (fun j => cfg1 (inv.headReg.wires j)) tau1
  have hinv_loc : inv.localStep cfg1 win1 = (cfg0, fa1, fb1) := inv.involution_local cfg0 tau0
  -- Convenience `out1`, `out2` injectivity & `in1`, `in2` `Nodup`
  let fbReg : Fin 1 → Fin N := fun _ => R.flipBit
  have hFBRegInj : Function.Injective fbReg := fun a b _ => Fin.ext (by omega)
  let out1 := concatReg (concatReg R.cfgNext R.flipAddr) fbReg
  let out2 := concatReg (concatReg R.cfg R.flipAddr) fbReg
  have hNextFA_disj : ∀ i j, R.cfgNext i ≠ R.flipAddr j := fun i j => hNextFA _ (mNext i) _ (mFA j)
  have hCfgFA_disj : ∀ i j, R.cfg i ≠ R.flipAddr j := fun i j => hCfgFA _ (mCfg i) _ (mFA j)
  have hOut1Inj : Function.Injective out1 :=
    concatReg_injective (concatReg_injective hNextInj hFAInj hNextFA_disj) hFBRegInj
      (fun a _ => by
        dsimp only [concatReg]; split
        · exact hNextF _ (mNext _) _ mFB
        · exact hFAF _ (mFA _) _ mFB)
  have hOut2Inj : Function.Injective out2 :=
    concatReg_injective (concatReg_injective hCfgInj hFAInj hCfgFA_disj) hFBRegInj
      (fun a _ => by
        dsimp only [concatReg]; split
        · exact hCfgF _ (mCfg _) _ mFB
        · exact hFAF _ (mFA _) _ mFB)
  have hndIn1 : (regWireList (concatReg R.cfg R.win) ++ R.mcxScratch ++ [R.lutFlag]).Nodup := by
    rw [regWireList_concatReg, List.nodup_append]
    refine ⟨List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hndCfg, hndWin, hCfgWin⟩, hndSc,
      fun a ha b hb => by rcases List.mem_append.mp ha with h | h; exact hCfgSc a h b hb; exact hWinSc a h b hb⟩,
      nodup_single _, fun a ha b hb => by
        simp only [List.mem_singleton] at hb; subst hb
        rcases List.mem_append.mp ha with ha1 | haS
        · rcases List.mem_append.mp ha1 with h | h; exact hCfgF a h _ mLF; exact hWinF a h _ mLF
        · exact (hFSc _ mLF a haS).symm⟩
  have hndIn2 : (regWireList (concatReg R.cfgNext R.win) ++ R.mcxScratch ++ [R.lutFlag]).Nodup := by
    rw [regWireList_concatReg, List.nodup_append]
    refine ⟨List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hndNext, hndWin, fun a ha b hb => (hWinNext b hb a ha).symm⟩, hndSc,
      fun a ha b hb => by rcases List.mem_append.mp ha with h | h; exact hNextSc a h b hb; exact hWinSc a h b hb⟩,
      nodup_single _, fun a ha b hb => by
        simp only [List.mem_singleton] at hb; subst hb
        rcases List.mem_append.mp ha with ha1 | haS
        · rcases List.mem_append.mp ha1 with h | h; exact hNextF a h _ mLF; exact hWinF a h _ mLF
        · exact (hFSc _ mLF a haS).symm⟩
  have hndFBCtrl : (R.flipBit :: regWireList R.flipAddr ++ R.mcxScratch).Nodup := by
    rw [List.cons_append, List.nodup_cons]
    refine ⟨fun hm => ?_, List.nodup_append.mpr ⟨hndFA, hndSc, hFASc⟩⟩
    rcases List.mem_append.mp hm with h1 | h2
    · exact hFAF _ h1 _ mFB rfl
    · exact hFSc _ mFB _ h2 rfl
  -- Disjointness helpers for `out1` and `out2`
  have hOut1_ne_in1 : ∀ i j, out1 j ≠ concatReg R.cfg R.win i := fun i j => by
    unfold out1 concatReg; split
    · split <;> split
      · exact (hCfgNext _ (mCfg _) _ (mNext _)).symm
      · exact (hWinNext _ (mWin _) _ (mNext _)).symm
      · exact (hCfgFA _ (mCfg _) _ (mFA _)).symm
      · exact (hWinFA _ (mWin _) _ (mFA _)).symm
    · split
      · exact (hCfgF _ (mCfg _) _ mFB).symm
      · exact (hWinF _ (mWin _) _ mFB).symm
  have hOut2_ne_in2 : ∀ i j, out2 j ≠ concatReg R.cfgNext R.win i := fun i j => by
    unfold out2 concatReg; split
    · split <;> split
      · exact hCfgNext _ (mCfg _) _ (mNext _)
      · exact hCfgWin _ (mCfg _) _ (mWin _)
      · exact (hNextFA _ (mNext _) _ (mFA _)).symm
      · exact (hWinFA _ (mWin _) _ (mFA _)).symm
    · split
      · exact (hNextF _ (mNext _) _ mFB).symm
      · exact (hWinF _ (mWin _) _ mFB).symm
  have hOut1_ne_lf : ∀ j, R.lutFlag ≠ out1 j := fun j => by
    unfold out1 concatReg; split <;> (try split)
    · exact (hNextF _ (mNext _) _ mLF).symm
    · exact (hFAF _ (mFA _) _ mLF).symm
    · exact hFB_ne_LF.symm
  have hOut2_ne_lf : ∀ j, R.lutFlag ≠ out2 j := fun j => by
    unfold out2 concatReg; split <;> (try split)
    · exact (hCfgF _ (mCfg _) _ mLF).symm
    · exact (hFAF _ (mFA _) _ mLF).symm
    · exact hFB_ne_LF.symm
  have hOut1_ne_sc : ∀ s0 ∈ R.mcxScratch, ∀ j, out1 j ≠ s0 := fun s0 hs0 j => by
    unfold out1 concatReg; split <;> (try split)
    · exact hNextSc _ (mNext _) s0 hs0
    · exact hFASc _ (mFA _) s0 hs0
    · exact hFSc _ mFB s0 hs0
  have hOut2_ne_sc : ∀ s0 ∈ R.mcxScratch, ∀ j, out2 j ≠ s0 := fun s0 hs0 j => by
    unfold out2 concatReg; split <;> (try split)
    · exact hCfgSc _ (mCfg _) s0 hs0
    · exact hFASc _ (mFA _) s0 hs0
    · exact hFSc _ mFB s0 hs0
  -- Execute all 8 steps.
  dsimp only
  unfold compileObliviousInvolution
  simp only [toffoliCircuitAction_append]
  -- Step 1: read `win0`
  rw [obliviousReadWindow_action hc headCfg R.cat R.win R.mcxScratch x hscH hndHeadCfgSc hWinInj
    (fun k i => (hCfgWin _ (mCfg _) _ (mWin k)).symm)
    (fun k s0 hs0 => hWinSc _ (mWin k) s0 hs0)
    (fun j i => (hCfgCat _ (mCfg _) _ (mCat j)).symm)
    (fun j s0 hs0 => hCatSc _ (mCat j) s0 hs0)
    (fun j k => hCatWin _ (mCat j) _ (mWin k)) hZ.2.2.2.2.2]
  have hwin0_eq : readWindow3 (readRegBits headCfg x) (readRegBits R.cat x) = win0 := rfl
  rw [hwin0_eq, xorRegBits_eq_setRegBits_of_zero win0 x hZ.1]
  let x1 := setRegBits R.win win0 x
  -- Step 2: compute `(cfg1, fa1, fb1)` into `out1`
  have hx1_lf : x1 R.lutFlag = false := by
    dsimp only [x1]; rw [setRegBits_outside _ _ (fun k => hWinF _ (mWin k) _ mLF), hZ.2.2.2.2.1]
  have hx1_sc : ∀ s0 ∈ R.mcxScratch, x1 s0 = false := fun s0 hs0 => by
    dsimp only [x1]; rw [setRegBits_outside _ _ (fun k => hWinSc _ (mWin k) s0 hs0), hZ.2.2.2.2.2 s0 hs0]
  rw [compileLutXor_action (concatReg R.cfg R.win) out1 R.lutFlag R.mcxScratch
    (packLocalStep inv.localStep) x1 hscS hndIn1 hOut1Inj hOut1_ne_in1 hOut1_ne_lf hOut1_ne_sc hx1_lf hx1_sc]
  have hx1_in1 : readRegBits (concatReg R.cfg R.win) x1 = joinBits cfg0 win0 := by
    rw [readRegBits_concatReg]
    congr 1
    · exact readRegBits_setRegBits_disjoint (fun i k => (hCfgWin _ (mCfg i) _ (mWin k)).symm) win0 x
    · exact readRegBits_setRegBits hWinInj win0 x
  rw [hx1_in1, packLocalStep_joinBits]
  have hx1_out1_zero : ∀ j, x1 (out1 j) = false := fun j => by
    dsimp only [x1, out1, concatReg]; split
    · split
      · rw [setRegBits_outside _ _ (fun k => hWinNext _ (mWin k) _ (mNext _))]; exact hZ.2.1 _
      · rw [setRegBits_outside _ _ (fun k => hWinFA _ (mWin k) _ (mFA _))]; exact hZ.2.2.1 _
    · rw [setRegBits_outside _ _ (fun k => hWinF _ (mWin k) _ mFB)]; exact hZ.2.2.2.1
  rw [xorRegBits_eq_setRegBits_of_zero _ x1 hx1_out1_zero]
  let x2 := setRegBits out1 (packLocalStepOut res) x1
  -- Step 3: uncompute `win0`
  have hx2_sc : ∀ s0 ∈ R.mcxScratch, x2 s0 = false := fun s0 hs0 => by
    dsimp only [x2]; rw [setRegBits_outside _ _ (fun j => hOut1_ne_sc s0 hs0 j), hx1_sc s0 hs0]
  rw [obliviousReadWindow_action hc headCfg R.cat R.win R.mcxScratch x2 hscH hndHeadCfgSc hWinInj
    (fun k i => (hCfgWin _ (mCfg _) _ (mWin k)).symm)
    (fun k s0 hs0 => hWinSc _ (mWin k) s0 hs0)
    (fun j i => (hCfgCat _ (mCfg _) _ (mCat j)).symm)
    (fun j s0 hs0 => hCatSc _ (mCat j) s0 hs0)
    (fun j k => hCatWin _ (mCat j) _ (mWin k)) hx2_sc]
  have hx2_head : readRegBits headCfg x2 = fun j => cfg0 (inv.headReg.wires j) := by
    funext j; dsimp only [readRegBits, headCfg, x2, x1]
    rw [setRegBits_outside _ _ (fun l => by
          unfold out1 concatReg; split
          · split; exact (hCfgNext _ (mCfg _) _ (mNext _)).symm; exact (hCfgFA _ (mCfg _) _ (mFA _)).symm
          · exact (hCfgF _ (mCfg _) _ mFB).symm),
      setRegBits_outside _ _ (fun k => (hCfgWin _ (mCfg _) _ (mWin k)).symm)]
    rfl
  have hx2_cat : readRegBits R.cat x2 = tau0 := by
    funext j; dsimp only [readRegBits, x2, x1]
    rw [setRegBits_outside _ _ (fun l => by
          unfold out1 concatReg; split
          · split; exact (hCatNext _ (mCat j) _ (mNext _)).symm; exact (hCatFA _ (mCat j) _ (mFA _)).symm
          · exact (hCatF _ (mCat j) _ mFB).symm),
      setRegBits_outside _ _ (fun k => (hCatWin _ (mCat j) _ (mWin k)).symm)]
    rfl
  have hx2_win : ∀ k : Fin 3, x2 (R.win k) = win0 k := fun k => by
    dsimp only [x2, x1]
    rw [setRegBits_outside _ _ (fun l => by
          unfold out1 concatReg; split
          · split; exact (hWinNext _ (mWin k) _ (mNext _)).symm; exact (hWinFA _ (mWin k) _ (mFA _)).symm
          · exact (hWinF _ (mWin k) _ mFB).symm),
      setRegBits_apply hWinInj]
  rw [hx2_head, hx2_cat, show readWindow3 (fun j => cfg0 (inv.headReg.wires j)) tau0 = win0 from rfl,
    xorRegBits_eq_zero_of_eq win0 x2 hx2_win]
  let x3 := setRegBits R.win (fun _ => false) x2
  -- Step 4: flip `cat[fa1] ^= fb1`
  have hx3_sc : ∀ s0 ∈ R.mcxScratch, x3 s0 = false := fun s0 hs0 => by
    dsimp only [x3]; rw [setRegBits_outside _ _ (fun k => hWinSc _ (mWin k) s0 hs0), hx2_sc s0 hs0]
  rw [obliviousXorCatBit_action hc R.flipAddr R.flipBit R.cat R.mcxScratch x3 hscH hndFBCtrl hCatInj
    (fun j k => hCatFA _ (mCat j) _ (mFA k))
    (fun j => hCatF _ (mCat j) _ mFB)
    (fun j s0 hs0 => hCatSc _ (mCat j) s0 hs0) hx3_sc]
  have hx3_cat : readRegBits R.cat x3 = tau0 := by
    rw [readRegBits_setRegBits_disjoint (fun j k => (hCatWin _ (mCat j) _ (mWin k)).symm), hx2_cat]
  have hx3_fa : readRegBits R.flipAddr x3 = fa1 := by
    funext j; dsimp only [readRegBits, x3, x2]
    rw [setRegBits_outside _ _ (fun k => hWinFA _ (mWin k) _ (mFA j))]
    have hidx : out1 (Fin.castAdd 1 (Fin.natAdd s j)) = R.flipAddr j := by
      simp only [out1, concatReg, Fin.val_castAdd, Fin.val_natAdd,
        show s + j.val < s + hBits by omega, show ¬ (s + j.val < s) by omega, ↓reduceDIte]
      congr 1; ext; dsimp only; omega
    rw [← hidx, setRegBits_apply hOut1Inj]
    simp only [packLocalStepOut, joinBits, Fin.val_castAdd, Fin.val_natAdd,
      show s + j.val < s + hBits by omega, show ¬ (s + j.val < s) by omega, ↓reduceDIte]
    exact congrArg res.2.1 (Fin.ext (by dsimp only; omega))
  have hx3_fb : x3 R.flipBit = fb1 := by
    dsimp only [x3, x2]
    rw [setRegBits_outside _ _ (fun k => hWinF _ (mWin k) _ mFB)]
    have hidx : out1 (Fin.natAdd (s + hBits) (0 : Fin 1)) = R.flipBit := by
      simp only [out1, concatReg, Fin.val_natAdd, Fin.val_zero,
        show ¬ (s + hBits + 0 < s + hBits) by omega, ↓reduceDIte]; rfl
    rw [← hidx, setRegBits_apply hOut1Inj]
    simp only [packLocalStepOut, joinBits, Fin.val_natAdd, Fin.val_zero,
      show ¬ (s + hBits + 0 < s + hBits) by omega, ↓reduceDIte]; rfl
  rw [hx3_cat, hx3_fa, hx3_fb]
  let x4 := setRegBits R.cat tau1 x3
  -- Step 5: read `win1` around `head(cfgNext)` from `cat` (`tau1`)
  have hx4_sc : ∀ s0 ∈ R.mcxScratch, x4 s0 = false := fun s0 hs0 => by
    dsimp only [x4]; rw [setRegBits_outside _ _ (fun j => hCatSc _ (mCat j) s0 hs0), hx3_sc s0 hs0]
  rw [obliviousReadWindow_action hc headNext R.cat R.win R.mcxScratch x4 hscH hndHeadNextSc hWinInj
    (fun k i => hWinNext _ (mWin k) _ (mNext _))
    (fun k s0 hs0 => hWinSc _ (mWin k) s0 hs0)
    (fun j i => hCatNext _ (mCat j) _ (mNext _))
    (fun j s0 hs0 => hCatSc _ (mCat j) s0 hs0)
    (fun j k => hCatWin _ (mCat j) _ (mWin k)) hx4_sc]
  have hx4_next : readRegBits R.cfgNext x4 = cfg1 := by
    funext i; dsimp only [readRegBits, x4, x3, x2]
    rw [setRegBits_outside _ _ (fun j => hCatNext _ (mCat j) _ (mNext i)),
      setRegBits_outside _ _ (fun k => hWinNext _ (mWin k) _ (mNext i))]
    have hidx : out1 (Fin.castAdd 1 (Fin.castAdd hBits i)) = R.cfgNext i := by
      simp [out1, concatReg, i.isLt, show i.val < s + hBits by omega]
    rw [← hidx, setRegBits_apply hOut1Inj]
    simp [packLocalStepOut, joinBits, i.isLt, show i.val < s + hBits by omega]; rfl
  have hx4_headNext : readRegBits headNext x4 = fun j => cfg1 (inv.headReg.wires j) :=
    funext (fun j => congrFun hx4_next (inv.headReg.wires j))
  have hx4_cat : readRegBits R.cat x4 = tau1 := readRegBits_setRegBits hCatInj tau1 x3
  have hx4_win0 : ∀ k : Fin 3, x4 (R.win k) = false := fun k => by
    dsimp only [x4, x3]
    rw [setRegBits_outside _ _ (fun j => hCatWin _ (mCat j) _ (mWin k)), setRegBits_apply hWinInj]
  rw [hx4_headNext, hx4_cat, show readWindow3 (fun j => cfg1 (inv.headReg.wires j)) tau1 = win1 from rfl,
    xorRegBits_eq_setRegBits_of_zero win1 x4 hx4_win0]
  let x5 := setRegBits R.win win1 x4
  -- Step 6: erase `(cfg, flipAddr, flipBit)` using `inv.involution_local`.
  have hx5_lf : x5 R.lutFlag = false := by
    dsimp only [x5, x4, x3, x2]
    rw [setRegBits_outside _ _ (fun k => hWinF _ (mWin k) _ mLF),
      setRegBits_outside _ _ (fun j => hCatF _ (mCat j) _ mLF),
      setRegBits_outside _ _ (fun k => hWinF _ (mWin k) _ mLF),
      setRegBits_outside _ _ (fun l => (hOut1_ne_lf l).symm), hx1_lf]
  have hx5_sc : ∀ s0 ∈ R.mcxScratch, x5 s0 = false := fun s0 hs0 => by
    dsimp only [x5]; rw [setRegBits_outside _ _ (fun k => hWinSc _ (mWin k) s0 hs0), hx4_sc s0 hs0]
  rw [compileLutXor_action (concatReg R.cfgNext R.win) out2 R.lutFlag R.mcxScratch
    (packLocalStep inv.localStep) x5 hscS hndIn2 hOut2Inj hOut2_ne_in2 hOut2_ne_lf hOut2_ne_sc hx5_lf hx5_sc]
  have hx5_in2 : readRegBits (concatReg R.cfgNext R.win) x5 = joinBits cfg1 win1 := by
    rw [readRegBits_concatReg]
    congr 1
    · rw [readRegBits_setRegBits_disjoint (fun i k => hWinNext _ (mWin k) _ (mNext i)), hx4_next]
    · exact readRegBits_setRegBits hWinInj win1 x4
  rw [hx5_in2, packLocalStep_joinBits, hinv_loc]
  have hx5_out2_eq : ∀ j, x5 (out2 j) = packLocalStepOut (cfg0, fa1, fb1) j := fun j => by
    dsimp only [out2, concatReg, packLocalStepOut, joinBits]
    by_cases h1 : j.val < s + hBits
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : j.val < s
      · simp only [h2, ↓reduceDIte, x5, x4, x3, x2, x1]
        rw [setRegBits_outside _ _ (fun k => (hCfgWin _ (mCfg _) _ (mWin k)).symm),
          setRegBits_outside _ _ (fun l => (hCfgCat _ (mCfg _) _ (mCat l)).symm),
          setRegBits_outside _ _ (fun k => (hCfgWin _ (mCfg _) _ (mWin k)).symm),
          setRegBits_outside _ _ (fun l => by
            unfold out1 concatReg; split
            · split; exact (hCfgNext _ (mCfg _) _ (mNext _)).symm; exact (hCfgFA _ (mCfg _) _ (mFA _)).symm
            · exact (hCfgF _ (mCfg _) _ mFB).symm),
          setRegBits_outside _ _ (fun k => (hCfgWin _ (mCfg _) _ (mWin k)).symm)]
        rfl
      · simp only [h2, ↓reduceDIte, x5, x4]
        rw [setRegBits_outside _ _ (fun k => hWinFA _ (mWin k) _ (mFA _)),
          setRegBits_outside _ _ (fun l => hCatFA _ (mCat l) _ (mFA _))]
        exact congrFun hx3_fa ⟨j.val - s, by omega⟩
    · simp only [h1, ↓reduceDIte, x5, x4]
      rw [setRegBits_outside _ _ (fun k => hWinF _ (mWin k) _ mFB),
        setRegBits_outside _ _ (fun l => hCatF _ (mCat l) _ mFB)]
      exact hx3_fb
  rw [xorRegBits_eq_zero_of_eq _ x5 hx5_out2_eq]
  let x6 := setRegBits out2 (fun _ => false) x5
  -- Step 7: uncompute `win1`
  have hx6_sc : ∀ s0 ∈ R.mcxScratch, x6 s0 = false := fun s0 hs0 => by
    dsimp only [x6]; rw [setRegBits_outside _ _ (fun j => hOut2_ne_sc s0 hs0 j), hx5_sc s0 hs0]
  rw [obliviousReadWindow_action hc headNext R.cat R.win R.mcxScratch x6 hscH hndHeadNextSc hWinInj
    (fun k i => hWinNext _ (mWin k) _ (mNext _))
    (fun k s0 hs0 => hWinSc _ (mWin k) s0 hs0)
    (fun j i => hCatNext _ (mCat j) _ (mNext _))
    (fun j s0 hs0 => hCatSc _ (mCat j) s0 hs0)
    (fun j k => hCatWin _ (mCat j) _ (mWin k)) hx6_sc]
  have hx6_next : readRegBits R.cfgNext x6 = cfg1 := by
    funext i; dsimp only [readRegBits, x6, x5]
    rw [setRegBits_outside _ _ (fun l => by
          unfold out2 concatReg; split
          · split; exact hCfgNext _ (mCfg _) _ (mNext i); exact (hNextFA _ (mNext i) _ (mFA _)).symm
          · exact (hNextF _ (mNext i) _ mFB).symm),
      setRegBits_outside _ _ (fun k => hWinNext _ (mWin k) _ (mNext i))]
    exact congrFun hx4_next i
  have hx6_headNext : readRegBits headNext x6 = fun j => cfg1 (inv.headReg.wires j) :=
    funext (fun j => congrFun hx6_next (inv.headReg.wires j))
  have hx6_cat : readRegBits R.cat x6 = tau1 := by
    funext j; dsimp only [readRegBits, x6, x5]
    rw [setRegBits_outside _ _ (fun l => by
          unfold out2 concatReg; split
          · split; exact (hCfgCat _ (mCfg _) _ (mCat j)); exact (hCatFA _ (mCat j) _ (mFA _)).symm
          · exact (hCatF _ (mCat j) _ mFB).symm),
      setRegBits_outside _ _ (fun k => (hCatWin _ (mCat j) _ (mWin k)).symm)]
    exact congrFun hx4_cat j
  have hx6_win : ∀ k : Fin 3, x6 (R.win k) = win1 k := fun k => by
    dsimp only [x6, x5]
    rw [setRegBits_outside _ _ (fun l => by
          unfold out2 concatReg; split
          · split; exact hCfgWin _ (mCfg _) _ (mWin k); exact (hWinFA _ (mWin k) _ (mFA _)).symm
          · exact (hWinF _ (mWin k) _ mFB).symm),
      setRegBits_apply hWinInj]
  rw [hx6_headNext, hx6_cat, show readWindow3 (fun j => cfg1 (inv.headReg.wires j)) tau1 = win1 from rfl,
    xorRegBits_eq_zero_of_eq win1 x6 hx6_win]
  let x7 := setRegBits R.win (fun _ => false) x6
  -- Step 8: swap `R.cfg` (`0`) and `R.cfgNext` (`cfg1`).
  rw [compileSwapReg_action R.cfg R.cfgNext hCfgInj hNextInj (fun i j => hCfgNext _ (mCfg i) _ (mNext j))]
  have hx7_next : readRegBits R.cfgNext x7 = cfg1 := by
    rw [readRegBits_setRegBits_disjoint (fun i k => hWinNext _ (mWin k) _ (mNext i)), hx6_next]
  have hx7_cfg : readRegBits R.cfg x7 = fun _ => false := by
    funext i; dsimp only [readRegBits, x7, x6]
    rw [setRegBits_outside _ _ (fun k => (hCfgWin _ (mCfg i) _ (mWin k)).symm)]
    have hidx : out2 (Fin.castAdd 1 (Fin.castAdd hBits i)) = R.cfg i := by
      simp [out2, concatReg, i.isLt, show i.val < s + hBits by omega]
    rw [← hidx, setRegBits_apply hOut2Inj]
  rw [hx7_next, hx7_cfg]
  -- Wire-by-wire equality with `setRegBits R.cfg cfg1 (setRegBits R.cat tau1 x)`.
  funext w
  by_cases hmw : ∃ i : Fin s, R.cfg i = w
  · obtain ⟨i, rfl⟩ := hmw
    rw [setRegBits_apply hCfgInj, setRegBits_apply hCfgInj]; rfl
  · have hneCfg : ∀ i, R.cfg i ≠ w := fun i h => hmw ⟨i, h⟩
    rw [setRegBits_outside _ _ hneCfg, setRegBits_outside _ _ hneCfg]
    by_cases hmn : ∃ i : Fin s, R.cfgNext i = w
    · obtain ⟨i, rfl⟩ := hmn
      rw [setRegBits_apply hNextInj, setRegBits_outside _ _ (fun j => hCatNext _ (mCat j) _ (mNext i)),
        hZ.2.1 i]
    · have hneNext : ∀ i, R.cfgNext i ≠ w := fun i h => hmn ⟨i, h⟩
      rw [setRegBits_outside _ _ hneNext]
      by_cases hmc : ∃ j : Fin c, R.cat j = w
      · obtain ⟨j, rfl⟩ := hmc
        rw [setRegBits_apply hCatInj, setRegBits_outside _ _ (fun k => (hCatWin _ (mCat j) _ (mWin k)).symm)]
        exact congrFun hx6_cat j
      · have hneCat : ∀ j, R.cat j ≠ w := fun j h => hmc ⟨j, h⟩
        rw [setRegBits_outside _ _ hneCat]
        by_cases hmwin : ∃ k : Fin 3, R.win k = w
        · obtain ⟨k, rfl⟩ := hmwin
          rw [setRegBits_apply hWinInj, hZ.1 k]
        · have hneWin : ∀ k, R.win k ≠ w := fun k h => hmwin ⟨k, h⟩
          rw [setRegBits_outside _ _ hneWin]
          dsimp only [x6]
          by_cases hmfa : ∃ j : Fin hBits, R.flipAddr j = w
          · obtain ⟨j, rfl⟩ := hmfa
            have hidx : out2 (Fin.castAdd 1 (Fin.natAdd s j)) = R.flipAddr j := by
              simp only [out2, concatReg, Fin.val_castAdd, Fin.val_natAdd,
                show s + j.val < s + hBits by omega, show ¬ (s + j.val < s) by omega, ↓reduceDIte]
              congr 1; ext; dsimp only; omega
            rw [← hidx, setRegBits_apply hOut2Inj, hidx, hZ.2.2.1 j]
          · have hneFA : ∀ j, R.flipAddr j ≠ w := fun j h => hmfa ⟨j, h⟩
            by_cases hmfb : w = R.flipBit
            · subst hmfb
              have hidx : out2 (Fin.natAdd (s + hBits) (0 : Fin 1)) = R.flipBit := by
                simp only [out2, concatReg, Fin.val_natAdd, Fin.val_zero,
                  show ¬ (s + hBits + 0 < s + hBits) by omega, ↓reduceDIte]; rfl
              rw [← hidx, setRegBits_apply hOut2Inj, hidx, hZ.2.2.2.1]
            · have hneOut2 : ∀ l, out2 l ≠ w := fun l => by
                unfold out2 concatReg; split
                · split; exact hneCfg _; exact hneFA _
                · exact Ne.symm hmfb
              have hneOut1 : ∀ l, out1 l ≠ w := fun l => by
                unfold out1 concatReg; split
                · split; exact hneNext _; exact hneFA _
                · exact Ne.symm hmfb
              dsimp only [x5, x4, x3, x2, x1]
              rw [setRegBits_outside _ _ hneOut2, setRegBits_outside _ _ hneWin,
                setRegBits_outside _ _ hneCat, setRegBits_outside _ _ hneWin,
                setRegBits_outside _ _ hneOut1, setRegBits_outside _ _ hneWin]

/-- **Controlled Oblivious Involution Compiler (`compileControlledObliviousInvolution`)**:
    Applies `evalLocalCatInvolution inv` iff `en = true` (leaving `(cfg, cat)` unchanged when
    `en = false`), restoring all clean scratch wires to `false`, in
    `≤ 13 * c * (4 * hBits + 5) + 32 * 2^s * (9 * s + hBits + 35) + 3 * s` gates. -/
def compileControlledObliviousInvolution {N s hBits c : Nat} (hc : c ≤ 2 ^ hBits)
    (en : Fin N) (R : ObliviousStepRegs N s hBits c) (inv : LocalCatInvolution s hBits c) :
    CircuitCode N :=
  let headCfg : Fin hBits → Fin N := fun j => R.cfg (inv.headReg.wires j)
  let headNext : Fin hBits → Fin N := fun j => R.cfgNext (inv.headReg.wires j)
  let read1 := obliviousReadWindow hc headCfg R.cat R.win R.mcxScratch
  let read2 := obliviousReadWindow hc headNext R.cat R.win R.mcxScratch
  let in1 := consReg en (concatReg R.cfg R.win)
  let in2 := consReg en (concatReg R.cfgNext R.win)
  let out1 := concatReg (concatReg R.cfgNext R.flipAddr) (fun _ : Fin 1 => R.flipBit)
  let out2 := concatReg (concatReg R.cfg R.flipAddr) (fun _ : Fin 1 => R.flipBit)
  let F := packControlledLocalStep inv.localStep
  read1 ++
  compileLutXor in1 out1 R.lutFlag R.mcxScratch F ++
  read1 ++
  obliviousXorCatBit hc R.flipAddr R.flipBit R.cat R.mcxScratch ++
  read2 ++
  compileLutXor in2 out2 R.lutFlag R.mcxScratch F ++
  read2 ++
  compileSwapReg R.cfg R.cfgNext

theorem compileControlledObliviousInvolution_toffoliOnly {N s hBits c : Nat} (hc : c ≤ 2 ^ hBits)
    (en : Fin N) (R : ObliviousStepRegs N s hBits c) (inv : LocalCatInvolution s hBits c) :
    isToffoliOnlyCircuit (compileControlledObliviousInvolution hc en R inv) := by
  unfold compileControlledObliviousInvolution
  exact isToffoliOnlyCircuit_append
    (isToffoliOnlyCircuit_append
      (isToffoliOnlyCircuit_append
        (isToffoliOnlyCircuit_append
          (isToffoliOnlyCircuit_append
            (isToffoliOnlyCircuit_append
              (isToffoliOnlyCircuit_append
                (obliviousReadWindow_toffoliOnly hc _ _ _ _)
                (compileLutXor_toffoliOnly _ _ _ _ _))
              (obliviousReadWindow_toffoliOnly hc _ _ _ _))
            (obliviousXorCatBit_toffoliOnly hc _ _ _ _))
          (obliviousReadWindow_toffoliOnly hc _ _ _ _))
        (compileLutXor_toffoliOnly _ _ _ _ _))
      (obliviousReadWindow_toffoliOnly hc _ _ _ _))
    (compileSwapReg_toffoliOnly _ _)

theorem compileControlledObliviousInvolution_length_le {N s hBits c : Nat} (hc : c ≤ 2 ^ hBits)
    (en : Fin N) (R : ObliviousStepRegs N s hBits c) (inv : LocalCatInvolution s hBits c) :
    (compileControlledObliviousInvolution hc en R inv).length ≤
      13 * c * (4 * hBits + 5) + 32 * 2 ^ s * (9 * s + hBits + 35) + 3 * s := by
  unfold compileControlledObliviousInvolution
  simp only [List.length_append]
  have hr1 := obliviousReadWindow_length_le hc (fun j => R.cfg (inv.headReg.wires j)) R.cat R.win R.mcxScratch
  have hr2 := obliviousReadWindow_length_le hc (fun j => R.cfgNext (inv.headReg.wires j)) R.cat R.win R.mcxScratch
  have hl1 := compileLutXor_length_le (consReg en (concatReg R.cfg R.win))
    (concatReg (concatReg R.cfgNext R.flipAddr) (fun _ : Fin 1 => R.flipBit))
    R.lutFlag R.mcxScratch (packControlledLocalStep inv.localStep)
  have hl2 := compileLutXor_length_le (consReg en (concatReg R.cfgNext R.win))
    (concatReg (concatReg R.cfg R.flipAddr) (fun _ : Fin 1 => R.flipBit))
    R.lutFlag R.mcxScratch (packControlledLocalStep inv.localStep)
  have hx := obliviousXorCatBit_length_le hc R.flipAddr R.flipBit R.cat R.mcxScratch
  have hs := compileSwapReg_length_le R.cfg R.cfgNext
  have hpow : 2 ^ (s + 3 + 1) = 16 * 2 ^ s := by
    rw [Nat.pow_succ, Nat.pow_add]; change 2 ^ s * 8 * 2 = 16 * 2 ^ s; omega
  have hcoef : 8 * (s + 3 + 1) + (s + hBits + 1) + 2 = 9 * s + hBits + 35 := by omega
  rw [hpow, hcoef] at hl1 hl2
  have h13 : 3 * c * (4 * hBits + 5) + 3 * c * (4 * hBits + 5) + c * (4 * hBits + 5) +
      3 * c * (4 * hBits + 5) + 3 * c * (4 * hBits + 5) = 13 * c * (4 * hBits + 5) := by
    rw [Nat.mul_assoc 3 c, Nat.mul_assoc 13 c]; omega
  have h32 : 16 * 2 ^ s * (9 * s + hBits + 35) + 16 * 2 ^ s * (9 * s + hBits + 35) =
      32 * 2 ^ s * (9 * s + hBits + 35) := by
    rw [Nat.mul_assoc 16, Nat.mul_assoc 32]; omega
  omega

theorem compileControlledObliviousInvolution_exact_action {N s hBits c : Nat} (hc : c ≤ 2 ^ hBits)
    (en : Fin N) (R : ObliviousStepRegs N s hBits c) (hV : R.Valid)
    (hen_notin : en ∉ R.allWires) (hscEn : s + 4 ≤ R.mcxScratch.length + 2)
    (inv : LocalCatInvolution s hBits c) (x : Fin N → Bool) (hZ : R.ScratchZero x) :
    let st' := if x en then evalLocalCatInvolution inv (readRegBits R.cfg x, readRegBits R.cat x)
               else (readRegBits R.cfg x, readRegBits R.cat x)
    toffoliCircuitAction (compileControlledObliviousInvolution hc en R inv) x =
      setRegBits R.cfg st'.1 (setRegBits R.cat st'.2 x) := by
  obtain ⟨hndAll, _, hscH⟩ := hV
  have hB := nodup_split_blocks (A := regWireList R.cfg) (B := regWireList R.cat)
    (C := regWireList R.win) (D := regWireList R.cfgNext) (E := regWireList R.flipAddr)
    (F := [R.flipBit, R.lutFlag]) (G := R.mcxScratch) hndAll
  obtain ⟨hndCfg, hndCat, hndWin, hndNext, hndFA, hndF, hndSc,
    hCfgCat, hCfgWin, hCfgNext, hCfgFA, hCfgF, hCfgSc,
    hCatWin, hCatNext, hCatFA, hCatF, hCatSc,
    hWinNext, hWinFA, hWinF, hWinSc,
    hNextFA, hNextF, hNextSc,
    hFAF, hFASc, hFSc⟩ := hB
  have hCfgInj : Function.Injective R.cfg := nodup_regWireList_inj hndCfg
  have hCatInj : Function.Injective R.cat := nodup_regWireList_inj hndCat
  have hWinInj : Function.Injective R.win := nodup_regWireList_inj hndWin
  have hNextInj : Function.Injective R.cfgNext := nodup_regWireList_inj hndNext
  have hFAInj : Function.Injective R.flipAddr := nodup_regWireList_inj hndFA
  have hFB_ne_LF : R.flipBit ≠ R.lutFlag := by
    have h := List.nodup_cons.mp hndF; intro heq; exact h.1 (by simp [heq])
  have mCfg : ∀ i, R.cfg i ∈ regWireList R.cfg := fun i => by simp [regWireList]
  have mCat : ∀ j, R.cat j ∈ regWireList R.cat := fun j => by simp [regWireList]
  have mWin : ∀ k, R.win k ∈ regWireList R.win := fun k => by simp [regWireList]
  have mNext : ∀ i, R.cfgNext i ∈ regWireList R.cfgNext := fun i => by simp [regWireList]
  have mFA : ∀ j, R.flipAddr j ∈ regWireList R.flipAddr := fun j => by simp [regWireList]
  have mFB : R.flipBit ∈ ([R.flipBit, R.lutFlag] : List (Fin N)) := by simp
  have mLF : R.lutFlag ∈ ([R.flipBit, R.lutFlag] : List (Fin N)) := by simp
  -- `en` is disjoint from every single wire in `R`
  have hEn_ne : ∀ w ∈ R.allWires, en ≠ w := fun w hw h => hen_notin (h ▸ hw)
  have hEnCfg : ∀ i, en ≠ R.cfg i := fun i => hEn_ne _ (by simp [ObliviousStepRegs.allWires, mCfg i])
  have hEnCat : ∀ j, en ≠ R.cat j := fun j => hEn_ne _ (by simp [ObliviousStepRegs.allWires, mCat j])
  have hEnWin : ∀ k, en ≠ R.win k := fun k => hEn_ne _ (by simp [ObliviousStepRegs.allWires, mWin k])
  have hEnNext : ∀ i, en ≠ R.cfgNext i := fun i => hEn_ne _ (by simp [ObliviousStepRegs.allWires, mNext i])
  have hEnFA : ∀ j, en ≠ R.flipAddr j := fun j => hEn_ne _ (by simp [ObliviousStepRegs.allWires, mFA j])
  have hEnFB : en ≠ R.flipBit := hEn_ne _ (by simp [ObliviousStepRegs.allWires])
  have hEnLF : en ≠ R.lutFlag := hEn_ne _ (by simp [ObliviousStepRegs.allWires])
  have hEnSc : ∀ s0 ∈ R.mcxScratch, en ≠ s0 := fun s0 hs0 => hEn_ne s0 (by simp [ObliviousStepRegs.allWires, hs0])
  let headCfg : Fin hBits → Fin N := fun j => R.cfg (inv.headReg.wires j)
  let headNext : Fin hBits → Fin N := fun j => R.cfgNext (inv.headReg.wires j)
  have hndHeadCfgSc : (regWireList headCfg ++ R.mcxScratch).Nodup :=
    List.nodup_append.mpr ⟨regWireList_nodup_of_inj (fun a b h => inv.headReg.inj a b (hCfgInj h)), hndSc,
      fun a ha b hb => by obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha; exact hCfgSc _ (mCfg _) b hb⟩
  have hndHeadNextSc : (regWireList headNext ++ R.mcxScratch).Nodup :=
    List.nodup_append.mpr ⟨regWireList_nodup_of_inj (fun a b h => inv.headReg.inj a b (hNextInj h)), hndSc,
      fun a ha b hb => by obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha; exact hNextSc _ (mNext _) b hb⟩
  let cfg0 := readRegBits R.cfg x
  let tau0 := readRegBits R.cat x
  let win0 := readWindow3 (fun j => cfg0 (inv.headReg.wires j)) tau0
  let res : (Fin s → Bool) × (Fin hBits → Bool) × Bool :=
    if x en then inv.localStep cfg0 win0 else (cfg0, fun _ => false, false)
  let cfg1 := res.1
  let fa1 := res.2.1
  let fb1 := res.2.2
  let tau1 := applyFlipBit tau0 fa1 fb1
  let win1 := readWindow3 (fun j => cfg1 (inv.headReg.wires j)) tau1
  have hinv_ctrl :
      (if x en then packLocalStepOut (inv.localStep cfg1 win1)
       else packLocalStepOut (cfg1, fun _ => false, false)) =
      packLocalStepOut (cfg0, fa1, fb1) := by
    cases hen : x en with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, res, hen, cfg1, fa1, fb1]
    | true =>
        simp only [↓reduceIte, res, hen, cfg1, fa1, fb1, tau1, win1]
        rw [inv.involution_local cfg0 tau0]
  have hst_eq : (cfg1, tau1) =
      (if x en then evalLocalCatInvolution inv (cfg0, tau0) else (cfg0, tau0)) := by
    cases hen : x en with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, cfg1, tau1, res, hen, fa1, fb1, applyFlipBit]
    | true =>
        simp only [↓reduceIte, cfg1, tau1, res, hen, fa1, fb1, evalLocalCatInvolution]; rfl
  let fbReg : Fin 1 → Fin N := fun _ => R.flipBit
  have hFBRegInj : Function.Injective fbReg := fun a b _ => Fin.ext (by omega)
  let out1 := concatReg (concatReg R.cfgNext R.flipAddr) fbReg
  let out2 := concatReg (concatReg R.cfg R.flipAddr) fbReg
  have hOut1Inj : Function.Injective out1 :=
    concatReg_injective (concatReg_injective hNextInj hFAInj (fun i j => hNextFA _ (mNext i) _ (mFA j)))
      hFBRegInj (fun a _ => by
        dsimp only [concatReg]; split
        · exact hNextF _ (mNext _) _ mFB
        · exact hFAF _ (mFA _) _ mFB)
  have hOut2Inj : Function.Injective out2 :=
    concatReg_injective (concatReg_injective hCfgInj hFAInj (fun i j => hCfgFA _ (mCfg i) _ (mFA j)))
      hFBRegInj (fun a _ => by
        dsimp only [concatReg]; split
        · exact hCfgF _ (mCfg _) _ mFB
        · exact hFAF _ (mFA _) _ mFB)
  have hndIn1 : (regWireList (consReg en (concatReg R.cfg R.win)) ++ R.mcxScratch ++ [R.lutFlag]).Nodup := by
    rw [regWireList_consReg, regWireList_concatReg, List.cons_append, List.cons_append, List.nodup_cons]
    refine ⟨fun hm => ?_, ?_⟩
    · simp only [List.mem_append, List.mem_singleton] at hm
      rcases hm with ((h | h) | h) | h
      · obtain ⟨i, _, hi⟩ := List.mem_map.mp h; exact hEnCfg i hi.symm
      · obtain ⟨k, _, hk⟩ := List.mem_map.mp h; exact hEnWin k hk.symm
      · exact hEnSc en h rfl
      · exact hEnLF h
    · rw [List.nodup_append]
      refine ⟨List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hndCfg, hndWin, hCfgWin⟩, hndSc,
        fun a ha b hb => by rcases List.mem_append.mp ha with h | h; exact hCfgSc a h b hb; exact hWinSc a h b hb⟩,
        nodup_single _, fun a ha b hb => by
          simp only [List.mem_singleton] at hb; subst hb
          rcases List.mem_append.mp ha with ha1 | haS
          · rcases List.mem_append.mp ha1 with h | h; exact hCfgF a h _ mLF; exact hWinF a h _ mLF
          · exact (hFSc _ mLF a haS).symm⟩
  have hndIn2 : (regWireList (consReg en (concatReg R.cfgNext R.win)) ++ R.mcxScratch ++ [R.lutFlag]).Nodup := by
    rw [regWireList_consReg, regWireList_concatReg, List.cons_append, List.cons_append, List.nodup_cons]
    refine ⟨fun hm => ?_, ?_⟩
    · simp only [List.mem_append, List.mem_singleton] at hm
      rcases hm with ((h | h) | h) | h
      · obtain ⟨i, _, hi⟩ := List.mem_map.mp h; exact hEnNext i hi.symm
      · obtain ⟨k, _, hk⟩ := List.mem_map.mp h; exact hEnWin k hk.symm
      · exact hEnSc en h rfl
      · exact hEnLF h
    · rw [List.nodup_append]
      refine ⟨List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hndNext, hndWin, fun a ha b hb => (hWinNext b hb a ha).symm⟩, hndSc,
        fun a ha b hb => by rcases List.mem_append.mp ha with h | h; exact hNextSc a h b hb; exact hWinSc a h b hb⟩,
        nodup_single _, fun a ha b hb => by
          simp only [List.mem_singleton] at hb; subst hb
          rcases List.mem_append.mp ha with ha1 | haS
          · rcases List.mem_append.mp ha1 with h | h; exact hNextF a h _ mLF; exact hWinF a h _ mLF
          · exact (hFSc _ mLF a haS).symm⟩
  have hndFBCtrl : (R.flipBit :: regWireList R.flipAddr ++ R.mcxScratch).Nodup := by
    rw [List.cons_append, List.nodup_cons]
    refine ⟨fun hm => ?_, List.nodup_append.mpr ⟨hndFA, hndSc, hFASc⟩⟩
    rcases List.mem_append.mp hm with h1 | h2
    · exact hFAF _ h1 _ mFB rfl
    · exact hFSc _ mFB _ h2 rfl
  have hOut1_ne_in1 : ∀ i j, out1 j ≠ consReg en (concatReg R.cfg R.win) i := fun i j => by
    refine Fin.cases ?_ (fun i' => ?_) i
    · unfold consReg out1 concatReg; simp only [Fin.cases_zero]; split <;> (try split)
      · exact (hEnNext _).symm
      · exact (hEnFA _).symm
      · exact hEnFB.symm
    · simp only [consReg, Fin.cases_succ]; unfold out1 concatReg; split
      · split <;> split
        · exact (hCfgNext _ (mCfg _) _ (mNext _)).symm
        · exact (hWinNext _ (mWin _) _ (mNext _)).symm
        · exact (hCfgFA _ (mCfg _) _ (mFA _)).symm
        · exact (hWinFA _ (mWin _) _ (mFA _)).symm
      · split
        · exact (hCfgF _ (mCfg _) _ mFB).symm
        · exact (hWinF _ (mWin _) _ mFB).symm
  have hOut2_ne_in2 : ∀ i j, out2 j ≠ consReg en (concatReg R.cfgNext R.win) i := fun i j => by
    refine Fin.cases ?_ (fun i' => ?_) i
    · unfold consReg out2 concatReg; simp only [Fin.cases_zero]; split <;> (try split)
      · exact (hEnCfg _).symm
      · exact (hEnFA _).symm
      · exact hEnFB.symm
    · simp only [consReg, Fin.cases_succ]; unfold out2 concatReg; split
      · split <;> split
        · exact hCfgNext _ (mCfg _) _ (mNext _)
        · exact hCfgWin _ (mCfg _) _ (mWin _)
        · exact (hNextFA _ (mNext _) _ (mFA _)).symm
        · exact (hWinFA _ (mWin _) _ (mFA _)).symm
      · split
        · exact (hNextF _ (mNext _) _ mFB).symm
        · exact (hWinF _ (mWin _) _ mFB).symm
  have hOut1_ne_lf : ∀ j, R.lutFlag ≠ out1 j := fun j => by
    unfold out1 concatReg; split <;> (try split)
    · exact (hNextF _ (mNext _) _ mLF).symm
    · exact (hFAF _ (mFA _) _ mLF).symm
    · exact hFB_ne_LF.symm
  have hOut2_ne_lf : ∀ j, R.lutFlag ≠ out2 j := fun j => by
    unfold out2 concatReg; split <;> (try split)
    · exact (hCfgF _ (mCfg _) _ mLF).symm
    · exact (hFAF _ (mFA _) _ mLF).symm
    · exact hFB_ne_LF.symm
  have hOut1_ne_sc : ∀ s0 ∈ R.mcxScratch, ∀ j, out1 j ≠ s0 := fun s0 hs0 j => by
    unfold out1 concatReg; split <;> (try split)
    · exact hNextSc _ (mNext _) s0 hs0
    · exact hFASc _ (mFA _) s0 hs0
    · exact hFSc _ mFB s0 hs0
  have hOut2_ne_sc : ∀ s0 ∈ R.mcxScratch, ∀ j, out2 j ≠ s0 := fun s0 hs0 j => by
    unfold out2 concatReg; split <;> (try split)
    · exact hCfgSc _ (mCfg _) s0 hs0
    · exact hFASc _ (mFA _) s0 hs0
    · exact hFSc _ mFB s0 hs0
  dsimp only
  unfold compileControlledObliviousInvolution
  simp only [toffoliCircuitAction_append]
  -- Step 1
  rw [obliviousReadWindow_action hc headCfg R.cat R.win R.mcxScratch x hscH hndHeadCfgSc hWinInj
    (fun k i => (hCfgWin _ (mCfg _) _ (mWin k)).symm)
    (fun k s0 hs0 => hWinSc _ (mWin k) s0 hs0)
    (fun j i => (hCfgCat _ (mCfg _) _ (mCat j)).symm)
    (fun j s0 hs0 => hCatSc _ (mCat j) s0 hs0)
    (fun j k => hCatWin _ (mCat j) _ (mWin k)) hZ.2.2.2.2.2]
  have hwin0_eq : readWindow3 (readRegBits headCfg x) (readRegBits R.cat x) = win0 := rfl
  rw [hwin0_eq, xorRegBits_eq_setRegBits_of_zero win0 x hZ.1]
  let x1 := setRegBits R.win win0 x
  -- Step 2
  have hx1_lf : x1 R.lutFlag = false := by
    dsimp only [x1]; rw [setRegBits_outside _ _ (fun k => hWinF _ (mWin k) _ mLF), hZ.2.2.2.2.1]
  have hx1_sc : ∀ s0 ∈ R.mcxScratch, x1 s0 = false := fun s0 hs0 => by
    dsimp only [x1]; rw [setRegBits_outside _ _ (fun k => hWinSc _ (mWin k) s0 hs0), hZ.2.2.2.2.2 s0 hs0]
  rw [compileLutXor_action (consReg en (concatReg R.cfg R.win)) out1 R.lutFlag R.mcxScratch
    (packControlledLocalStep inv.localStep) x1 hscEn hndIn1 hOut1Inj hOut1_ne_in1 hOut1_ne_lf hOut1_ne_sc hx1_lf hx1_sc]
  have hx1_en : x1 en = x en := setRegBits_outside _ _ (fun k => (hEnWin k).symm)
  have hx1_in1 : readRegBits (consReg en (concatReg R.cfg R.win)) x1 =
      Fin.cases (x en) (joinBits cfg0 win0) := by
    rw [readRegBits_consReg, hx1_en, readRegBits_concatReg]
    congr 1
    rw [readRegBits_setRegBits_disjoint (fun i k => (hCfgWin _ (mCfg i) _ (mWin k)).symm) win0 x,
      readRegBits_setRegBits hWinInj win0 x]
  rw [hx1_in1, packControlledLocalStep_cases]
  have hres_pack :
      (if x en then packLocalStepOut (inv.localStep cfg0 win0)
       else packLocalStepOut (cfg0, fun _ => false, false)) = packLocalStepOut res := by
    cases hen : x en <;> simp [res, hen]
  rw [hres_pack]
  have hx1_out1_zero : ∀ j, x1 (out1 j) = false := fun j => by
    dsimp only [x1, out1, concatReg]; split
    · split
      · rw [setRegBits_outside _ _ (fun k => hWinNext _ (mWin k) _ (mNext _))]; exact hZ.2.1 _
      · rw [setRegBits_outside _ _ (fun k => hWinFA _ (mWin k) _ (mFA _))]; exact hZ.2.2.1 _
    · rw [setRegBits_outside _ _ (fun k => hWinF _ (mWin k) _ mFB)]; exact hZ.2.2.2.1
  rw [xorRegBits_eq_setRegBits_of_zero _ x1 hx1_out1_zero]
  let x2 := setRegBits out1 (packLocalStepOut res) x1
  -- Step 3
  have hx2_sc : ∀ s0 ∈ R.mcxScratch, x2 s0 = false := fun s0 hs0 => by
    dsimp only [x2]; rw [setRegBits_outside _ _ (fun j => hOut1_ne_sc s0 hs0 j), hx1_sc s0 hs0]
  rw [obliviousReadWindow_action hc headCfg R.cat R.win R.mcxScratch x2 hscH hndHeadCfgSc hWinInj
    (fun k i => (hCfgWin _ (mCfg _) _ (mWin k)).symm)
    (fun k s0 hs0 => hWinSc _ (mWin k) s0 hs0)
    (fun j i => (hCfgCat _ (mCfg _) _ (mCat j)).symm)
    (fun j s0 hs0 => hCatSc _ (mCat j) s0 hs0)
    (fun j k => hCatWin _ (mCat j) _ (mWin k)) hx2_sc]
  have hx2_head : readRegBits headCfg x2 = fun j => cfg0 (inv.headReg.wires j) := by
    funext j; dsimp only [readRegBits, headCfg, x2, x1]
    rw [setRegBits_outside _ _ (fun l => by
          unfold out1 concatReg; split
          · split; exact (hCfgNext _ (mCfg _) _ (mNext _)).symm; exact (hCfgFA _ (mCfg _) _ (mFA _)).symm
          · exact (hCfgF _ (mCfg _) _ mFB).symm),
      setRegBits_outside _ _ (fun k => (hCfgWin _ (mCfg _) _ (mWin k)).symm)]
    rfl
  have hx2_cat : readRegBits R.cat x2 = tau0 := by
    funext j; dsimp only [readRegBits, x2, x1]
    rw [setRegBits_outside _ _ (fun l => by
          unfold out1 concatReg; split
          · split; exact (hCatNext _ (mCat j) _ (mNext _)).symm; exact (hCatFA _ (mCat j) _ (mFA _)).symm
          · exact (hCatF _ (mCat j) _ mFB).symm),
      setRegBits_outside _ _ (fun k => (hCatWin _ (mCat j) _ (mWin k)).symm)]
    rfl
  have hx2_win : ∀ k : Fin 3, x2 (R.win k) = win0 k := fun k => by
    dsimp only [x2, x1]
    rw [setRegBits_outside _ _ (fun l => by
          unfold out1 concatReg; split
          · split; exact (hWinNext _ (mWin k) _ (mNext _)).symm; exact (hWinFA _ (mWin k) _ (mFA _)).symm
          · exact (hWinF _ (mWin k) _ mFB).symm),
      setRegBits_apply hWinInj]
  rw [hx2_head, hx2_cat, show readWindow3 (fun j => cfg0 (inv.headReg.wires j)) tau0 = win0 from rfl,
    xorRegBits_eq_zero_of_eq win0 x2 hx2_win]
  let x3 := setRegBits R.win (fun _ => false) x2
  -- Step 4
  have hx3_sc : ∀ s0 ∈ R.mcxScratch, x3 s0 = false := fun s0 hs0 => by
    dsimp only [x3]; rw [setRegBits_outside _ _ (fun k => hWinSc _ (mWin k) s0 hs0), hx2_sc s0 hs0]
  rw [obliviousXorCatBit_action hc R.flipAddr R.flipBit R.cat R.mcxScratch x3 hscH hndFBCtrl hCatInj
    (fun j k => hCatFA _ (mCat j) _ (mFA k))
    (fun j => hCatF _ (mCat j) _ mFB)
    (fun j s0 hs0 => hCatSc _ (mCat j) s0 hs0) hx3_sc]
  have hx3_cat : readRegBits R.cat x3 = tau0 := by
    rw [readRegBits_setRegBits_disjoint (fun j k => (hCatWin _ (mCat j) _ (mWin k)).symm), hx2_cat]
  have hx3_fa : readRegBits R.flipAddr x3 = fa1 := by
    funext j; dsimp only [readRegBits, x3, x2]
    rw [setRegBits_outside _ _ (fun k => hWinFA _ (mWin k) _ (mFA j))]
    have hidx : out1 (Fin.castAdd 1 (Fin.natAdd s j)) = R.flipAddr j := by
      simp only [out1, concatReg, Fin.val_castAdd, Fin.val_natAdd,
        show s + j.val < s + hBits by omega, show ¬ (s + j.val < s) by omega, ↓reduceDIte]
      congr 1; ext; dsimp only; omega
    rw [← hidx, setRegBits_apply hOut1Inj]
    simp only [packLocalStepOut, joinBits, Fin.val_castAdd, Fin.val_natAdd,
      show s + j.val < s + hBits by omega, show ¬ (s + j.val < s) by omega, ↓reduceDIte]
    exact congrArg res.2.1 (Fin.ext (by dsimp only; omega))
  have hx3_fb : x3 R.flipBit = fb1 := by
    dsimp only [x3, x2]
    rw [setRegBits_outside _ _ (fun k => hWinF _ (mWin k) _ mFB)]
    have hidx : out1 (Fin.natAdd (s + hBits) (0 : Fin 1)) = R.flipBit := by
      simp only [out1, concatReg, Fin.val_natAdd, Fin.val_zero,
        show ¬ (s + hBits + 0 < s + hBits) by omega, ↓reduceDIte]; rfl
    rw [← hidx, setRegBits_apply hOut1Inj]
    simp only [packLocalStepOut, joinBits, Fin.val_natAdd, Fin.val_zero,
      show ¬ (s + hBits + 0 < s + hBits) by omega, ↓reduceDIte]; rfl
  rw [hx3_cat, hx3_fa, hx3_fb]
  let x4 := setRegBits R.cat tau1 x3
  -- Step 5
  have hx4_sc : ∀ s0 ∈ R.mcxScratch, x4 s0 = false := fun s0 hs0 => by
    dsimp only [x4]; rw [setRegBits_outside _ _ (fun j => hCatSc _ (mCat j) s0 hs0), hx3_sc s0 hs0]
  rw [obliviousReadWindow_action hc headNext R.cat R.win R.mcxScratch x4 hscH hndHeadNextSc hWinInj
    (fun k i => hWinNext _ (mWin k) _ (mNext _))
    (fun k s0 hs0 => hWinSc _ (mWin k) s0 hs0)
    (fun j i => hCatNext _ (mCat j) _ (mNext _))
    (fun j s0 hs0 => hCatSc _ (mCat j) s0 hs0)
    (fun j k => hCatWin _ (mCat j) _ (mWin k)) hx4_sc]
  have hx4_next : readRegBits R.cfgNext x4 = cfg1 := by
    funext i; dsimp only [readRegBits, x4, x3, x2]
    rw [setRegBits_outside _ _ (fun j => hCatNext _ (mCat j) _ (mNext i)),
      setRegBits_outside _ _ (fun k => hWinNext _ (mWin k) _ (mNext i))]
    have hidx : out1 (Fin.castAdd 1 (Fin.castAdd hBits i)) = R.cfgNext i := by
      simp [out1, concatReg, i.isLt, show i.val < s + hBits by omega]
    rw [← hidx, setRegBits_apply hOut1Inj]
    simp [packLocalStepOut, joinBits, i.isLt, show i.val < s + hBits by omega]; rfl
  have hx4_headNext : readRegBits headNext x4 = fun j => cfg1 (inv.headReg.wires j) :=
    funext (fun j => congrFun hx4_next (inv.headReg.wires j))
  have hx4_cat : readRegBits R.cat x4 = tau1 := readRegBits_setRegBits hCatInj tau1 x3
  have hx4_win0 : ∀ k : Fin 3, x4 (R.win k) = false := fun k => by
    dsimp only [x4, x3]
    rw [setRegBits_outside _ _ (fun j => hCatWin _ (mCat j) _ (mWin k)), setRegBits_apply hWinInj]
  rw [hx4_headNext, hx4_cat, show readWindow3 (fun j => cfg1 (inv.headReg.wires j)) tau1 = win1 from rfl,
    xorRegBits_eq_setRegBits_of_zero win1 x4 hx4_win0]
  let x5 := setRegBits R.win win1 x4
  -- Step 6
  have hx5_lf : x5 R.lutFlag = false := by
    dsimp only [x5, x4, x3, x2]
    rw [setRegBits_outside _ _ (fun k => hWinF _ (mWin k) _ mLF),
      setRegBits_outside _ _ (fun j => hCatF _ (mCat j) _ mLF),
      setRegBits_outside _ _ (fun k => hWinF _ (mWin k) _ mLF),
      setRegBits_outside _ _ (fun l => (hOut1_ne_lf l).symm), hx1_lf]
  have hx5_sc : ∀ s0 ∈ R.mcxScratch, x5 s0 = false := fun s0 hs0 => by
    dsimp only [x5]; rw [setRegBits_outside _ _ (fun k => hWinSc _ (mWin k) s0 hs0), hx4_sc s0 hs0]
  rw [compileLutXor_action (consReg en (concatReg R.cfgNext R.win)) out2 R.lutFlag R.mcxScratch
    (packControlledLocalStep inv.localStep) x5 hscEn hndIn2 hOut2Inj hOut2_ne_in2 hOut2_ne_lf hOut2_ne_sc hx5_lf hx5_sc]
  have hx5_en : x5 en = x en := by
    dsimp only [x5, x4, x3, x2]
    rw [setRegBits_outside _ _ (fun k => (hEnWin k).symm),
      setRegBits_outside _ _ (fun j => (hEnCat j).symm),
      setRegBits_outside _ _ (fun k => (hEnWin k).symm),
      setRegBits_outside _ _ (fun l => by
        unfold out1 concatReg; split <;> (try split)
        · exact (hEnNext _).symm
        · exact (hEnFA _).symm
        · exact hEnFB.symm), hx1_en]
  have hx5_in2 : readRegBits (consReg en (concatReg R.cfgNext R.win)) x5 =
      Fin.cases (x en) (joinBits cfg1 win1) := by
    rw [readRegBits_consReg, hx5_en, readRegBits_concatReg]
    congr 1
    rw [readRegBits_setRegBits_disjoint (fun i k => hWinNext _ (mWin k) _ (mNext i)), hx4_next,
      readRegBits_setRegBits hWinInj win1 x4]
  rw [hx5_in2, packControlledLocalStep_cases, hinv_ctrl]
  have hx5_out2_eq : ∀ j, x5 (out2 j) = packLocalStepOut (cfg0, fa1, fb1) j := fun j => by
    dsimp only [out2, concatReg, packLocalStepOut, joinBits]
    by_cases h1 : j.val < s + hBits
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : j.val < s
      · simp only [h2, ↓reduceDIte, x5, x4, x3, x2, x1]
        rw [setRegBits_outside _ _ (fun k => (hCfgWin _ (mCfg _) _ (mWin k)).symm),
          setRegBits_outside _ _ (fun l => (hCfgCat _ (mCfg _) _ (mCat l)).symm),
          setRegBits_outside _ _ (fun k => (hCfgWin _ (mCfg _) _ (mWin k)).symm),
          setRegBits_outside _ _ (fun l => by
            unfold out1 concatReg; split
            · split; exact (hCfgNext _ (mCfg _) _ (mNext _)).symm; exact (hCfgFA _ (mCfg _) _ (mFA _)).symm
            · exact (hCfgF _ (mCfg _) _ mFB).symm),
          setRegBits_outside _ _ (fun k => (hCfgWin _ (mCfg _) _ (mWin k)).symm)]
        rfl
      · simp only [h2, ↓reduceDIte, x5, x4]
        rw [setRegBits_outside _ _ (fun k => hWinFA _ (mWin k) _ (mFA _)),
          setRegBits_outside _ _ (fun l => hCatFA _ (mCat l) _ (mFA _))]
        exact congrFun hx3_fa ⟨j.val - s, by omega⟩
    · simp only [h1, ↓reduceDIte, x5, x4]
      rw [setRegBits_outside _ _ (fun k => hWinF _ (mWin k) _ mFB),
        setRegBits_outside _ _ (fun l => hCatF _ (mCat l) _ mFB)]
      exact hx3_fb
  rw [xorRegBits_eq_zero_of_eq _ x5 hx5_out2_eq]
  let x6 := setRegBits out2 (fun _ => false) x5
  -- Step 7
  have hx6_sc : ∀ s0 ∈ R.mcxScratch, x6 s0 = false := fun s0 hs0 => by
    dsimp only [x6]; rw [setRegBits_outside _ _ (fun j => hOut2_ne_sc s0 hs0 j), hx5_sc s0 hs0]
  rw [obliviousReadWindow_action hc headNext R.cat R.win R.mcxScratch x6 hscH hndHeadNextSc hWinInj
    (fun k i => hWinNext _ (mWin k) _ (mNext _))
    (fun k s0 hs0 => hWinSc _ (mWin k) s0 hs0)
    (fun j i => hCatNext _ (mCat j) _ (mNext _))
    (fun j s0 hs0 => hCatSc _ (mCat j) s0 hs0)
    (fun j k => hCatWin _ (mCat j) _ (mWin k)) hx6_sc]
  have hx6_next : readRegBits R.cfgNext x6 = cfg1 := by
    funext i; dsimp only [readRegBits, x6, x5]
    rw [setRegBits_outside _ _ (fun l => by
          unfold out2 concatReg; split
          · split; exact hCfgNext _ (mCfg _) _ (mNext i); exact (hNextFA _ (mNext i) _ (mFA _)).symm
          · exact (hNextF _ (mNext i) _ mFB).symm),
      setRegBits_outside _ _ (fun k => hWinNext _ (mWin k) _ (mNext i))]
    exact congrFun hx4_next i
  have hx6_headNext : readRegBits headNext x6 = fun j => cfg1 (inv.headReg.wires j) :=
    funext (fun j => congrFun hx6_next (inv.headReg.wires j))
  have hx6_cat : readRegBits R.cat x6 = tau1 := by
    funext j; dsimp only [readRegBits, x6, x5]
    rw [setRegBits_outside _ _ (fun l => by
          unfold out2 concatReg; split
          · split; exact (hCfgCat _ (mCfg _) _ (mCat j)); exact (hCatFA _ (mCat j) _ (mFA _)).symm
          · exact (hCatF _ (mCat j) _ mFB).symm),
      setRegBits_outside _ _ (fun k => (hCatWin _ (mCat j) _ (mWin k)).symm)]
    exact congrFun hx4_cat j
  have hx6_win : ∀ k : Fin 3, x6 (R.win k) = win1 k := fun k => by
    dsimp only [x6, x5]
    rw [setRegBits_outside _ _ (fun l => by
          unfold out2 concatReg; split
          · split; exact hCfgWin _ (mCfg _) _ (mWin k); exact (hWinFA _ (mWin k) _ (mFA _)).symm
          · exact (hWinF _ (mWin k) _ mFB).symm),
      setRegBits_apply hWinInj]
  rw [hx6_headNext, hx6_cat, show readWindow3 (fun j => cfg1 (inv.headReg.wires j)) tau1 = win1 from rfl,
    xorRegBits_eq_zero_of_eq win1 x6 hx6_win]
  let x7 := setRegBits R.win (fun _ => false) x6
  -- Step 8
  rw [compileSwapReg_action R.cfg R.cfgNext hCfgInj hNextInj (fun i j => hCfgNext _ (mCfg i) _ (mNext j))]
  have hx7_next : readRegBits R.cfgNext x7 = cfg1 := by
    rw [readRegBits_setRegBits_disjoint (fun i k => hWinNext _ (mWin k) _ (mNext i)), hx6_next]
  have hx7_cfg : readRegBits R.cfg x7 = fun _ => false := by
    funext i; dsimp only [readRegBits, x7, x6]
    rw [setRegBits_outside _ _ (fun k => (hCfgWin _ (mCfg i) _ (mWin k)).symm)]
    have hidx : out2 (Fin.castAdd 1 (Fin.castAdd hBits i)) = R.cfg i := by
      simp [out2, concatReg, i.isLt, show i.val < s + hBits by omega]
    rw [← hidx, setRegBits_apply hOut2Inj]
  rw [hx7_next, hx7_cfg, ← hst_eq]
  funext w
  by_cases hmw : ∃ i : Fin s, R.cfg i = w
  · obtain ⟨i, rfl⟩ := hmw; rw [setRegBits_apply hCfgInj, setRegBits_apply hCfgInj]
  · have hneCfg : ∀ i, R.cfg i ≠ w := fun i h => hmw ⟨i, h⟩
    rw [setRegBits_outside _ _ hneCfg, setRegBits_outside _ _ hneCfg]
    by_cases hmn : ∃ i : Fin s, R.cfgNext i = w
    · obtain ⟨i, rfl⟩ := hmn
      rw [setRegBits_apply hNextInj, setRegBits_outside _ _ (fun j => hCatNext _ (mCat j) _ (mNext i)), hZ.2.1 i]
    · have hneNext : ∀ i, R.cfgNext i ≠ w := fun i h => hmn ⟨i, h⟩
      rw [setRegBits_outside _ _ hneNext]
      by_cases hmc : ∃ j : Fin c, R.cat j = w
      · obtain ⟨j, rfl⟩ := hmc
        rw [setRegBits_apply hCatInj, setRegBits_outside _ _ (fun k => (hCatWin _ (mCat j) _ (mWin k)).symm)]
        exact congrFun hx6_cat j
      · have hneCat : ∀ j, R.cat j ≠ w := fun j h => hmc ⟨j, h⟩
        rw [setRegBits_outside _ _ hneCat]
        by_cases hmwin : ∃ k : Fin 3, R.win k = w
        · obtain ⟨k, rfl⟩ := hmwin; rw [setRegBits_apply hWinInj, hZ.1 k]
        · have hneWin : ∀ k, R.win k ≠ w := fun k h => hmwin ⟨k, h⟩
          rw [setRegBits_outside _ _ hneWin]
          dsimp only [x6]
          by_cases hmfa : ∃ j : Fin hBits, R.flipAddr j = w
          · obtain ⟨j, rfl⟩ := hmfa
            have hidx : out2 (Fin.castAdd 1 (Fin.natAdd s j)) = R.flipAddr j := by
              simp only [out2, concatReg, Fin.val_castAdd, Fin.val_natAdd,
                show s + j.val < s + hBits by omega, show ¬ (s + j.val < s) by omega, ↓reduceDIte]
              congr 1; ext; dsimp only; omega
            rw [← hidx, setRegBits_apply hOut2Inj, hidx, hZ.2.2.1 j]
          · have hneFA : ∀ j, R.flipAddr j ≠ w := fun j h => hmfa ⟨j, h⟩
            by_cases hmfb : w = R.flipBit
            · subst hmfb
              have hidx : out2 (Fin.natAdd (s + hBits) (0 : Fin 1)) = R.flipBit := by
                simp only [out2, concatReg, Fin.val_natAdd, Fin.val_zero,
                  show ¬ (s + hBits + 0 < s + hBits) by omega, ↓reduceDIte]; rfl
              rw [← hidx, setRegBits_apply hOut2Inj, hidx, hZ.2.2.2.1]
            · have hneOut2 : ∀ l, out2 l ≠ w := fun l => by
                unfold out2 concatReg; split
                · split; exact hneCfg _; exact hneFA _
                · exact Ne.symm hmfb
              have hneOut1 : ∀ l, out1 l ≠ w := fun l => by
                unfold out1 concatReg; split
                · split; exact hneNext _; exact hneFA _
                · exact Ne.symm hmfb
              dsimp only [x5, x4, x3, x2, x1]
              rw [setRegBits_outside _ _ hneOut2, setRegBits_outside _ _ hneWin,
                setRegBits_outside _ _ hneCat, setRegBits_outside _ _ hneWin,
                setRegBits_outside _ _ hneOut1, setRegBits_outside _ _ hneWin]

/-! #### Local Port Rotation `ρ` (`compileLocalPortRotation`) & Full `LMT00` Step (`compileLMTPhi`) -/

/-- Local port rotation `ρ` acting strictly on the `s`-qubit clean register (touching zero
    catalytic wires) in `≤ 2 * 2^s * (9 * s + 2) + 3 * s = O(S * s)` `{X, CNOT, Toffoli}` gates. -/
def compileLocalPortRotation {N s hBits c : Nat} (R : ObliviousStepRegs N s hBits c)
    (rho rhoInv : (Fin s → Bool) → (Fin s → Bool)) : CircuitCode N :=
  compileLocalBijection R.cfg R.cfgNext R.lutFlag R.mcxScratch rho rhoInv

theorem compileLocalPortRotation_toffoliOnly {N s hBits c : Nat} (R : ObliviousStepRegs N s hBits c)
    (rho rhoInv : (Fin s → Bool) → (Fin s → Bool)) :
    isToffoliOnlyCircuit (compileLocalPortRotation R rho rhoInv) :=
  compileLocalBijection_toffoliOnly _ _ _ _ _ _

theorem compileLocalPortRotation_length_le {N s hBits c : Nat} (R : ObliviousStepRegs N s hBits c)
    (rho rhoInv : (Fin s → Bool) → (Fin s → Bool)) :
    (compileLocalPortRotation R rho rhoInv).length ≤ 2 * (2 ^ s * (9 * s + 2)) + 3 * s :=
  compileLocalBijection_length_le _ _ _ _ _ _

theorem compileLocalPortRotation_exact_action {N s hBits c : Nat}
    (R : ObliviousStepRegs N s hBits c) (hV : R.Valid)
    (rho rhoInv : (Fin s → Bool) → (Fin s → Bool)) (hleft : ∀ a, rhoInv (rho a) = a)
    (x : Fin N → Bool) (hZ : R.ScratchZero x) :
    toffoliCircuitAction (compileLocalPortRotation R rho rhoInv) x =
      setRegBits R.cfg (rho (readRegBits R.cfg x)) x := by
  obtain ⟨hndAll, hscS, _⟩ := hV
  have hB := nodup_split_blocks (A := regWireList R.cfg) (B := regWireList R.cat)
    (C := regWireList R.win) (D := regWireList R.cfgNext) (E := regWireList R.flipAddr)
    (F := [R.flipBit, R.lutFlag]) (G := R.mcxScratch) hndAll
  obtain ⟨hndCfg, _, _, hndNext, _, _, hndSc,
    _, _, hCfgNext, _, hCfgF, hCfgSc,
    _, _, _, _, _,
    _, _, _, _,
    _, hNextF, hNextSc,
    _, _, hFSc⟩ := hB
  have mCfg : ∀ i, R.cfg i ∈ regWireList R.cfg := fun i => by simp [regWireList]
  have mNext : ∀ i, R.cfgNext i ∈ regWireList R.cfgNext := fun i => by simp [regWireList]
  have mLF : R.lutFlag ∈ ([R.flipBit, R.lutFlag] : List (Fin N)) := by simp
  have hndIn : (regWireList R.cfg ++ R.mcxScratch ++ [R.lutFlag]).Nodup :=
    List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hndCfg, hndSc, hCfgSc⟩, nodup_single _,
      fun a ha b hb => by
        simp only [List.mem_singleton] at hb; subst hb
        rcases List.mem_append.mp ha with h | h
        · exact hCfgF a h _ mLF
        · exact (hFSc _ mLF a h).symm⟩
  exact compileLocalBijection_action R.cfg R.cfgNext R.lutFlag R.mcxScratch rho rhoInv hleft x
    (by omega) hndIn (nodup_regWireList_inj hndCfg) (nodup_regWireList_inj hndNext)
    (fun i j => (hCfgNext _ (mCfg i) _ (mNext j)).symm)
    (fun j => (hNextF _ (mNext j) _ mLF).symm)
    (fun s0 hs0 j => hNextSc _ (mNext j) s0 hs0)
    hZ.2.1 hZ.2.2.2.2.1 hZ.2.2.2.2.2

/-- Controlled local port rotation `C-ρ`: updates `cfg ↦ rho cfg` iff `en = true` (leaving `cfg`
    unchanged when `en = false`), in `≤ 4 * 2^s * (9 * s + 10) + 3 * s` gates with zero garbage. -/
def compileControlledLocalPortRotation {N s hBits c : Nat} (en : Fin N)
    (R : ObliviousStepRegs N s hBits c)
    (rho rhoInv : (Fin s → Bool) → (Fin s → Bool)) : CircuitCode N :=
  let inReg := consReg en R.cfg
  let fCtrl : (Fin (s + 1) → Bool) → (Fin s → Bool) :=
    fun eb => if eb 0 then rho (fun i => eb i.succ) else fun i => eb i.succ
  let fInvCtrl : (Fin (s + 1) → Bool) → (Fin s → Bool) :=
    fun eb => if eb 0 then rhoInv (fun i => eb i.succ) else fun i => eb i.succ
  compileLutXor inReg R.cfgNext R.lutFlag R.mcxScratch fCtrl ++
  compileSwapReg R.cfg R.cfgNext ++
  compileLutXor inReg R.cfgNext R.lutFlag R.mcxScratch fInvCtrl

theorem compileControlledLocalPortRotation_toffoliOnly {N s hBits c : Nat} (en : Fin N)
    (R : ObliviousStepRegs N s hBits c)
    (rho rhoInv : (Fin s → Bool) → (Fin s → Bool)) :
    isToffoliOnlyCircuit (compileControlledLocalPortRotation en R rho rhoInv) :=
  isToffoliOnlyCircuit_append
    (isToffoliOnlyCircuit_append (compileLutXor_toffoliOnly _ _ _ _ _)
      (compileSwapReg_toffoliOnly _ _))
    (compileLutXor_toffoliOnly _ _ _ _ _)

theorem compileControlledLocalPortRotation_length_le {N s hBits c : Nat} (en : Fin N)
    (R : ObliviousStepRegs N s hBits c)
    (rho rhoInv : (Fin s → Bool) → (Fin s → Bool)) :
    (compileControlledLocalPortRotation en R rho rhoInv).length ≤
      4 * 2 ^ s * (9 * s + 10) + 3 * s := by
  unfold compileControlledLocalPortRotation
  simp only [List.length_append]
  have h1 := compileLutXor_length_le (consReg en R.cfg) R.cfgNext R.lutFlag R.mcxScratch
    (fun eb => if eb 0 then rho (fun i => eb i.succ) else fun i => eb i.succ)
  have h2 := compileSwapReg_length_le R.cfg R.cfgNext
  have h3 := compileLutXor_length_le (consReg en R.cfg) R.cfgNext R.lutFlag R.mcxScratch
    (fun eb => if eb 0 then rhoInv (fun i => eb i.succ) else fun i => eb i.succ)
  have hpow : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [Nat.pow_succ, Nat.mul_comm]
  have hc : 8 * (s + 1) + s + 2 = 9 * s + 10 := by omega
  rw [hpow, hc] at h1 h3
  have h4 : 2 * 2 ^ s * (9 * s + 10) + 2 * 2 ^ s * (9 * s + 10) = 4 * 2 ^ s * (9 * s + 10) := by
    rw [Nat.mul_assoc 2, Nat.mul_assoc 4]; omega
  omega

theorem compileControlledLocalPortRotation_exact_action {N s hBits c : Nat} (en : Fin N)
    (R : ObliviousStepRegs N s hBits c) (hV : R.Valid) (hen_notin : en ∉ R.allWires)
    (rho rhoInv : (Fin s → Bool) → (Fin s → Bool)) (hleft : ∀ a, rhoInv (rho a) = a)
    (x : Fin N → Bool) (hZ : R.ScratchZero x) :
    toffoliCircuitAction (compileControlledLocalPortRotation en R rho rhoInv) x =
      setRegBits R.cfg (if x en then rho (readRegBits R.cfg x) else readRegBits R.cfg x) x := by
  obtain ⟨hndAll, hscS, _⟩ := hV
  have hB := nodup_split_blocks (A := regWireList R.cfg) (B := regWireList R.cat)
    (C := regWireList R.win) (D := regWireList R.cfgNext) (E := regWireList R.flipAddr)
    (F := [R.flipBit, R.lutFlag]) (G := R.mcxScratch) hndAll
  obtain ⟨hndCfg, _, _, hndNext, _, _, hndSc,
    _, _, hCfgNext, _, hCfgF, hCfgSc,
    _, _, _, _, _,
    _, _, _, _,
    _, hNextF, hNextSc,
    _, _, hFSc⟩ := hB
  have hCfgInj := nodup_regWireList_inj hndCfg
  have hNextInj := nodup_regWireList_inj hndNext
  have mCfg : ∀ i, R.cfg i ∈ regWireList R.cfg := fun i => by simp [regWireList]
  have mNext : ∀ i, R.cfgNext i ∈ regWireList R.cfgNext := fun i => by simp [regWireList]
  have mLF : R.lutFlag ∈ ([R.flipBit, R.lutFlag] : List (Fin N)) := by simp
  have hEn_ne : ∀ w ∈ R.allWires, en ≠ w := fun w hw h => hen_notin (h ▸ hw)
  have hEnCfg : ∀ i, en ≠ R.cfg i := fun i => hEn_ne _ (by simp [ObliviousStepRegs.allWires, mCfg i])
  have hEnNext : ∀ i, en ≠ R.cfgNext i := fun i => hEn_ne _ (by simp [ObliviousStepRegs.allWires, mNext i])
  have hEnLF : en ≠ R.lutFlag := hEn_ne _ (by simp [ObliviousStepRegs.allWires])
  have hEnSc : ∀ s0 ∈ R.mcxScratch, en ≠ s0 := fun s0 hs0 => hEn_ne s0 (by simp [ObliviousStepRegs.allWires, hs0])
  have hndIn : (regWireList (consReg en R.cfg) ++ R.mcxScratch ++ [R.lutFlag]).Nodup := by
    rw [regWireList_consReg, List.cons_append, List.cons_append, List.nodup_cons]
    refine ⟨fun hm => ?_, List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hndCfg, hndSc, hCfgSc⟩,
      nodup_single _, fun a ha b hb => by
        simp only [List.mem_singleton] at hb; subst hb
        rcases List.mem_append.mp ha with h | h; exact hCfgF a h _ mLF; exact (hFSc _ mLF a h).symm⟩⟩
    simp only [List.mem_append, List.mem_singleton] at hm
    rcases hm with (h | h) | h
    · obtain ⟨i, _, hi⟩ := List.mem_map.mp h; exact hEnCfg i hi.symm
    · exact hEnSc en h rfl
    · exact hEnLF h
  have hDisjInOut : ∀ i : Fin (s + 1), ∀ j : Fin s, R.cfgNext j ≠ consReg en R.cfg i := fun i j =>
    Fin.cases (hEnNext j).symm (fun i' => (hCfgNext _ (mCfg i') _ (mNext j)).symm) i
  have hDisjLFOut : ∀ j : Fin s, R.lutFlag ≠ R.cfgNext j := fun j => (hNextF _ (mNext j) _ mLF).symm
  have hDisjScOut : ∀ s0 ∈ R.mcxScratch, ∀ j : Fin s, R.cfgNext j ≠ s0 := fun s0 hs0 j => hNextSc _ (mNext j) s0 hs0
  unfold compileControlledLocalPortRotation
  simp only [toffoliCircuitAction_append]
  rw [compileLutXor_action (consReg en R.cfg) R.cfgNext R.lutFlag R.mcxScratch _ x (by omega)
    hndIn hNextInj hDisjInOut hDisjLFOut hDisjScOut hZ.2.2.2.2.1 hZ.2.2.2.2.2]
  have hread1 : (if readRegBits (consReg en R.cfg) x 0 then rho (fun i => readRegBits (consReg en R.cfg) x i.succ)
      else fun i => readRegBits (consReg en R.cfg) x i.succ) =
      if x en then rho (readRegBits R.cfg x) else readRegBits R.cfg x := rfl
  let targetCfg := if x en then rho (readRegBits R.cfg x) else readRegBits R.cfg x
  rw [hread1, xorRegBits_eq_setRegBits_of_zero targetCfg x hZ.2.1,
    compileSwapReg_action R.cfg R.cfgNext hCfgInj hNextInj (fun i j => hCfgNext _ (mCfg i) _ (mNext j))]
  let x2 := setRegBits R.cfg (readRegBits R.cfgNext (setRegBits R.cfgNext targetCfg x))
      (setRegBits R.cfgNext (readRegBits R.cfg (setRegBits R.cfgNext targetCfg x))
        (setRegBits R.cfgNext targetCfg x))
  have hx2_en : x2 en = x en := by
    dsimp only [x2]
    rw [setRegBits_outside _ _ (fun i => (hEnCfg i).symm),
      setRegBits_outside _ _ (fun j => (hEnNext j).symm),
      setRegBits_outside _ _ (fun j => (hEnNext j).symm)]
  have hx2_cfg : readRegBits R.cfg x2 = targetCfg := by
    dsimp only [x2]; rw [readRegBits_setRegBits hCfgInj, readRegBits_setRegBits hNextInj]
  have hx2_next : ∀ j, x2 (R.cfgNext j) = readRegBits R.cfg x j := fun j => by
    dsimp only [x2]
    rw [setRegBits_outside _ _ (fun i => hCfgNext _ (mCfg i) _ (mNext j)),
      setRegBits_apply hNextInj,
      readRegBits_setRegBits_disjoint (fun i l => (hCfgNext _ (mCfg i) _ (mNext l)).symm)]
  have hx2_lf : x2 R.lutFlag = false := by
    dsimp only [x2]
    rw [setRegBits_outside _ _ (fun i => hCfgF _ (mCfg i) _ mLF),
      setRegBits_outside _ _ (fun j => hNextF _ (mNext j) _ mLF),
      setRegBits_outside _ _ (fun j => hNextF _ (mNext j) _ mLF), hZ.2.2.2.2.1]
  have hx2_sc : ∀ s0 ∈ R.mcxScratch, x2 s0 = false := fun s0 hs0 => by
    dsimp only [x2]
    rw [setRegBits_outside _ _ (fun i => hCfgSc _ (mCfg i) s0 hs0),
      setRegBits_outside _ _ (fun j => hNextSc _ (mNext j) s0 hs0),
      setRegBits_outside _ _ (fun j => hNextSc _ (mNext j) s0 hs0), hZ.2.2.2.2.2 s0 hs0]
  rw [compileLutXor_action (consReg en R.cfg) R.cfgNext R.lutFlag R.mcxScratch _ x2 (by omega)
    hndIn hNextInj hDisjInOut hDisjLFOut hDisjScOut hx2_lf hx2_sc]
  have hinv_eq :
      (if readRegBits (consReg en R.cfg) x2 0 then rhoInv (fun i => readRegBits (consReg en R.cfg) x2 i.succ)
       else fun i => readRegBits (consReg en R.cfg) x2 i.succ) = readRegBits R.cfg x := by
    have h0 : readRegBits (consReg en R.cfg) x2 0 = x en := hx2_en
    have h1 : (fun i => readRegBits (consReg en R.cfg) x2 i.succ) = targetCfg := hx2_cfg
    rw [h0, h1]
    cases hen : x en <;> simp [targetCfg, hen, hleft]
  rw [hinv_eq, xorRegBits_eq_zero_of_eq _ x2 hx2_next]
  funext w; dsimp only [x2]
  by_cases hmw : ∃ i : Fin s, R.cfg i = w
  · obtain ⟨i, rfl⟩ := hmw
    rw [setRegBits_outside _ _ (fun j => (hCfgNext _ (mCfg i) _ (mNext j)).symm),
      setRegBits_apply hCfgInj, readRegBits_setRegBits hNextInj, setRegBits_apply hCfgInj]
  · by_cases hmn : ∃ j : Fin s, R.cfgNext j = w
    · obtain ⟨j, rfl⟩ := hmn
      rw [setRegBits_apply hNextInj,
        setRegBits_outside _ _ (fun i => hCfgNext _ (mCfg i) _ (mNext j)), hZ.2.1 j]
    · have hnr : ∀ i, R.cfg i ≠ w := fun i h => hmw ⟨i, h⟩
      have hnn : ∀ j, R.cfgNext j ≠ w := fun j h => hmn ⟨j, h⟩
      rw [setRegBits_outside _ _ hnn, setRegBits_outside _ _ hnr,
        setRegBits_outside _ _ hnn, setRegBits_outside _ _ hnn, setRegBits_outside _ _ hnr]

/-- **Compiled `LMT00` Oblivious Catalytic-Tape Step (`compileLMTPhi` / `compileObliviousCatStep`)**:
    Composes `compileObliviousInvolution` (`α`) followed by `compileLocalPortRotation` (`ρ`),
    computing `Φ = ρ ∘ α` with zero garbage in `O(S * s + c * hBits)` `{X, CNOT, Toffoli}` gates. -/
def compileLMTPhi {N s hBits c : Nat} (hc : c ≤ 2 ^ hBits)
    (R : ObliviousStepRegs N s hBits c) (inv : LocalCatInvolution s hBits c)
    (rho rhoInv : (Fin s → Bool) → (Fin s → Bool)) : CircuitCode N :=
  compileObliviousInvolution hc R inv ++ compileLocalPortRotation R rho rhoInv

/-- Alias `compileObliviousCatStep` for `compileLMTPhi`. -/
abbrev compileObliviousCatStep {N s hBits c : Nat} (hc : c ≤ 2 ^ hBits)
    (R : ObliviousStepRegs N s hBits c) (inv : LocalCatInvolution s hBits c)
    (rho rhoInv : (Fin s → Bool) → (Fin s → Bool)) : CircuitCode N :=
  compileLMTPhi hc R inv rho rhoInv

/-- Semantic `LMT00` step `Φ = (ρ × id) ∘ α` on `(Fin s → Bool) × (Fin c → Bool)`. -/
def evalObliviousLMTPhi {s hBits c : Nat} (inv : LocalCatInvolution s hBits c)
    (rho : (Fin s → Bool) → (Fin s → Bool))
    (st : (Fin s → Bool) × (Fin c → Bool)) : (Fin s → Bool) × (Fin c → Bool) :=
  let st1 := evalLocalCatInvolution inv st
  (rho st1.1, st1.2)

/-- Semantic inverse `Φ⁻¹ = α ∘ (ρ⁻¹ × id)`. -/
def evalObliviousLMTPhiInv {s hBits c : Nat} (inv : LocalCatInvolution s hBits c)
    (rhoInv : (Fin s → Bool) → (Fin s → Bool))
    (st : (Fin s → Bool) × (Fin c → Bool)) : (Fin s → Bool) × (Fin c → Bool) :=
  evalLocalCatInvolution inv (rhoInv st.1, st.2)

theorem evalObliviousLMTPhi_left_inv {s hBits c : Nat} (inv : LocalCatInvolution s hBits c)
    (rho rhoInv : (Fin s → Bool) → (Fin s → Bool)) (hleft : ∀ a, rhoInv (rho a) = a)
    (st : (Fin s → Bool) × (Fin c → Bool)) :
    evalObliviousLMTPhiInv inv rhoInv (evalObliviousLMTPhi inv rho st) = st := by
  simp only [evalObliviousLMTPhi, evalObliviousLMTPhiInv, hleft]
  exact evalLocalCatInvolution_involutive inv st

theorem evalObliviousLMTPhi_right_inv {s hBits c : Nat} (inv : LocalCatInvolution s hBits c)
    (rho rhoInv : (Fin s → Bool) → (Fin s → Bool)) (hright : ∀ a, rho (rhoInv a) = a)
    (st : (Fin s → Bool) × (Fin c → Bool)) :
    evalObliviousLMTPhi inv rho (evalObliviousLMTPhiInv inv rhoInv st) = st := by
  rcases st with ⟨cfg, tau⟩
  simp only [evalObliviousLMTPhi, evalObliviousLMTPhiInv, evalLocalCatInvolution_involutive, hright]

theorem compileLMTPhi_toffoliOnly {N s hBits c : Nat} (hc : c ≤ 2 ^ hBits)
    (R : ObliviousStepRegs N s hBits c) (inv : LocalCatInvolution s hBits c)
    (rho rhoInv : (Fin s → Bool) → (Fin s → Bool)) :
    isToffoliOnlyCircuit (compileLMTPhi hc R inv rho rhoInv) :=
  isToffoliOnlyCircuit_append (compileObliviousInvolution_toffoliOnly hc R inv)
    (compileLocalPortRotation_toffoliOnly R rho rhoInv)

theorem compileLMTPhi_gate_count_poly {N s hBits c : Nat} (hc : c ≤ 2 ^ hBits)
    (R : ObliviousStepRegs N s hBits c) (inv : LocalCatInvolution s hBits c)
    (rho rhoInv : (Fin s → Bool) → (Fin s → Bool)) :
    (compileLMTPhi hc R inv rho rhoInv).length ≤
      13 * c * (4 * hBits + 5) + 16 * 2 ^ s * (9 * s + hBits + 27) +
      2 * (2 ^ s * (9 * s + 2)) + 6 * s := by
  unfold compileLMTPhi; simp only [List.length_append]
  have h1 := compileObliviousInvolution_gate_count_poly hc R inv
  have h2 := compileLocalPortRotation_length_le R rho rhoInv
  omega

theorem compileLMTPhi_exact_action {N s hBits c : Nat} (hc : c ≤ 2 ^ hBits)
    (R : ObliviousStepRegs N s hBits c) (hV : R.Valid)
    (inv : LocalCatInvolution s hBits c)
    (rho rhoInv : (Fin s → Bool) → (Fin s → Bool)) (hleft : ∀ a, rhoInv (rho a) = a)
    (x : Fin N → Bool) (hZ : R.ScratchZero x) :
    let st' := evalObliviousLMTPhi inv rho (readRegBits R.cfg x, readRegBits R.cat x)
    toffoliCircuitAction (compileLMTPhi hc R inv rho rhoInv) x =
      setRegBits R.cfg st'.1 (setRegBits R.cat st'.2 x) := by
  have hB := nodup_split_blocks (A := regWireList R.cfg) (B := regWireList R.cat)
    (C := regWireList R.win) (D := regWireList R.cfgNext) (E := regWireList R.flipAddr)
    (F := [R.flipBit, R.lutFlag]) (G := R.mcxScratch) hV.1
  obtain ⟨hndCfg, hndCat, _, _, _, _, _,
    hCfgCat, hCfgWin, hCfgNext, hCfgFA, hCfgF, hCfgSc,
    hCatWin, hCatNext, hCatFA, hCatF, hCatSc, _⟩ := hB
  have hCfgInj := nodup_regWireList_inj hndCfg
  have mCfg : ∀ i, R.cfg i ∈ regWireList R.cfg := fun i => by simp [regWireList]
  have mCat : ∀ j, R.cat j ∈ regWireList R.cat := fun j => by simp [regWireList]
  have mWin : ∀ k, R.win k ∈ regWireList R.win := fun k => by simp [regWireList]
  have mNext : ∀ i, R.cfgNext i ∈ regWireList R.cfgNext := fun i => by simp [regWireList]
  have mFA : ∀ j, R.flipAddr j ∈ regWireList R.flipAddr := fun j => by simp [regWireList]
  have mFB : R.flipBit ∈ ([R.flipBit, R.lutFlag] : List (Fin N)) := by simp
  have mLF : R.lutFlag ∈ ([R.flipBit, R.lutFlag] : List (Fin N)) := by simp
  unfold compileLMTPhi; simp only [toffoliCircuitAction_append]
  rw [compileObliviousInvolution_exact_action hc R hV inv x hZ]
  let st1 := evalLocalCatInvolution inv (readRegBits R.cfg x, readRegBits R.cat x)
  let x1 := setRegBits R.cfg st1.1 (setRegBits R.cat st1.2 x)
  have hx1Z : R.ScratchZero x1 := by
    refine ⟨fun k => ?_, fun i => ?_, fun j => ?_, ?_, ?_, fun s0 hs0 => ?_⟩
    · dsimp only [x1]
      rw [setRegBits_outside _ _ (fun i => hCfgWin _ (mCfg i) _ (mWin k)),
        setRegBits_outside _ _ (fun j => hCatWin _ (mCat j) _ (mWin k)), hZ.1 k]
    · dsimp only [x1]
      rw [setRegBits_outside _ _ (fun l => hCfgNext _ (mCfg l) _ (mNext i)),
        setRegBits_outside _ _ (fun j => hCatNext _ (mCat j) _ (mNext i)), hZ.2.1 i]
    · dsimp only [x1]
      rw [setRegBits_outside _ _ (fun i => hCfgFA _ (mCfg i) _ (mFA j)),
        setRegBits_outside _ _ (fun l => hCatFA _ (mCat l) _ (mFA j)), hZ.2.2.1 j]
    · dsimp only [x1]
      rw [setRegBits_outside _ _ (fun i => hCfgF _ (mCfg i) _ mFB),
        setRegBits_outside _ _ (fun j => hCatF _ (mCat j) _ mFB), hZ.2.2.2.1]
    · dsimp only [x1]
      rw [setRegBits_outside _ _ (fun i => hCfgF _ (mCfg i) _ mLF),
        setRegBits_outside _ _ (fun j => hCatF _ (mCat j) _ mLF), hZ.2.2.2.2.1]
    · dsimp only [x1]
      rw [setRegBits_outside _ _ (fun i => hCfgSc _ (mCfg i) s0 hs0),
        setRegBits_outside _ _ (fun j => hCatSc _ (mCat j) s0 hs0), hZ.2.2.2.2.2 s0 hs0]
  rw [compileLocalPortRotation_exact_action R hV rho rhoInv hleft x1 hx1Z]
  have hx1_cfg : readRegBits R.cfg x1 = st1.1 := readRegBits_setRegBits hCfgInj st1.1 _
  rw [hx1_cfg]
  funext w
  by_cases hm : ∃ i : Fin s, R.cfg i = w
  · obtain ⟨i, rfl⟩ := hm; rw [setRegBits_apply hCfgInj, setRegBits_apply hCfgInj]; rfl
  · have hne : ∀ i, R.cfg i ≠ w := fun i h => hm ⟨i, h⟩
    rw [setRegBits_outside _ _ hne]; dsimp only [x1]; rw [setRegBits_outside _ _ hne, setRegBits_outside _ _ hne]; rfl

/-- Controlled `compileLMTPhi` (`C-Φ`): executes `evalObliviousLMTPhi inv rho` iff `en = true`. -/
def compileControlledLMTPhi {N s hBits c : Nat} (hc : c ≤ 2 ^ hBits)
    (en : Fin N) (R : ObliviousStepRegs N s hBits c) (inv : LocalCatInvolution s hBits c)
    (rho rhoInv : (Fin s → Bool) → (Fin s → Bool)) : CircuitCode N :=
  compileControlledObliviousInvolution hc en R inv ++
  compileControlledLocalPortRotation en R rho rhoInv

theorem compileControlledLMTPhi_toffoliOnly {N s hBits c : Nat} (hc : c ≤ 2 ^ hBits)
    (en : Fin N) (R : ObliviousStepRegs N s hBits c) (inv : LocalCatInvolution s hBits c)
    (rho rhoInv : (Fin s → Bool) → (Fin s → Bool)) :
    isToffoliOnlyCircuit (compileControlledLMTPhi hc en R inv rho rhoInv) :=
  isToffoliOnlyCircuit_append (compileControlledObliviousInvolution_toffoliOnly hc en R inv)
    (compileControlledLocalPortRotation_toffoliOnly en R rho rhoInv)

theorem compileControlledLMTPhi_length_le {N s hBits c : Nat} (hc : c ≤ 2 ^ hBits)
    (en : Fin N) (R : ObliviousStepRegs N s hBits c) (inv : LocalCatInvolution s hBits c)
    (rho rhoInv : (Fin s → Bool) → (Fin s → Bool)) :
    (compileControlledLMTPhi hc en R inv rho rhoInv).length ≤
      13 * c * (4 * hBits + 5) + 32 * 2 ^ s * (9 * s + hBits + 35) +
      4 * 2 ^ s * (9 * s + 10) + 6 * s := by
  unfold compileControlledLMTPhi; simp only [List.length_append]
  have h1 := compileControlledObliviousInvolution_length_le hc en R inv
  have h2 := compileControlledLocalPortRotation_length_le en R rho rhoInv
  omega

theorem compileControlledLMTPhi_exact_action {N s hBits c : Nat} (hc : c ≤ 2 ^ hBits)
    (en : Fin N) (R : ObliviousStepRegs N s hBits c) (hV : R.Valid)
    (hen_notin : en ∉ R.allWires) (hscEn : s + 4 ≤ R.mcxScratch.length + 2)
    (inv : LocalCatInvolution s hBits c)
    (rho rhoInv : (Fin s → Bool) → (Fin s → Bool)) (hleft : ∀ a, rhoInv (rho a) = a)
    (x : Fin N → Bool) (hZ : R.ScratchZero x) :
    let st' := if x en then evalObliviousLMTPhi inv rho (readRegBits R.cfg x, readRegBits R.cat x)
               else (readRegBits R.cfg x, readRegBits R.cat x)
    toffoliCircuitAction (compileControlledLMTPhi hc en R inv rho rhoInv) x =
      setRegBits R.cfg st'.1 (setRegBits R.cat st'.2 x) := by
  have hB := nodup_split_blocks (A := regWireList R.cfg) (B := regWireList R.cat)
    (C := regWireList R.win) (D := regWireList R.cfgNext) (E := regWireList R.flipAddr)
    (F := [R.flipBit, R.lutFlag]) (G := R.mcxScratch) hV.1
  obtain ⟨hndCfg, _, _, _, _, _, _,
    _, hCfgWin, hCfgNext, hCfgFA, hCfgF, hCfgSc,
    hCatWin, hCatNext, hCatFA, hCatF, hCatSc, _⟩ := hB
  have hCfgInj := nodup_regWireList_inj hndCfg
  have mCfg : ∀ i, R.cfg i ∈ regWireList R.cfg := fun i => by simp [regWireList]
  have mCat : ∀ j, R.cat j ∈ regWireList R.cat := fun j => by simp [regWireList]
  have mWin : ∀ k, R.win k ∈ regWireList R.win := fun k => by simp [regWireList]
  have mNext : ∀ i, R.cfgNext i ∈ regWireList R.cfgNext := fun i => by simp [regWireList]
  have mFA : ∀ j, R.flipAddr j ∈ regWireList R.flipAddr := fun j => by simp [regWireList]
  have mFB : R.flipBit ∈ ([R.flipBit, R.lutFlag] : List (Fin N)) := by simp
  have mLF : R.lutFlag ∈ ([R.flipBit, R.lutFlag] : List (Fin N)) := by simp
  have hEn_ne : ∀ w ∈ R.allWires, en ≠ w := fun w hw h => hen_notin (h ▸ hw)
  have hEnCfg : ∀ i, en ≠ R.cfg i := fun i => hEn_ne _ (by simp [ObliviousStepRegs.allWires, mCfg i])
  have hEnCat : ∀ j, en ≠ R.cat j := fun j => hEn_ne _ (by simp [ObliviousStepRegs.allWires, mCat j])
  unfold compileControlledLMTPhi; simp only [toffoliCircuitAction_append]
  rw [compileControlledObliviousInvolution_exact_action hc en R hV hen_notin hscEn inv x hZ]
  let st1 := if x en then evalLocalCatInvolution inv (readRegBits R.cfg x, readRegBits R.cat x)
             else (readRegBits R.cfg x, readRegBits R.cat x)
  let x1 := setRegBits R.cfg st1.1 (setRegBits R.cat st1.2 x)
  have hx1Z : R.ScratchZero x1 := by
    refine ⟨fun k => ?_, fun i => ?_, fun j => ?_, ?_, ?_, fun s0 hs0 => ?_⟩
    · dsimp only [x1]; rw [setRegBits_outside _ _ (fun i => hCfgWin _ (mCfg i) _ (mWin k)),
        setRegBits_outside _ _ (fun j => hCatWin _ (mCat j) _ (mWin k)), hZ.1 k]
    · dsimp only [x1]; rw [setRegBits_outside _ _ (fun l => hCfgNext _ (mCfg l) _ (mNext i)),
        setRegBits_outside _ _ (fun j => hCatNext _ (mCat j) _ (mNext i)), hZ.2.1 i]
    · dsimp only [x1]; rw [setRegBits_outside _ _ (fun i => hCfgFA _ (mCfg i) _ (mFA j)),
        setRegBits_outside _ _ (fun l => hCatFA _ (mCat l) _ (mFA j)), hZ.2.2.1 j]
    · dsimp only [x1]; rw [setRegBits_outside _ _ (fun i => hCfgF _ (mCfg i) _ mFB),
        setRegBits_outside _ _ (fun j => hCatF _ (mCat j) _ mFB), hZ.2.2.2.1]
    · dsimp only [x1]; rw [setRegBits_outside _ _ (fun i => hCfgF _ (mCfg i) _ mLF),
        setRegBits_outside _ _ (fun j => hCatF _ (mCat j) _ mLF), hZ.2.2.2.2.1]
    · dsimp only [x1]; rw [setRegBits_outside _ _ (fun i => hCfgSc _ (mCfg i) s0 hs0),
        setRegBits_outside _ _ (fun j => hCatSc _ (mCat j) s0 hs0), hZ.2.2.2.2.2 s0 hs0]
  rw [compileControlledLocalPortRotation_exact_action en R hV hen_notin rho rhoInv hleft x1 hx1Z]
  have hx1_en : x1 en = x en := by
    dsimp only [x1]
    rw [setRegBits_outside _ _ (fun i => (hEnCfg i).symm),
      setRegBits_outside _ _ (fun j => (hEnCat j).symm)]
  have hx1_cfg : readRegBits R.cfg x1 = st1.1 := readRegBits_setRegBits hCfgInj st1.1 _
  rw [hx1_en, hx1_cfg]
  funext w
  cases hen : x en with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, st1, hen]
      by_cases hm : ∃ i : Fin s, R.cfg i = w
      · obtain ⟨i, rfl⟩ := hm; rw [setRegBits_apply hCfgInj, setRegBits_apply hCfgInj]
      · have hne : ∀ i, R.cfg i ≠ w := fun i h => hm ⟨i, h⟩
        rw [setRegBits_outside _ _ hne]; dsimp only [x1, st1]
        rw [setRegBits_outside _ _ hne, setRegBits_outside _ _ hne]; simp [hen]
  | true =>
      simp only [↓reduceIte, st1, hen, evalObliviousLMTPhi]
      by_cases hm : ∃ i : Fin s, R.cfg i = w
      · obtain ⟨i, rfl⟩ := hm; rw [setRegBits_apply hCfgInj, setRegBits_apply hCfgInj]
      · have hne : ∀ i, R.cfg i ≠ w := fun i h => hm ⟨i, h⟩
        rw [setRegBits_outside _ _ hne]; dsimp only [x1, st1]
        rw [setRegBits_outside _ _ hne, setRegBits_outside _ _ hne]; simp [hen]

end ObliviousCatStepCompiler

/-! ### Part 3: Gate-Level Stall Bijection `S_x`, Bennett Probe `P_x`, & Shift-Counter `RealizesCatalytic` -/

section CompiledStallBennettShiftCounter

/-! #### Bitwise `htFinXor` Bridge & Clean `O(k^2)` Controlled Modular Counter Increment -/

private theorem nat_testBit_add_two_pow {m c k : Nat} (hk : k < c) :
    (2 ^ c + m).testBit k = m.testBit k := by
  have hdiv : (2 ^ c + m) / 2 ^ k = 2 ^ (c - k) + m / 2 ^ k := by
    have hmul : 2 ^ c = 2 ^ k * 2 ^ (c - k) := by rw [← Nat.pow_add]; congr 1; omega
    rw [hmul, Nat.mul_add_div (Nat.two_pow_pos k)]
  have heven : 2 ^ (c - k) % 2 = 0 := by
    have hsplit : c - k = (c - k - 1) + 1 := by omega
    rw [hsplit, Nat.pow_succ]; omega
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv, Nat.and_comm 1, Nat.and_one_is_mod]
  have hmod : (2 ^ (c - k) + m / 2 ^ k) % 2 = (m / 2 ^ k) % 2 := by omega
  rw [hmod]

/-- Big-endian `basisBits` equals `Nat.testBit` at bit index `c - 1 - i.val`. -/
theorem basisBits_eq_testBit :
    ∀ {c : Nat} (a : Fin (2 ^ c)) (i : Fin c), basisBits a i = a.val.testBit (c - 1 - i.val)
  | 0, _, i => i.elim0
  | c + 1, a, i => by
      have hpow2 : 2 ^ (c + 1) = 2 ^ c + 2 ^ c := by rw [Nat.pow_succ, Nat.mul_two]
      by_cases ha : a.val < 2 ^ c
      · have hb : basisBits a = Fin.cases false (basisBits ⟨a.val, ha⟩) := by
          conv => lhs; unfold basisBits
          simp [ha]
        rw [hb]
        refine Fin.cases ?_ (fun j => ?_) i
        · simp only [Fin.cases_zero, Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero,
            Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt ha]; rfl
        · simp only [Fin.cases_succ, Fin.val_succ, show c + 1 - 1 - (j.val + 1) = c - 1 - j.val by omega]
          exact basisBits_eq_testBit ⟨a.val, ha⟩ j
      · have hb : basisBits a = Fin.cases true (basisBits ⟨a.val - 2 ^ c, by omega⟩) := by
          conv => lhs; unfold basisBits
          simp [ha]
        rw [hb]
        refine Fin.cases ?_ (fun j => ?_) i
        · have hdiv1 : a.val / 2 ^ c = 1 := by
            have hq : a.val = 2 ^ c * 1 + (a.val - 2 ^ c) := by omega
            rw [hq, Nat.mul_add_div (Nat.two_pow_pos c), Nat.div_eq_of_lt (by omega)]
          simp only [Fin.cases_zero, Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero,
            Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv1]; rfl
        · simp only [Fin.cases_succ, Fin.val_succ, show c + 1 - 1 - (j.val + 1) = c - 1 - j.val by omega]
          rw [basisBits_eq_testBit ⟨a.val - 2 ^ c, by omega⟩ j]
          have hsub : a.val = 2 ^ c + (a.val - 2 ^ c) := by omega
          conv => rhs; rw [hsub]
          exact (nat_testBit_add_two_pow (by omega : c - 1 - j.val < c)).symm

/-- Exact bitwise equivalence between `HeavyTailQCL.htFinXor` and coordinatewise Boolean XOR. -/
theorem basisBits_htFinXor {c : Nat} (a b : Fin (2 ^ c)) :
    basisBits (htFinXor a b) = fun i => xor (basisBits a i) (basisBits b i) := by
  funext i
  rw [basisBits_eq_testBit, basisBits_eq_testBit, basisBits_eq_testBit]
  simp [htFinXor, Nat.testBit_xor]

theorem basisIndex_xorBits {c : Nat} (a b : Fin c → Bool) :
    basisIndex (fun i => xor (a i) (b i)) = htFinXor (basisIndex a) (basisIndex b) := by
  apply basisBits_injective
  rw [basisBits_basisIndex, basisBits_htFinXor, basisBits_basisIndex, basisBits_basisIndex]

/-- Increment `a : Fin (2 ^ k)` modulo `2 ^ k` on bit-vectors. -/
def binIncFin {k : Nat} (a : Fin (2 ^ k)) : Fin (2 ^ k) :=
  ⟨(a.val + 1) % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩

/-- Clean `O(k^2)` controlled binary increment `cnt ↦ (cnt + 1) mod 2^k` (MSB `reg 0` down to LSB). -/
def compileControlledBinInc {n : Nat} : {k : Nat} → Fin n → (Fin k → Fin n) → List (Fin n) → CircuitCode n
  | 0, _, _, _ => []
  | k + 1, en, reg, scratch =>
      let loCtrls : List (Fin n × Bool) := (en, true) :: (List.finRange k).map (fun i => (reg i.succ, true))
      mcxCleanWires loCtrls scratch (reg 0) ++
      compileControlledBinInc en (fun i : Fin k => reg i.succ) scratch

theorem compileControlledBinInc_toffoliOnly {n : Nat} :
    ∀ {k : Nat} (en : Fin n) (reg : Fin k → Fin n) (scratch : List (Fin n)),
      isToffoliOnlyCircuit (compileControlledBinInc en reg scratch)
  | 0, _, _, _ => isToffoliOnlyCircuit_nil
  | _ + 1, en, reg, scratch =>
      isToffoliOnlyCircuit_append (mcxCleanWires_toffoliOnly _ _ _)
        (compileControlledBinInc_toffoliOnly en (fun i => reg i.succ) scratch)

theorem compileControlledBinInc_length_le {n : Nat} :
    ∀ {k : Nat} (en : Fin n) (reg : Fin k → Fin n) (scratch : List (Fin n)),
      (compileControlledBinInc en reg scratch).length ≤ 4 * k * k + 5 * k
  | 0, _, _, _ => by simp [compileControlledBinInc]
  | k + 1, en, reg, scratch => by
      simp only [compileControlledBinInc, List.length_append]
      have h1 := mcxCleanWires_length_le_4k1
        ((en, true) :: (List.finRange k).map (fun i => (reg i.succ, true))) scratch (reg 0)
      simp only [List.length_cons, List.length_map, List.length_finRange] at h1
      have ih := compileControlledBinInc_length_le en (fun i : Fin k => reg i.succ) scratch
      have hsq : 4 * (k + 1) * (k + 1) + 5 * (k + 1) = 4 * k * k + 5 * k + 8 * k + 9 := by
        rw [Nat.mul_add (4 * (k + 1)), Nat.mul_add 4, Nat.add_mul]; omega
      omega

private theorem all_true_iff_basisIndex_max :
    ∀ {k : Nat} (b : Fin k → Bool),
      ((List.finRange k).all b = true) ↔ (basisIndex b).val + 1 = 2 ^ k
  | 0, _ => by simp [basisIndex]
  | k + 1, b => by
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
      have hsub_lt := (basisIndex (fun i : Fin k => b i.succ)).isLt
      have ih := all_true_iff_basisIndex_max (fun i : Fin k => b i.succ)
      rw [List.finRange_succ, List.all_cons, List.all_map]
      simp only [Function.comp_def, Bool.and_eq_true, basisIndex]
      cases hb0 : b 0 with
      | false =>
          simp only [Bool.false_eq_true, false_and, ↓reduceIte, false_iff]; omega
      | true =>
          simp only [true_and, ↓reduceIte, ih]
          constructor <;> intro h <;> omega

/-- Exact action of `compileControlledBinInc`: increments `reg` modulo `2^k` iff `x en = true`,
    leaving `en`, all `scratch`, and every outside wire untouched. -/
theorem compileControlledBinInc_action {n : Nat} :
    ∀ {k : Nat} (en : Fin n) (reg : Fin k → Fin n) (scratch : List (Fin n)) (x : Fin n → Bool),
      k + 1 ≤ scratch.length + 2 →
      (en :: regWireList reg ++ scratch).Nodup →
      (∀ s ∈ scratch, x s = false) →
      toffoliCircuitAction (compileControlledBinInc en reg scratch) x =
        if x en then setRegBits reg (basisBits (binIncFin (basisIndex (readRegBits reg x)))) x else x
  | 0, en, reg, _, x, _, _, _ => by
      simp only [compileControlledBinInc, toffoliCircuitAction]
      cases x en with
      | false => rfl
      | true =>
          simp only [↓reduceIte]
          funext w; rw [setRegBits_outside _ _ (fun j => j.elim0)]
  | k + 1, en, reg, scratch, x, hlen, hnd, hzero => by
      let regTail : Fin k → Fin n := fun i => reg i.succ
      have hrw_reg : regWireList reg = reg 0 :: regWireList regTail := by
        unfold regWireList; rw [List.finRange_succ, List.map_cons, List.map_map]; rfl
      rw [hrw_reg] at hnd
      have hnd_e := List.nodup_cons.mp (by simpa [List.cons_append] using hnd :
        (en :: (reg 0 :: (regWireList regTail ++ scratch))).Nodup)
      have hnd_0 := List.nodup_cons.mp hnd_e.2
      have hne_en0 : en ≠ reg 0 := fun h => hnd_e.1 (by simp [h])
      have hnd_lo : ((en :: regWireList regTail) ++ scratch ++ [reg 0]).Nodup := by
        rw [List.nodup_append]
        refine ⟨?_, nodup_single _, fun a ha b hb => ?_⟩
        · rw [List.cons_append, List.nodup_cons]
          exact ⟨fun hm => hnd_e.1 (List.mem_cons_of_mem (reg 0) hm), hnd_0.2⟩
        · simp only [List.mem_singleton] at hb; subst hb
          intro heq; subst heq
          rcases List.mem_append.mp ha with ha1 | haS
          · rcases List.mem_cons.mp ha1 with h1 | h2
            · exact hne_en0 h1.symm
            · exact hnd_0.1 (List.mem_append_left scratch h2)
          · exact hnd_0.1 (List.mem_append_right _ haS)
      have hnd_tail : (en :: regWireList regTail ++ scratch).Nodup := by
        rw [List.cons_append, List.nodup_cons]
        exact ⟨fun hm => hnd_e.1 (List.mem_cons_of_mem (reg 0) hm), hnd_0.2⟩
      have hreg_inj : Function.Injective reg := by
        apply nodup_regWireList_inj; rw [hrw_reg]
        exact List.nodup_cons.mpr ⟨fun hm => hnd_0.1 (List.mem_append_left scratch hm),
          (List.nodup_append.mp hnd_0.2).1⟩
      have htail_inj : Function.Injective regTail := fun a b h => Fin.succ_inj.mp (hreg_inj h)
      let loCtrls : List (Fin n × Bool) := (en, true) :: (List.finRange k).map (fun i => (reg i.succ, true))
      have hlo_len : loCtrls.length ≤ scratch.length + 2 := by
        simp only [loCtrls, List.length_cons, List.length_map, List.length_finRange]; omega
      have hlo_fst : loCtrls.map Prod.fst = en :: regWireList regTail := by
        simp [loCtrls, regWireList, regTail, List.map_map, Function.comp_def]
      have hlo_nd : (loCtrls.map Prod.fst ++ scratch ++ [reg 0]).Nodup := by rw [hlo_fst]; exact hnd_lo
      have hlo_match : ctrlsMatchWires loCtrls x = (x en && (List.finRange k).all (fun i => x (reg i.succ))) := by
        unfold ctrlsMatchWires; simp only [loCtrls, List.all_cons, beq_true, List.all_map]
        rfl
      simp only [compileControlledBinInc, toffoliCircuitAction_append]
      rw [mcxCleanWires_action_on_zero_scratch loCtrls scratch (reg 0) x hlo_len hlo_nd hzero, hlo_match]
      let allLo := (List.finRange k).all (fun i : Fin k => x (reg i.succ))
      let x1 := if x en && allLo then toggleWireBit x (reg 0) else x
      have hx1_sc : ∀ s ∈ scratch, x1 s = false := fun s hs => by
        have hne : s ≠ reg 0 := fun h => hnd_0.1 (h ▸ List.mem_append_right _ hs)
        dsimp only [x1]; cases (x en && allLo) <;> simp [toggleWireBit, hne, hzero s hs]
      have hx1_en : x1 en = x en := by
        dsimp only [x1]; cases (x en && allLo) <;> simp [toggleWireBit, hne_en0]
      have hx1_tail : readRegBits regTail x1 = readRegBits regTail x := by
        funext i; dsimp only [readRegBits, regTail, x1]
        have hne : reg i.succ ≠ reg 0 := fun h => by have := hreg_inj h; exact Fin.succ_ne_zero i this
        cases (x en && allLo) <;> simp [toggleWireBit, hne]
      rw [compileControlledBinInc_action en regTail scratch x1 (by omega) hnd_tail hx1_sc, hx1_en, hx1_tail]
      cases hen : x en with
      | false =>
          simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, x1, hen]
      | true =>
          simp only [↓reduceIte]
          -- Show bit-vector after incrementing equals `basisBits (binIncFin (basisIndex (readRegBits reg x)))`
          let bAll := readRegBits reg x
          let bLo := readRegBits regTail x
          have hall_iff : (allLo = true) ↔ (basisIndex bLo).val + 1 = 2 ^ k :=
            all_true_iff_basisIndex_max bLo
          let targetBits : Fin (k + 1) → Bool := Fin.cases (xor (bAll 0) allLo) (basisBits (binIncFin (basisIndex bLo)))
          have htarget_eq : targetBits = basisBits (binIncFin (basisIndex bAll)) := by
            have hbi_val : ∀ f : Fin (k + 1) → Bool,
                (basisIndex f).val =
                  if f 0 then 2 ^ k + (basisIndex (fun i : Fin k => f i.succ)).val
                  else (basisIndex (fun i : Fin k => f i.succ)).val := fun f => by
              simp only [basisIndex]; cases f 0 <;> rfl
            apply basisIndex_injective
            rw [basisIndex_basisBits]
            apply Fin.ext
            simp only [binIncFin]
            rw [hbi_val targetBits, hbi_val bAll]
            have hsub_val : (basisIndex (fun i : Fin k => targetBits i.succ)).val =
                ((basisIndex bLo).val + 1) % 2 ^ k := by
              have h1 : (fun i : Fin k => targetBits i.succ) = basisBits (binIncFin (basisIndex bLo)) := rfl
              rw [h1, basisIndex_basisBits]; rfl
            have h0_val : targetBits 0 = xor (bAll 0) allLo := rfl
            have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
            have hsub_lt := (basisIndex bLo).isLt
            have hbLo_val : (basisIndex (fun i : Fin k => bAll i.succ)).val = (basisIndex bLo).val := rfl
            rw [h0_val, hsub_val, hbLo_val]
            cases hall : allLo with
            | true =>
                have hmax : (basisIndex bLo).val + 1 = 2 ^ k := hall_iff.mp hall
                have hmod0 : ((basisIndex bLo).val + 1) % 2 ^ k = 0 := by rw [hmax, Nat.mod_self]
                cases hb0 : bAll 0 with
                | false =>
                    simp only [Bool.false_bne, Bool.false_eq_true, ↓reduceIte, hmod0, Nat.add_zero]
                    rw [hmax, Nat.mod_eq_of_lt (by omega : 2 ^ k < 2 ^ (k + 1))]
                | true =>
                    simp only [Bool.true_bne, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hmod0]
                    have hsum : 2 ^ k + (basisIndex bLo).val + 1 = 2 ^ (k + 1) := by omega
                    rw [hsum, Nat.mod_self]
            | false =>
                have hnotmax : (basisIndex bLo).val + 1 < 2 ^ k := by
                  by_cases hlt : (basisIndex bLo).val + 1 < 2 ^ k
                  · exact hlt
                  · exfalso
                    have heq : (basisIndex bLo).val + 1 = 2 ^ k := by omega
                    have := hall_iff.mpr heq; rw [hall] at this; cases this
                have hmod1 : ((basisIndex bLo).val + 1) % 2 ^ k = (basisIndex bLo).val + 1 :=
                  Nat.mod_eq_of_lt hnotmax
                cases hb0 : bAll 0 with
                | false =>
                    simp only [Bool.bne_false, Bool.false_eq_true, ↓reduceIte, hmod1]
                    rw [Nat.mod_eq_of_lt (by omega : (basisIndex bLo).val + 1 < 2 ^ (k + 1))]
                | true =>
                    simp only [Bool.bne_false, ↓reduceIte, hmod1]
                    have hlt2 : 2 ^ k + (basisIndex bLo).val + 1 < 2 ^ (k + 1) := by omega
                    rw [Nat.mod_eq_of_lt hlt2]; omega
          rw [← htarget_eq]
          funext w
          by_cases hw0 : w = reg 0
          · subst hw0
            rw [setRegBits_outside _ _ (fun i h => Fin.succ_ne_zero i (hreg_inj h)),
              setRegBits_apply hreg_inj]
            dsimp only [x1, targetBits, bAll, readRegBits]
            simp only [hen, Bool.true_and, Fin.cases_zero]
            cases allLo <;> simp [toggleWireBit]
          · by_cases hwt : ∃ i : Fin k, regTail i = w
            · obtain ⟨i, rfl⟩ := hwt
              rw [setRegBits_apply htail_inj]
              change basisBits (binIncFin (basisIndex bLo)) i = setRegBits reg targetBits x (reg i.succ)
              rw [setRegBits_apply hreg_inj]; rfl
            · have hneT : ∀ i : Fin k, regTail i ≠ w := fun i h => hwt ⟨i, h⟩
              have hneR : ∀ i : Fin (k + 1), reg i ≠ w := fun i =>
                Fin.cases (Ne.symm hw0) (fun j => hneT j) i
              rw [setRegBits_outside _ _ hneT, setRegBits_outside _ _ hneR]
              dsimp only [x1]; cases (x en && allLo) <;> simp [toggleWireBit, hw0]

/-- **Clean `O(k^2)` Controlled Modular Increment (`compileControlledInc`)**:
    Given `M` with `M + 1 < 2^k`, increments `cntReg` modulo `M + 1` (`HeavyTailQCL.modInc`) iff
    `en = true`, restoring `wrapFlag` and all `scratch` wires to `false`, in
    `≤ 4 * k^2 + 14 * k + 10` elementary `{X, CNOT, Toffoli}` gates. -/
def compileControlledInc {k n : Nat} (M : Nat) (hM : M + 1 < 2 ^ k)
    (en : Fin n) (cntReg : Fin k → Fin n) (wrapFlag : Fin n) (scratch : List (Fin n)) :
    CircuitCode n :=
  let patM1 := basisBits (⟨M + 1, hM⟩ : Fin (2 ^ k))
  let pat0 := basisBits (zeroBasis k)
  compileControlledBinInc en cntReg scratch ++
  mcxCleanWires ((en, true) :: regMatchPattern cntReg patM1) scratch wrapFlag ++
  compileControlledXorMask wrapFlag cntReg patM1 ++
  mcxCleanWires ((en, true) :: regMatchPattern cntReg pat0) scratch wrapFlag

theorem compileControlledInc_toffoliOnly {k n : Nat} (M : Nat) (hM : M + 1 < 2 ^ k)
    (en : Fin n) (cntReg : Fin k → Fin n) (wrapFlag : Fin n) (scratch : List (Fin n)) :
    isToffoliOnlyCircuit (compileControlledInc M hM en cntReg wrapFlag scratch) :=
  isToffoliOnlyCircuit_append
    (isToffoliOnlyCircuit_append
      (isToffoliOnlyCircuit_append (compileControlledBinInc_toffoliOnly en cntReg scratch)
        (mcxCleanWires_toffoliOnly _ _ _))
      (compileControlledXorMask_toffoliOnly _ _ _))
    (mcxCleanWires_toffoliOnly _ _ _)

theorem compileControlledInc_length_le {k n : Nat} (M : Nat) (hM : M + 1 < 2 ^ k)
    (en : Fin n) (cntReg : Fin k → Fin n) (wrapFlag : Fin n) (scratch : List (Fin n)) :
    (compileControlledInc M hM en cntReg wrapFlag scratch).length ≤ 4 * k * k + 14 * k + 10 := by
  unfold compileControlledInc; simp only [List.length_append]
  have h1 := compileControlledBinInc_length_le en cntReg scratch
  have h2 := mcxCleanWires_length_le_4k1
    ((en, true) :: regMatchPattern cntReg (basisBits (⟨M + 1, hM⟩ : Fin (2 ^ k)))) scratch wrapFlag
  have h3 := compileControlledXorMask_length_le wrapFlag cntReg (basisBits (⟨M + 1, hM⟩ : Fin (2 ^ k)))
  have h4 := mcxCleanWires_length_le_4k1
    ((en, true) :: regMatchPattern cntReg (basisBits (zeroBasis k))) scratch wrapFlag
  simp only [List.length_cons, regMatchPattern_length] at h2 h4
  omega

/-- Exact zero-garbage action of `compileControlledInc`: for any counter value `cnt ≤ M`,
    updates `cntReg` to `modInc cnt` iff `x en = true`, restoring `wrapFlag = false` and `scratch = 0`. -/
theorem compileControlledInc_action {k n : Nat} (M : Nat) (hM : M + 1 < 2 ^ k)
    (en : Fin n) (cntReg : Fin k → Fin n) (wrapFlag : Fin n) (scratch : List (Fin n))
    (x : Fin n → Bool) (cnt : Fin (M + 1))
    (hcnt : readRegBits cntReg x = basisBits (⟨cnt.val, by omega⟩ : Fin (2 ^ k)))
    (hlen : k + 1 ≤ scratch.length + 2)
    (hnd : (en :: regWireList cntReg ++ scratch ++ [wrapFlag]).Nodup)
    (hwf0 : x wrapFlag = false)
    (hzero : ∀ s ∈ scratch, x s = false) :
    toffoliCircuitAction (compileControlledInc M hM en cntReg wrapFlag scratch) x =
      if x en then
        setRegBits cntReg (basisBits (⟨(modInc cnt).val, by have := (modInc cnt).isLt; omega⟩ : Fin (2 ^ k))) x
      else x := by
  have hnd_split := List.nodup_append.mp hnd
  have hnd_bin : (en :: regWireList cntReg ++ scratch).Nodup := hnd_split.1
  have hcnt_inj : Function.Injective cntReg := by
    apply nodup_regWireList_inj
    have h1 := (List.nodup_cons.mp (by simpa [List.cons_append] using hnd_bin :
      (en :: (regWireList cntReg ++ scratch)).Nodup)).2
    exact (List.nodup_append.mp h1).1
  have hne_wf_en : wrapFlag ≠ en := fun h =>
    hnd_split.2.2 en (List.mem_append_left scratch List.mem_cons_self) wrapFlag List.mem_cons_self h.symm
  have hne_wf_cnt : ∀ j : Fin k, wrapFlag ≠ cntReg j := fun j h =>
    hnd_split.2.2 (cntReg j) (List.mem_append_left scratch (List.mem_cons_of_mem en (by simp [regWireList])))
      wrapFlag List.mem_cons_self h.symm
  have hne_wf_sc : ∀ s ∈ scratch, wrapFlag ≠ s := fun s hs h =>
    hnd_split.2.2 s (List.mem_append_right _ hs) wrapFlag List.mem_cons_self h.symm
  have hne_en_cnt : ∀ j : Fin k, cntReg j ≠ en := fun j h => by
    have hc := List.nodup_cons.mp (by simpa [List.cons_append] using hnd_bin :
      (en :: (regWireList cntReg ++ scratch)).Nodup)
    exact hc.1 (List.mem_append_left scratch (h ▸ by simp [regWireList]))
  have hne_sc_cnt : ∀ s ∈ scratch, ∀ j : Fin k, cntReg j ≠ s := fun s hs j h => by
    have hc := (List.nodup_cons.mp (by simpa [List.cons_append] using hnd_bin :
      (en :: (regWireList cntReg ++ scratch)).Nodup)).2
    exact (List.nodup_append.mp hc).2.2 (cntReg j) (by simp [regWireList]) s hs h
  have hnd_pat : ∀ pat,
      (((en, true) :: regMatchPattern cntReg pat).map Prod.fst ++ scratch ++ [wrapFlag]).Nodup := fun pat => by
    simp only [List.map_cons, regMatchPattern_fst]; exact hnd
  have hlen_pat : ∀ pat, ((en, true) :: regMatchPattern cntReg pat).length ≤ scratch.length + 2 := fun pat => by
    simp only [List.length_cons, regMatchPattern_length]; exact hlen
  let patM1 := basisBits (⟨M + 1, hM⟩ : Fin (2 ^ k))
  let pat0 := basisBits (zeroBasis k)
  unfold compileControlledInc
  simp only [toffoliCircuitAction_append]
  rw [compileControlledBinInc_action en cntReg scratch x hlen hnd_bin hzero]
  cases hen : x en with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [mcxCleanWires_action_on_zero_scratch _ _ _ x (hlen_pat _) (hnd_pat _) hzero]
      have hcm1 : ctrlsMatchWires ((en, true) :: regMatchPattern cntReg patM1) x = false := by
        simp [ctrlsMatchWires, hen]
      rw [hcm1]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [compileControlledXorMask_action wrapFlag cntReg patM1 x hcnt_inj hne_wf_cnt, hwf0]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [mcxCleanWires_action_on_zero_scratch _ _ _ x (hlen_pat _) (hnd_pat _) hzero]
      have hcm2 : ctrlsMatchWires ((en, true) :: regMatchPattern cntReg pat0) x = false := by
        simp [ctrlsMatchWires, hen]
      rw [hcm2]; simp only [Bool.false_eq_true, ↓reduceIte]
  | true =>
      simp only [↓reduceIte]
      have hcnt1_val : binIncFin (basisIndex (readRegBits cntReg x)) = ⟨cnt.val + 1, by omega⟩ := by
        rw [hcnt, basisIndex_basisBits]
        apply Fin.ext; simp only [binIncFin]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hcnt1_val]
      let x1 := setRegBits cntReg (basisBits (⟨cnt.val + 1, by omega⟩ : Fin (2 ^ k))) x
      have hx1_en : x1 en = true := by
        dsimp only [x1]; rw [setRegBits_outside _ _ hne_en_cnt, hen]
      have hx1_wf : x1 wrapFlag = false := by
        dsimp only [x1]; rw [setRegBits_outside _ _ (fun j => (hne_wf_cnt j).symm), hwf0]
      have hx1_sc : ∀ s ∈ scratch, x1 s = false := fun s hs => by
        dsimp only [x1]; rw [setRegBits_outside _ _ (hne_sc_cnt s hs), hzero s hs]
      have hx1_cnt : readRegBits cntReg x1 = basisBits (⟨cnt.val + 1, by omega⟩ : Fin (2 ^ k)) :=
        readRegBits_setRegBits hcnt_inj _ x
      rw [mcxCleanWires_action_on_zero_scratch _ _ _ x1 (hlen_pat _) (hnd_pat _) hx1_sc]
      have hcm1 : ctrlsMatchWires ((en, true) :: regMatchPattern cntReg patM1) x1 =
          decide (cnt.val = M) := by
        unfold ctrlsMatchWires
        simp only [List.all_cons, hx1_en, beq_true, Bool.true_and]
        rw [show ((regMatchPattern cntReg patM1).all (fun wb => x1 wb.1 == wb.2)) =
            ctrlsMatchWires (regMatchPattern cntReg patM1) x1 from rfl,
          ctrlsMatchWires_regMatchPattern, hx1_cnt]
        by_cases hcm : cnt.val = M
        · rw [decide_eq_true hcm, decide_eq_true (congrArg basisBits (Fin.ext (by simp [hcm])))]
        · rw [decide_eq_false hcm, decide_eq_false (fun heq => by
            have := congrArg Fin.val (basisBits_injective heq); simp only at this; omega)]
      rw [hcm1]
      by_cases hwrap : cnt.val = M
      · -- Wrap case: `cnt = M`, so `cnt + 1 = M + 1 ↦ 0 = modInc cnt`.
        rw [decide_eq_true hwrap]; simp only [↓reduceIte]
        have htf : toggleWireBit x1 wrapFlag wrapFlag = true := by simp [toggleWireBit, hx1_wf]
        rw [compileControlledXorMask_action wrapFlag cntReg patM1 (toggleWireBit x1 wrapFlag) hcnt_inj hne_wf_cnt,
          htf]; simp only [↓reduceIte]
        let x2 := xorRegBits cntReg patM1 (toggleWireBit x1 wrapFlag)
        have hx2_en : x2 en = true := by
          dsimp only [x2]; rw [xorRegBits_outside _ _ hne_en_cnt]
          simp [toggleWireBit, hne_wf_en.symm, hx1_en]
        have hx2_sc : ∀ s ∈ scratch, x2 s = false := fun s hs => by
          dsimp only [x2]; rw [xorRegBits_outside _ _ (hne_sc_cnt s hs)]
          simp [toggleWireBit, (hne_wf_sc s hs).symm, hx1_sc s hs]
        have hx2_cnt : readRegBits cntReg x2 = pat0 := by
          funext j; dsimp only [readRegBits, x2]
          rw [xorRegBits_apply hcnt_inj]
          simp only [toggleWireBit, (hne_wf_cnt j).symm, ↓reduceIte]
          have hj1 : x1 (cntReg j) = patM1 j := by
            have := congrFun hx1_cnt j; simp only [readRegBits] at this; rw [this]
            exact congrFun (congrArg basisBits (Fin.ext (by simp [hwrap]))) j
          rw [hj1]; simp only [pat0, basisBits_zeroBasis]; cases patM1 j <;> rfl
        rw [mcxCleanWires_action_on_zero_scratch _ _ _ x2 (hlen_pat _) (hnd_pat _) hx2_sc]
        have hcm2 : ctrlsMatchWires ((en, true) :: regMatchPattern cntReg pat0) x2 = true := by
          unfold ctrlsMatchWires
          simp only [List.all_cons, hx2_en, beq_true, Bool.true_and]
          rw [show ((regMatchPattern cntReg pat0).all (fun wb => x2 wb.1 == wb.2)) =
              ctrlsMatchWires (regMatchPattern cntReg pat0) x2 from rfl,
            ctrlsMatchWires_regMatchPattern, hx2_cnt]; simp
        rw [hcm2]; simp only [↓reduceIte]
        have hmod : (modInc cnt).val = 0 := by simp [modInc, hwrap]
        funext w
        by_cases hmw : ∃ j : Fin k, cntReg j = w
        · obtain ⟨j, rfl⟩ := hmw
          rw [setRegBits_apply hcnt_inj]
          simp only [toggleWireBit, (hne_wf_cnt j).symm, ↓reduceIte]
          have := congrFun hx2_cnt j; simp only [readRegBits] at this; rw [this]
          exact congrFun (congrArg basisBits (Fin.ext (by simp [zeroBasis, hmod]))) j
        · have hneC : ∀ j : Fin k, cntReg j ≠ w := fun j h => hmw ⟨j, h⟩
          rw [setRegBits_outside _ _ hneC]
          by_cases hwf : w = wrapFlag
          · subst hwf
            simp only [toggleWireBit, ↓reduceIte, x2, xorRegBits_outside _ _ hneC, hx1_wf,
              Bool.not_false, Bool.not_true, hwf0]
          · simp only [toggleWireBit, hwf, ↓reduceIte, x2, xorRegBits_outside _ _ hneC, x1,
              setRegBits_outside _ _ hneC]
      · -- Non-wrap case: `cnt < M`, so `cnt + 1 ∈ {1, ..., M} = modInc cnt`.
        rw [decide_eq_false hwrap]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [compileControlledXorMask_action wrapFlag cntReg patM1 x1 hcnt_inj hne_wf_cnt, hx1_wf]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [mcxCleanWires_action_on_zero_scratch _ _ _ x1 (hlen_pat _) (hnd_pat _) hx1_sc]
        have hcm2 : ctrlsMatchWires ((en, true) :: regMatchPattern cntReg pat0) x1 = false := by
          unfold ctrlsMatchWires
          simp only [List.all_cons, hx1_en, beq_true, Bool.true_and]
          rw [show ((regMatchPattern cntReg pat0).all (fun wb => x1 wb.1 == wb.2)) =
              ctrlsMatchWires (regMatchPattern cntReg pat0) x1 from rfl,
            ctrlsMatchWires_regMatchPattern, hx1_cnt]
          rw [decide_eq_false (fun heq => by
            have := congrArg Fin.val (basisBits_injective heq); simp [zeroBasis] at this)]
        rw [hcm2]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hmod : (modInc cnt).val = cnt.val + 1 := by
          simp only [modInc]; exact Nat.mod_eq_of_lt (by have := cnt.isLt; omega)
        dsimp only [x1]
        congr 2; exact Fin.ext hmod.symm

/-! #### Width relaxation `M + 1 ≤ 2^k` for the controlled modular increment

`compileControlledInc` first increments the register in binary and then detects the transient
value `M + 1` (pattern `patM1`) to reset it to `0`. That transient sentinel must be a distinct
register value, which is exactly why `compileControlledInc` needs `M + 1 < 2^k`. At the boundary
`M + 1 = 2^k` no sentinel is needed: binary increment modulo `2^k` already IS increment modulo
`M + 1`. `compileControlledIncLe` uses `compileControlledInc` strictly below the boundary and the
bare `compileControlledBinInc` at it, so `M + 1 ≤ 2^k` (values `0..M` fit) suffices. -/

/-- Controlled modular increment modulo `M + 1` under the tight width `M + 1 ≤ 2^k`. -/
def compileControlledIncLe {k n : Nat} (M : Nat) (_hM : M + 1 ≤ 2 ^ k)
    (en : Fin n) (cntReg : Fin k → Fin n) (wrapFlag : Fin n) (scratch : List (Fin n)) :
    CircuitCode n :=
  if h : M + 1 < 2 ^ k then compileControlledInc M h en cntReg wrapFlag scratch
  else compileControlledBinInc en cntReg scratch

theorem compileControlledIncLe_toffoliOnly {k n : Nat} (M : Nat) (hM : M + 1 ≤ 2 ^ k)
    (en : Fin n) (cntReg : Fin k → Fin n) (wrapFlag : Fin n) (scratch : List (Fin n)) :
    isToffoliOnlyCircuit (compileControlledIncLe M hM en cntReg wrapFlag scratch) := by
  unfold compileControlledIncLe
  split
  · exact compileControlledInc_toffoliOnly _ _ _ _ _ _
  · exact compileControlledBinInc_toffoliOnly _ _ _

theorem compileControlledIncLe_length_le {k n : Nat} (M : Nat) (hM : M + 1 ≤ 2 ^ k)
    (en : Fin n) (cntReg : Fin k → Fin n) (wrapFlag : Fin n) (scratch : List (Fin n)) :
    (compileControlledIncLe M hM en cntReg wrapFlag scratch).length ≤ 4 * k * k + 14 * k + 10 := by
  unfold compileControlledIncLe
  split
  · exact compileControlledInc_length_le _ _ _ _ _ _
  · have := compileControlledBinInc_length_le en cntReg scratch; omega

/-- Exact zero-garbage action of `compileControlledIncLe`, identical to
    `compileControlledInc_action` but under `M + 1 ≤ 2^k`. -/
theorem compileControlledIncLe_action {k n : Nat} (M : Nat) (hM : M + 1 ≤ 2 ^ k)
    (en : Fin n) (cntReg : Fin k → Fin n) (wrapFlag : Fin n) (scratch : List (Fin n))
    (x : Fin n → Bool) (cnt : Fin (M + 1))
    (hcnt : readRegBits cntReg x = basisBits (⟨cnt.val, by omega⟩ : Fin (2 ^ k)))
    (hlen : k + 1 ≤ scratch.length + 2)
    (hnd : (en :: regWireList cntReg ++ scratch ++ [wrapFlag]).Nodup)
    (hwf0 : x wrapFlag = false)
    (hzero : ∀ s ∈ scratch, x s = false) :
    toffoliCircuitAction (compileControlledIncLe M hM en cntReg wrapFlag scratch) x =
      if x en then
        setRegBits cntReg (basisBits (⟨(modInc cnt).val, by have := (modInc cnt).isLt; omega⟩ : Fin (2 ^ k))) x
      else x := by
  unfold compileControlledIncLe
  by_cases h : M + 1 < 2 ^ k
  · simp only [h, ↓reduceDIte]
    exact compileControlledInc_action M h en cntReg wrapFlag scratch x cnt hcnt hlen hnd hwf0 hzero
  · simp only [h, ↓reduceDIte]
    have hEq : 2 ^ k = M + 1 := by omega
    rw [compileControlledBinInc_action en cntReg scratch x hlen (List.nodup_append.mp hnd).1 hzero,
      hcnt, basisIndex_basisBits]
    have hinc : binIncFin (⟨cnt.val, by omega⟩ : Fin (2 ^ k)) =
        ⟨(modInc cnt).val, by have := (modInc cnt).isLt; omega⟩ := by
      apply Fin.ext
      show (cnt.val + 1) % 2 ^ k = (cnt.val + 1) % (M + 1)
      rw [hEq]
    rw [hinc]

/-! #### Packed Contiguous Wire Layout (`htCleanWidth`, `encodeHTState`) & `Syntax.RealizesCatalytic` Bridge -/

/-- Total clean ancilla qubits `a = 3s + 2 hBits + 2 kStall + 2 kShift + 11 = O(log n)` inside
    the `(1 + a + c)`-qubit catalytic layout matching `Syntax.RealizesCatalytic`. -/
def htCleanWidth (s hBits kStall kShift : Nat) : Nat :=
  s + kStall + kShift + 3 + s + hBits + 4 + (s + hBits + kStall + kShift + 4)

/-- Ambient qubit count `N = 1 + a + c` (wire `0` = output, `1..a` = clean, `1+a..a+c` = catalyst). -/
abbrev htTotalWires (s hBits c kStall kShift : Nat) : Nat :=
  1 + htCleanWidth s hBits kStall kShift + c

/-- Contiguous wire slice `[base .. base + len)` inside `Fin N`. -/
def sliceFin (N base len : Nat) (h : base + len ≤ N) : Fin len → Fin N :=
  fun i => ⟨base + i.val, by omega⟩

theorem sliceFin_inj {N base len : Nat} (h : base + len ≤ N) :
    Function.Injective (sliceFin N base len h) := fun a b hab =>
  Fin.ext (by have := congrArg Fin.val hab; dsimp [sliceFin] at this; omega)

theorem mem_regWireList_sliceFin {N base len : Nat} (h : base + len ≤ N) (w : Fin N) :
    w ∈ regWireList (sliceFin N base len h) ↔ base ≤ w.val ∧ w.val < base + len := by
  simp only [regWireList, List.mem_map, List.mem_finRange, true_and, sliceFin]
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨by dsimp only; omega, by have := i.isLt; dsimp only; omega⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨w.val - base, by omega⟩, Fin.ext (by dsimp only; omega)⟩

/-- Helper proving a concatenation of contiguous non-overlapping `Fin N` ranges is `Nodup`. -/
private theorem nodup_of_val_range {N : Nat} {A B : List (Fin N)} {cut : Nat}
    (hA : A.Nodup) (hB : B.Nodup)
    (hAlt : ∀ w ∈ A, w.val < cut) (hBge : ∀ w ∈ B, cut ≤ w.val) :
    (A ++ B).Nodup :=
  List.nodup_append.mpr ⟨hA, hB, fun a ha b hb heq => by
    have := hAlt a ha; have := hBge b hb; subst heq; omega⟩

-- Concrete register projections in `Fin (htTotalWires s hBits c kStall kShift)`
def htOutWire (s hBits c kStall kShift : Nat) : Fin (htTotalWires s hBits c kStall kShift) :=
  ⟨0, by unfold htTotalWires htCleanWidth; omega⟩

def htOutReg (s hBits c kStall kShift : Nat) : Fin 1 → Fin (htTotalWires s hBits c kStall kShift) :=
  sliceFin _ 0 1 (by unfold htTotalWires htCleanWidth; omega)

def htCfgReg (s hBits c kStall kShift : Nat) : Fin s → Fin (htTotalWires s hBits c kStall kShift) :=
  sliceFin _ 1 s (by unfold htTotalWires htCleanWidth; omega)

def htStallReg (s hBits c kStall kShift : Nat) : Fin kStall → Fin (htTotalWires s hBits c kStall kShift) :=
  sliceFin _ (1 + s) kStall (by unfold htTotalWires htCleanWidth; omega)

def htShiftReg (s hBits c kStall kShift : Nat) : Fin kShift → Fin (htTotalWires s hBits c kStall kShift) :=
  sliceFin _ (1 + s + kStall) kShift (by unfold htTotalWires htCleanWidth; omega)

def htWinReg (s hBits c kStall kShift : Nat) : Fin 3 → Fin (htTotalWires s hBits c kStall kShift) :=
  sliceFin _ (1 + s + kStall + kShift) 3 (by unfold htTotalWires htCleanWidth; omega)

def htCfgNextReg (s hBits c kStall kShift : Nat) : Fin s → Fin (htTotalWires s hBits c kStall kShift) :=
  sliceFin _ (1 + s + kStall + kShift + 3) s (by unfold htTotalWires htCleanWidth; omega)

def htFlipAddrReg (s hBits c kStall kShift : Nat) : Fin hBits → Fin (htTotalWires s hBits c kStall kShift) :=
  sliceFin _ (1 + s + kStall + kShift + 3 + s) hBits (by unfold htTotalWires htCleanWidth; omega)

def htFlipBitWire (s hBits c kStall kShift : Nat) : Fin (htTotalWires s hBits c kStall kShift) :=
  ⟨1 + s + kStall + kShift + 3 + s + hBits, by unfold htTotalWires htCleanWidth; omega⟩

def htLutFlagWire (s hBits c kStall kShift : Nat) : Fin (htTotalWires s hBits c kStall kShift) :=
  ⟨1 + s + kStall + kShift + 3 + s + hBits + 1, by unfold htTotalWires htCleanWidth; omega⟩

def htEnFlagWire (s hBits c kStall kShift : Nat) : Fin (htTotalWires s hBits c kStall kShift) :=
  ⟨1 + s + kStall + kShift + 3 + s + hBits + 2, by unfold htTotalWires htCleanWidth; omega⟩

def htWrapFlagWire (s hBits c kStall kShift : Nat) : Fin (htTotalWires s hBits c kStall kShift) :=
  ⟨1 + s + kStall + kShift + 3 + s + hBits + 3, by unfold htTotalWires htCleanWidth; omega⟩

def htMcxScratchReg (s hBits c kStall kShift : Nat) :
    Fin (s + hBits + kStall + kShift + 4) → Fin (htTotalWires s hBits c kStall kShift) :=
  sliceFin _ (1 + s + kStall + kShift + 3 + s + hBits + 4) (s + hBits + kStall + kShift + 4)
    (by unfold htTotalWires htCleanWidth; omega)

def htMcxScratch (s hBits c kStall kShift : Nat) : List (Fin (htTotalWires s hBits c kStall kShift)) :=
  regWireList (htMcxScratchReg s hBits c kStall kShift)

def htCatReg (s hBits c kStall kShift : Nat) : Fin c → Fin (htTotalWires s hBits c kStall kShift) :=
  sliceFin _ (1 + htCleanWidth s hBits kStall kShift) c (by unfold htTotalWires; omega)

private theorem htOutReg_inj (s hBits c kStall kShift : Nat) :
    Function.Injective (htOutReg s hBits c kStall kShift) := sliceFin_inj _

private theorem htCfgReg_inj (s hBits c kStall kShift : Nat) :
    Function.Injective (htCfgReg s hBits c kStall kShift) := sliceFin_inj _

private theorem htStallReg_inj (s hBits c kStall kShift : Nat) :
    Function.Injective (htStallReg s hBits c kStall kShift) := sliceFin_inj _

private theorem htShiftReg_inj (s hBits c kStall kShift : Nat) :
    Function.Injective (htShiftReg s hBits c kStall kShift) := sliceFin_inj _

private theorem htCatReg_inj (s hBits c kStall kShift : Nat) :
    Function.Injective (htCatReg s hBits c kStall kShift) := sliceFin_inj _

/-- Extract the `ObliviousStepRegs` bundle from the packed `(1 + a + c)` layout. -/
def htStepRegs (s hBits c kStall kShift : Nat) :
    ObliviousStepRegs (htTotalWires s hBits c kStall kShift) s hBits c where
  cfg := htCfgReg s hBits c kStall kShift
  cat := htCatReg s hBits c kStall kShift
  win := htWinReg s hBits c kStall kShift
  cfgNext := htCfgNextReg s hBits c kStall kShift
  flipAddr := htFlipAddrReg s hBits c kStall kShift
  flipBit := htFlipBitWire s hBits c kStall kShift
  lutFlag := htLutFlagWire s hBits c kStall kShift
  mcxScratch := htMcxScratch s hBits c kStall kShift

theorem htMcxScratch_length (s hBits c kStall kShift : Nat) :
    (htMcxScratch s hBits c kStall kShift).length = s + hBits + kStall + kShift + 4 := by
  simp [htMcxScratch, regWireList]

theorem htStepRegs_valid (s hBits c kStall kShift : Nat) :
    (htStepRegs s hBits c kStall kShift).Valid := by
  refine ⟨?_, ?_, ?_⟩
  · -- Prove `allWires.Nodup` directly from disjoint contiguous `.val` intervals.
    unfold ObliviousStepRegs.allWires htStepRegs htCfgReg htCatReg htWinReg htCfgNextReg
      htFlipAddrReg htMcxScratch htMcxScratchReg
    dsimp only
    have hndCfg := regWireList_nodup_of_inj (sliceFin_inj (N := htTotalWires s hBits c kStall kShift)
      (base := 1) (len := s) (by unfold htTotalWires htCleanWidth; omega))
    have hndCat := regWireList_nodup_of_inj (sliceFin_inj (N := htTotalWires s hBits c kStall kShift)
      (base := 1 + htCleanWidth s hBits kStall kShift) (len := c) (by unfold htTotalWires; omega))
    have hndWin := regWireList_nodup_of_inj (sliceFin_inj (N := htTotalWires s hBits c kStall kShift)
      (base := 1 + s + kStall + kShift) (len := 3) (by unfold htTotalWires htCleanWidth; omega))
    have hndNext := regWireList_nodup_of_inj (sliceFin_inj (N := htTotalWires s hBits c kStall kShift)
      (base := 1 + s + kStall + kShift + 3) (len := s) (by unfold htTotalWires htCleanWidth; omega))
    have hndFA := regWireList_nodup_of_inj (sliceFin_inj (N := htTotalWires s hBits c kStall kShift)
      (base := 1 + s + kStall + kShift + 3 + s) (len := hBits) (by unfold htTotalWires htCleanWidth; omega))
    have hndSc := regWireList_nodup_of_inj (sliceFin_inj (N := htTotalWires s hBits c kStall kShift)
      (base := 1 + s + kStall + kShift + 3 + s + hBits + 4) (len := s + hBits + kStall + kShift + 4)
      (by unfold htTotalWires htCleanWidth; omega))
    have hndF : [htFlipBitWire s hBits c kStall kShift, htLutFlagWire s hBits c kStall kShift].Nodup := by
      rw [List.nodup_cons]; refine ⟨fun hm => ?_, nodup_single _⟩
      simp only [List.mem_singleton] at hm
      have hval := congrArg Fin.val hm
      have h1 : (htFlipBitWire s hBits c kStall kShift).val = 1 + s + kStall + kShift + 3 + s + hBits := rfl
      have h2 : (htLutFlagWire s hBits c kStall kShift).val = 1 + s + kStall + kShift + 3 + s + hBits + 1 := rfl
      omega
    have hmem : ∀ (base len : Nat) (h : base + len ≤ htTotalWires s hBits c kStall kShift) w,
        w ∈ regWireList (sliceFin _ base len h) → base ≤ w.val ∧ w.val < base + len :=
      fun base len h w hw => (mem_regWireList_sliceFin h w).mp hw
    have hdisj : ∀ (A B : List (Fin (htTotalWires s hBits c kStall kShift))),
        (∀ a ∈ A, ∀ b ∈ B, a.val ≠ b.val) → ∀ a ∈ A, ∀ b ∈ B, a ≠ b :=
      fun _ _ h a ha b hb heq => h a ha b hb (congrArg Fin.val heq)
    repeat rw [List.nodup_append]
    refine ⟨⟨⟨⟨⟨⟨hndCfg, hndCat, hdisj _ _ (fun a ha b hb => by
        have := hmem _ _ _ a ha; have := hmem _ _ _ b hb; unfold htCleanWidth at *; omega)⟩,
      hndWin, hdisj _ _ (fun a ha b hb => by
        have hb' := hmem _ _ _ b hb
        rcases List.mem_append.mp ha with h1 | h2
        · have := hmem _ _ _ a h1; omega
        · have := hmem _ _ _ a h2; unfold htCleanWidth at *; omega)⟩,
      hndNext, hdisj _ _ (fun a ha b hb => by
        have hb' := hmem _ _ _ b hb
        simp only [List.mem_append] at ha
        rcases ha with (h1 | h2) | h3
        · have := hmem _ _ _ a h1; omega
        · have := hmem _ _ _ a h2; unfold htCleanWidth at *; omega
        · have := hmem _ _ _ a h3; omega)⟩,
      hndFA, hdisj _ _ (fun a ha b hb => by
        have hb' := hmem _ _ _ b hb
        simp only [List.mem_append] at ha
        rcases ha with ((h1 | h2) | h3) | h4
        · have := hmem _ _ _ a h1; omega
        · have := hmem _ _ _ a h2; unfold htCleanWidth at *; omega
        · have := hmem _ _ _ a h3; omega
        · have := hmem _ _ _ a h4; omega)⟩,
      hndF, hdisj _ _ (fun a ha b hb => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        have hbv : b.val = 1 + s + kStall + kShift + 3 + s + hBits ∨
            b.val = 1 + s + kStall + kShift + 3 + s + hBits + 1 := by
          rcases hb with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
        simp only [List.mem_append] at ha
        rcases ha with (((h1 | h2) | h3) | h4) | h5
        · have := hmem _ _ _ a h1; omega
        · have := hmem _ _ _ a h2; unfold htCleanWidth at *; omega
        · have := hmem _ _ _ a h3; omega
        · have := hmem _ _ _ a h4; omega
        · have := hmem _ _ _ a h5; omega)⟩,
      hndSc, hdisj _ _ (fun a ha b hb => by
        have hb' := hmem _ _ _ b hb
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with ((((h1 | h2) | h3) | h4) | h5) | (rfl | rfl)
        · have := hmem _ _ _ a h1; omega
        · have := hmem _ _ _ a h2; unfold htCleanWidth at *; omega
        · have := hmem _ _ _ a h3; omega
        · have := hmem _ _ _ a h4; omega
        · have := hmem _ _ _ a h5; omega
        · simp only [htFlipBitWire]; omega
        · simp only [htLutFlagWire]; omega)⟩
  · unfold htStepRegs; dsimp only; rw [htMcxScratch_length]; omega
  · unfold htStepRegs; dsimp only; rw [htMcxScratch_length]; omega

theorem htEnFlag_notin_stepRegs (s hBits c kStall kShift : Nat) :
    htEnFlagWire s hBits c kStall kShift ∉ (htStepRegs s hBits c kStall kShift).allWires := by
  intro hm
  unfold ObliviousStepRegs.allWires htStepRegs htCfgReg htCatReg htWinReg htCfgNextReg
    htFlipAddrReg htMcxScratch htMcxScratchReg at hm
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
  have hev : (htEnFlagWire s hBits c kStall kShift).val = 1 + s + kStall + kShift + 3 + s + hBits + 2 := rfl
  rcases hm with (((((h1 | h2) | h3) | h4) | h5) | (h6 | h7)) | h8
  · have := (mem_regWireList_sliceFin _ _).mp h1; omega
  · have := (mem_regWireList_sliceFin _ _).mp h2; unfold htCleanWidth at *; omega
  · have := (mem_regWireList_sliceFin _ _).mp h3; omega
  · have := (mem_regWireList_sliceFin _ _).mp h4; omega
  · have := (mem_regWireList_sliceFin _ _).mp h5; omega
  · have := congrArg Fin.val h6; simp [htFlipBitWire] at this; omega
  · have := congrArg Fin.val h7; simp [htLutFlagWire] at this; omega
  · have := (mem_regWireList_sliceFin _ _).mp h8; omega

/-- Canonical clean-scratch state encoder in `Fin (1 + a + c) → Bool`: sets `(out, cfg, stallCnt,
    shiftCnt, cat)` and zeroes every scratch wire (`win, cfgNext, flipAddr, flags, mcxScratch`). -/
def encodeHTState (s hBits c kStall kShift : Nat)
    (out : Bool) (cfg : Fin s → Bool) (stallCnt : Fin (2 ^ kStall))
    (shiftCnt : Fin (2 ^ kShift)) (tau : Fin c → Bool) :
    Fin (htTotalWires s hBits c kStall kShift) → Bool :=
  fun w =>
    if h0 : w.val = 0 then out
    else if h1 : w.val < 1 + s then cfg ⟨w.val - 1, by omega⟩
    else if h2 : w.val < 1 + s + kStall then basisBits stallCnt ⟨w.val - (1 + s), by omega⟩
    else if h3 : w.val < 1 + s + kStall + kShift then basisBits shiftCnt ⟨w.val - (1 + s + kStall), by omega⟩
    else if h4 : 1 + htCleanWidth s hBits kStall kShift ≤ w.val then
      tau ⟨w.val - (1 + htCleanWidth s hBits kStall kShift), by have := w.isLt; unfold htTotalWires at this; omega⟩
    else false

/-- Fundamental bridge between `encodeHTState` at clean zero registers and `Syntax.packCatIdx`. -/
theorem encodeHTState_zero_eq_packCatIdx (s hBits c kStall kShift : Nat)
    (b : Bool) (tau : Fin (2 ^ c)) :
    encodeHTState s hBits c kStall kShift b (fun _ => false) (zeroBasis kStall) (zeroBasis kShift) (basisBits tau) =
      basisBits (packCatIdx (k := 1) (a := htCleanWidth s hBits kStall kShift) (c := c)
        (basisIndex (fun _ : Fin 1 => b)) (zeroBasis (htCleanWidth s hBits kStall kShift)) tau) := by
  funext w
  unfold encodeHTState packCatIdx packCleanIdx
  rw [basisBits_basisIndex]
  unfold joinBits
  by_cases hcat : w.val < 1 + htCleanWidth s hBits kStall kShift
  · simp only [hcat, ↓reduceDIte, basisBits_basisIndex, basisBits_zeroBasis]
    by_cases h0 : w.val = 0
    · simp [h0]
    · have hn1 : ¬ (w.val < 1) := by omega
      have hnc : ¬ (1 + htCleanWidth s hBits kStall kShift ≤ w.val) := by omega
      simp only [h0, hn1, ↓reduceDIte]
      by_cases h1 : w.val < 1 + s
      · simp [h1]
      · by_cases h2 : w.val < 1 + s + kStall
        · simp [h1, h2]
        · by_cases h3 : w.val < 1 + s + kStall + kShift
          · simp [h1, h2, h3]
          · simp [h1, h2, h3, hnc]
  · have hge : 1 + htCleanWidth s hBits kStall kShift ≤ w.val := by omega
    have h0 : w.val ≠ 0 := by omega
    have h1 : ¬ (w.val < 1 + s) := by unfold htCleanWidth at *; omega
    have h2 : ¬ (w.val < 1 + s + kStall) := by unfold htCleanWidth at *; omega
    have h3 : ¬ (w.val < 1 + s + kStall + kShift) := by unfold htCleanWidth at *; omega
    simp only [hcat, hge, h0, h1, h2, h3, ↓reduceDIte]

/-- Master `Syntax.RealizesCatalytic` bridge: any `{X, CNOT, Toffoli}` circuit on `1 + a + c` wires
    that computes `out ↦ out ⊕ f_x` on `encodeHTState` while restoring all clean wires and catalyst
    satisfies `Syntax.RealizesCatalytic (boolXorMat f_x) (evalCircuitMat circ)`. -/
theorem realizesCatalytic_of_encodeHTState {s hBits c kStall kShift : Nat}
    (circ : CircuitCode (htTotalWires s hBits c kStall kShift))
    (htof : isToffoliOnlyCircuit circ) (f_x : Bool)
    (hact : ∀ (b : Bool) (tau : Fin (2 ^ c)),
      toffoliCircuitAction circ
        (encodeHTState s hBits c kStall kShift b (fun _ => false) (zeroBasis kStall) (zeroBasis kShift) (basisBits tau)) =
      encodeHTState s hBits c kStall kShift (xor b f_x) (fun _ => false) (zeroBasis kStall) (zeroBasis kShift) (basisBits tau)) :
    RealizesCatalytic (k := 1) (a := htCleanWidth s hBits kStall kShift) (c := c)
      (boolXorMat f_x) (evalCircuitMat circ) := by
  intro y x α τ' τ
  rw [evalCircuitMat_perm_of_basisAction htof, boolXorMat_entry]
  have hx_eq : basisIndex (fun _ : Fin 1 => basisBits x 0) = x := by
    have hf : (fun _ : Fin 1 => basisBits x 0) = basisBits x :=
      funext (fun i => by have hi : i = 0 := Fin.ext (by omega); rw [hi])
    rw [hf, basisIndex_basisBits]
  have hstart : basisBits (packCatIdx (k := 1) (a := htCleanWidth s hBits kStall kShift) (c := c)
      x (zeroBasis (htCleanWidth s hBits kStall kShift)) τ) =
      encodeHTState s hBits c kStall kShift (basisBits x 0) (fun _ => false)
        (zeroBasis kStall) (zeroBasis kShift) (basisBits τ) := by
    rw [encodeHTState_zero_eq_packCatIdx, hx_eq]
  rw [hstart, hact (basisBits x 0) τ, encodeHTState_zero_eq_packCatIdx, basisIndex_basisBits]
  by_cases hcond : α = zeroBasis (htCleanWidth s hBits kStall kShift) ∧ τ' = τ
  · rcases hcond with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte]
    by_cases hy : y = basisIndex (fun _ : Fin 1 => xor (basisBits x 0) f_x)
    · subst hy; simp
    · have hne : packCatIdx y (zeroBasis (htCleanWidth s hBits kStall kShift)) τ' ≠
          packCatIdx (basisIndex (fun _ : Fin 1 => xor (basisBits x 0) f_x))
            (zeroBasis (htCleanWidth s hBits kStall kShift)) τ' :=
        fun h => hy (packCatIdx_injective h).1
      simp [hy, hne]
  · have hne : packCatIdx y α τ' ≠
        packCatIdx (basisIndex (fun _ : Fin 1 => xor (basisBits x 0) f_x))
          (zeroBasis (htCleanWidth s hBits kStall kShift)) τ :=
      fun h => hcond ⟨(packCatIdx_injective h).2.1, (packCatIdx_injective h).2.2⟩
    simp [hcond, hne]

/-- Entangled catalyst+reference initial state `|b0⟩_out |0^a⟩_clean |Ψ⟩_{CR}` over `DyadicQ`
    matching `Syntax.packCatIdx` directly. -/
def initCompiledEPR {a c Rdim : Nat} (b0 : Bool)
    (psiCR : Fin (2 ^ c) → Fin Rdim → DyadicQ) :
    Fin (2 ^ (1 + a + c)) × Fin Rdim → DyadicQ :=
  fun (idx, r) =>
    let p1 := unpackCleanIdx (k := 1 + a) (a := c) idx
    let p0 := unpackCleanIdx (k := 1) (a := a) p1.1
    if p0.1 = basisIndex (fun _ : Fin 1 => b0) ∧ p0.2 = zeroBasis a then psiCR p1.2 r else 0

theorem initCompiledEPR_packCatIdx {a c Rdim : Nat} (b0 : Bool)
    (psiCR : Fin (2 ^ c) → Fin Rdim → DyadicQ)
    (y : Fin (2 ^ 1)) (α : Fin (2 ^ a)) (τ : Fin (2 ^ c)) (r : Fin Rdim) :
    initCompiledEPR b0 psiCR (packCatIdx y α τ, r) =
      if y = basisIndex (fun _ : Fin 1 => b0) ∧ α = zeroBasis a then psiCR τ r else 0 := by
  simp [initCompiledEPR, packCatIdx, unpackCleanIdx_packCleanIdx]

/-- **Entangled Reference-Tensor Exactness (`applyCircuitTensor_of_realizesCatalytic`)**:
    any circuit `c : CircuitCode (1 + a + c_cat)` satisfying
    `Syntax.RealizesCatalytic (boolXorMat f_x) (evalCircuitMat c)` acts on every entangled
    catalyst+reference state `|b0⟩ |0^a⟩ |Ψ⟩_{CR}` via `(evalCircuitMat c ⊗ I_{dR})` as
    `|b0 ⊕ f_x⟩ |0^a⟩ |Ψ⟩_{CR}` with exact `0` error. -/
theorem applyCircuitTensor_of_realizesCatalytic {a c_cat Rdim : Nat}
    (circ : CircuitCode (1 + a + c_cat)) (f_x : Bool)
    (hreal : RealizesCatalytic (k := 1) (a := a) (c := c_cat) (boolXorMat f_x) (evalCircuitMat circ))
    (b0 : Bool) (psiCR : Fin (2 ^ c_cat) → Fin Rdim → DyadicQ) :
    applyCircuitTensor circ (initCompiledEPR b0 psiCR) =
      initCompiledEPR (xor b0 f_x) psiCR := by
  funext ⟨idx, r⟩
  let p1 := unpackCleanIdx (k := 1 + a) (a := c_cat) idx
  let p0 := unpackCleanIdx (k := 1) (a := a) p1.1
  have hidx : idx = packCatIdx p0.1 p0.2 p1.2 := by
    unfold packCatIdx; dsimp only [p0, p1]
    rw [packCleanIdx_unpackCleanIdx, packCleanIdx_unpackCleanIdx]
  rw [hidx, initCompiledEPR_packCatIdx]
  simp only [applyCircuitTensor]
  rw [finSum_packCatIdx]
  let x0 : Fin (2 ^ 1) := basisIndex (fun _ : Fin 1 => b0)
  rw [finSum_congr (g := fun x : Fin (2 ^ 1) =>
      if x = x0 then
        finSum (fun α : Fin (2 ^ a) => finSum (fun τ : Fin (2 ^ c_cat) =>
          evalCircuitMat circ (packCatIdx p0.1 p0.2 p1.2) (packCatIdx x0 α τ) *
            initCompiledEPR b0 psiCR (packCatIdx x0 α τ, r)))
      else 0) (fun x => by
    by_cases hx : x = x0
    · subst hx; simp
    · simp only [hx, ↓reduceIte]
      exact finSum_eq_zero (fun α => finSum_eq_zero (fun τ => by
        rw [initCompiledEPR_packCatIdx]; simp [hx, x0, mul_zero])))]
  rw [finSum_single x0]
  rw [finSum_congr (g := fun α : Fin (2 ^ a) =>
      if α = zeroBasis a then
        finSum (fun τ : Fin (2 ^ c_cat) =>
          evalCircuitMat circ (packCatIdx p0.1 p0.2 p1.2) (packCatIdx x0 (zeroBasis a) τ) *
            psiCR τ r)
      else 0) (fun α => by
    by_cases hα : α = zeroBasis a
    · subst hα; simp only [↓reduceIte]
      exact finSum_congr (fun τ => by rw [initCompiledEPR_packCatIdx]; simp [x0])
    · simp only [hα, ↓reduceIte]
      exact finSum_eq_zero (fun τ => by rw [initCompiledEPR_packCatIdx]; simp [hα, mul_zero]))]
  rw [finSum_single (zeroBasis a)]
  rw [finSum_congr (g := fun τ : Fin (2 ^ c_cat) =>
      if τ = p1.2 then
        (if p0.2 = zeroBasis a then boolXorMat f_x p0.1 x0 else 0) * psiCR p1.2 r
      else 0) (fun τ => by
    rw [hreal p0.1 x0 p0.2 p1.2 τ]
    by_cases hτ : τ = p1.2
    · subst hτ; simp
    · have hne : p1.2 ≠ τ := Ne.symm hτ
      simp [hτ, hne, zero_mul])]
  rw [finSum_single p1.2, boolXorMat_entry]
  have hbit0 : basisBits x0 0 = b0 := by dsimp only [x0]; rw [basisBits_basisIndex]
  rw [hbit0]
  by_cases hα : p0.2 = zeroBasis a
  · by_cases hy : p0.1 = basisIndex (fun _ : Fin 1 => xor b0 f_x)
    · simp [hα, hy, one_mul]
    · simp [hα, hy, zero_mul]
  · simp [hα, zero_mul]

/-! #### `encodeHTState` Accessor & Update Algebra -/

private theorem encodeHTState_out (s hBits c kStall kShift : Nat)
    (out : Bool) (cfg : Fin s → Bool) (sc : Fin (2 ^ kStall)) (sh : Fin (2 ^ kShift))
    (tau : Fin c → Bool) :
    encodeHTState s hBits c kStall kShift out cfg sc sh tau (htOutWire s hBits c kStall kShift) = out := by
  simp [encodeHTState, htOutWire]

private theorem encodeHTState_cfg (s hBits c kStall kShift : Nat)
    (out : Bool) (cfg : Fin s → Bool) (sc : Fin (2 ^ kStall)) (sh : Fin (2 ^ kShift))
    (tau : Fin c → Bool) :
    readRegBits (htCfgReg s hBits c kStall kShift)
      (encodeHTState s hBits c kStall kShift out cfg sc sh tau) = cfg := by
  funext i; unfold readRegBits encodeHTState htCfgReg sliceFin
  simp only [show 1 + i.val ≠ 0 by omega, show 1 + i.val < 1 + s by omega, ↓reduceDIte]
  exact congrArg cfg (Fin.ext (by dsimp only; omega))

private theorem encodeHTState_stall (s hBits c kStall kShift : Nat)
    (out : Bool) (cfg : Fin s → Bool) (sc : Fin (2 ^ kStall)) (sh : Fin (2 ^ kShift))
    (tau : Fin c → Bool) :
    readRegBits (htStallReg s hBits c kStall kShift)
      (encodeHTState s hBits c kStall kShift out cfg sc sh tau) = basisBits sc := by
  funext i; unfold readRegBits encodeHTState htStallReg sliceFin
  simp only [show 1 + s + i.val ≠ 0 by omega, show ¬ (1 + s + i.val < 1 + s) by omega,
    show 1 + s + i.val < 1 + s + kStall by omega, ↓reduceDIte]
  exact congrArg (basisBits sc) (Fin.ext (by dsimp only; omega))

private theorem encodeHTState_shift (s hBits c kStall kShift : Nat)
    (out : Bool) (cfg : Fin s → Bool) (sc : Fin (2 ^ kStall)) (sh : Fin (2 ^ kShift))
    (tau : Fin c → Bool) :
    readRegBits (htShiftReg s hBits c kStall kShift)
      (encodeHTState s hBits c kStall kShift out cfg sc sh tau) = basisBits sh := by
  funext i; unfold readRegBits encodeHTState htShiftReg sliceFin
  simp only [show 1 + s + kStall + i.val ≠ 0 by omega, show ¬ (1 + s + kStall + i.val < 1 + s) by omega,
    show ¬ (1 + s + kStall + i.val < 1 + s + kStall) by omega,
    show 1 + s + kStall + i.val < 1 + s + kStall + kShift by omega, ↓reduceDIte]
  exact congrArg (basisBits sh) (Fin.ext (by dsimp only; omega))

private theorem encodeHTState_cat (s hBits c kStall kShift : Nat)
    (out : Bool) (cfg : Fin s → Bool) (sc : Fin (2 ^ kStall)) (sh : Fin (2 ^ kShift))
    (tau : Fin c → Bool) :
    readRegBits (htCatReg s hBits c kStall kShift)
      (encodeHTState s hBits c kStall kShift out cfg sc sh tau) = tau := by
  funext j; unfold readRegBits encodeHTState htCatReg sliceFin
  simp only [show 1 + htCleanWidth s hBits kStall kShift + j.val ≠ 0 by omega,
    show ¬ (1 + htCleanWidth s hBits kStall kShift + j.val < 1 + s) by unfold htCleanWidth; omega,
    show ¬ (1 + htCleanWidth s hBits kStall kShift + j.val < 1 + s + kStall) by unfold htCleanWidth; omega,
    show ¬ (1 + htCleanWidth s hBits kStall kShift + j.val < 1 + s + kStall + kShift) by unfold htCleanWidth; omega,
    show 1 + htCleanWidth s hBits kStall kShift ≤ 1 + htCleanWidth s hBits kStall kShift + j.val by omega,
    ↓reduceDIte]
  exact congrArg tau (Fin.ext (by dsimp only; omega))

private theorem encodeHTState_scratch_zero_val (s hBits c kStall kShift : Nat)
    (out : Bool) (cfg : Fin s → Bool) (sc : Fin (2 ^ kStall)) (sh : Fin (2 ^ kShift))
    (tau : Fin c → Bool) (w : Fin (htTotalWires s hBits c kStall kShift))
    (hlo : 1 + s + kStall + kShift ≤ w.val) (hhi : w.val < 1 + htCleanWidth s hBits kStall kShift) :
    encodeHTState s hBits c kStall kShift out cfg sc sh tau w = false := by
  unfold encodeHTState
  simp only [show w.val ≠ 0 by omega, show ¬ (w.val < 1 + s) by omega,
    show ¬ (w.val < 1 + s + kStall) by omega, show ¬ (w.val < 1 + s + kStall + kShift) by omega,
    show ¬ (1 + htCleanWidth s hBits kStall kShift ≤ w.val) by omega, ↓reduceDIte]

private theorem encodeHTState_scratchZero (s hBits c kStall kShift : Nat)
    (out : Bool) (cfg : Fin s → Bool) (sc : Fin (2 ^ kStall)) (sh : Fin (2 ^ kShift))
    (tau : Fin c → Bool) :
    (htStepRegs s hBits c kStall kShift).ScratchZero
      (encodeHTState s hBits c kStall kShift out cfg sc sh tau) := by
  refine ⟨fun k => encodeHTState_scratch_zero_val _ _ _ _ _ _ _ _ _ _ _ (by simp [htStepRegs, htWinReg, sliceFin]) (by simp [htStepRegs, htWinReg, sliceFin, htCleanWidth]; omega),
    fun i => encodeHTState_scratch_zero_val _ _ _ _ _ _ _ _ _ _ _ (by simp [htStepRegs, htCfgNextReg, sliceFin]; omega) (by simp [htStepRegs, htCfgNextReg, sliceFin, htCleanWidth]; omega),
    fun j => encodeHTState_scratch_zero_val _ _ _ _ _ _ _ _ _ _ _ (by simp [htStepRegs, htFlipAddrReg, sliceFin]; omega) (by simp [htStepRegs, htFlipAddrReg, sliceFin, htCleanWidth]; omega),
    encodeHTState_scratch_zero_val _ _ _ _ _ _ _ _ _ _ _ (by simp [htStepRegs, htFlipBitWire]; omega) (by simp [htStepRegs, htFlipBitWire, htCleanWidth]; omega),
    encodeHTState_scratch_zero_val _ _ _ _ _ _ _ _ _ _ _ (by simp [htStepRegs, htLutFlagWire]; omega) (by simp [htStepRegs, htLutFlagWire, htCleanWidth]; omega),
    fun s0 hs0 => by
      have hm := (mem_regWireList_sliceFin _ s0).mp hs0
      exact encodeHTState_scratch_zero_val _ _ _ _ _ _ _ _ _ _ _ (by omega) (by unfold htCleanWidth; omega)⟩

private theorem encodeHTState_enFlag (s hBits c kStall kShift : Nat)
    (out : Bool) (cfg : Fin s → Bool) (sc : Fin (2 ^ kStall)) (sh : Fin (2 ^ kShift))
    (tau : Fin c → Bool) :
    encodeHTState s hBits c kStall kShift out cfg sc sh tau (htEnFlagWire s hBits c kStall kShift) = false :=
  encodeHTState_scratch_zero_val _ _ _ _ _ _ _ _ _ _ _ (by simp [htEnFlagWire]; omega) (by simp [htEnFlagWire, htCleanWidth]; omega)

private theorem encodeHTState_wrapFlag (s hBits c kStall kShift : Nat)
    (out : Bool) (cfg : Fin s → Bool) (sc : Fin (2 ^ kStall)) (sh : Fin (2 ^ kShift))
    (tau : Fin c → Bool) :
    encodeHTState s hBits c kStall kShift out cfg sc sh tau (htWrapFlagWire s hBits c kStall kShift) = false :=
  encodeHTState_scratch_zero_val _ _ _ _ _ _ _ _ _ _ _ (by simp [htWrapFlagWire]; omega) (by simp [htWrapFlagWire, htCleanWidth]; omega)

private theorem setRegBits_cfg_cat_encodeHTState (s hBits c kStall kShift : Nat)
    (out : Bool) (cfg cfg' : Fin s → Bool) (sc : Fin (2 ^ kStall)) (sh : Fin (2 ^ kShift))
    (tau tau' : Fin c → Bool) :
    setRegBits (htCfgReg s hBits c kStall kShift) cfg'
      (setRegBits (htCatReg s hBits c kStall kShift) tau'
        (encodeHTState s hBits c kStall kShift out cfg sc sh tau)) =
      encodeHTState s hBits c kStall kShift out cfg' sc sh tau' := by
  have hCfgInj := htCfgReg_inj s hBits c kStall kShift
  have hCatInj := htCatReg_inj s hBits c kStall kShift
  funext w
  by_cases h0 : w.val = 0
  · have hneCfg : ∀ i : Fin s, htCfgReg s hBits c kStall kShift i ≠ w := fun i heq => by
      have := congrArg Fin.val heq; simp [htCfgReg, sliceFin] at this; omega
    have hneCat : ∀ j : Fin c, htCatReg s hBits c kStall kShift j ≠ w := fun j heq => by
      have := congrArg Fin.val heq; simp [htCatReg, sliceFin] at this; omega
    rw [setRegBits_outside _ _ hneCfg, setRegBits_outside _ _ hneCat]
    unfold encodeHTState; simp [h0]
  · by_cases h1 : w.val < 1 + s
    · have hw : w = htCfgReg s hBits c kStall kShift ⟨w.val - 1, by omega⟩ :=
        Fin.ext (by simp [htCfgReg, sliceFin]; omega)
      rw [hw, setRegBits_apply hCfgInj]
      unfold encodeHTState htCfgReg sliceFin
      simp only [show 1 + (w.val - 1) ≠ 0 by omega, show 1 + (w.val - 1) < 1 + s by omega, ↓reduceDIte]
      exact congrArg cfg' (Fin.ext (by dsimp only; omega))
    · have hneCfg : ∀ i : Fin s, htCfgReg s hBits c kStall kShift i ≠ w := fun i heq => by
        have := congrArg Fin.val heq; simp [htCfgReg, sliceFin] at this; omega
      rw [setRegBits_outside _ _ hneCfg]
      by_cases h2 : 1 + htCleanWidth s hBits kStall kShift ≤ w.val
      · have hlt : w.val - (1 + htCleanWidth s hBits kStall kShift) < c := by
          have := w.isLt; unfold htTotalWires at this; omega
        have hw : w = htCatReg s hBits c kStall kShift ⟨w.val - (1 + htCleanWidth s hBits kStall kShift), hlt⟩ :=
          Fin.ext (by simp [htCatReg, sliceFin]; omega)
        rw [hw, setRegBits_apply hCatInj]
        unfold encodeHTState htCatReg sliceFin
        simp only [show 1 + htCleanWidth s hBits kStall kShift + (w.val - (1 + htCleanWidth s hBits kStall kShift)) ≠ 0 by omega,
          show ¬ (1 + htCleanWidth s hBits kStall kShift + (w.val - (1 + htCleanWidth s hBits kStall kShift)) < 1 + s) by unfold htCleanWidth; omega,
          show ¬ (1 + htCleanWidth s hBits kStall kShift + (w.val - (1 + htCleanWidth s hBits kStall kShift)) < 1 + s + kStall) by unfold htCleanWidth; omega,
          show ¬ (1 + htCleanWidth s hBits kStall kShift + (w.val - (1 + htCleanWidth s hBits kStall kShift)) < 1 + s + kStall + kShift) by unfold htCleanWidth; omega,
          show 1 + htCleanWidth s hBits kStall kShift ≤ 1 + htCleanWidth s hBits kStall kShift + (w.val - (1 + htCleanWidth s hBits kStall kShift)) by omega,
          ↓reduceDIte]
        exact congrArg tau' (Fin.ext (by dsimp only; omega))
      · have hneCat : ∀ j : Fin c, htCatReg s hBits c kStall kShift j ≠ w := fun j heq => by
          have := congrArg Fin.val heq; simp [htCatReg, sliceFin] at this; omega
        rw [setRegBits_outside _ _ hneCat]
        unfold encodeHTState
        simp only [h0, h1, h2, ↓reduceDIte]

private theorem setRegBits_stall_encodeHTState (s hBits c kStall kShift : Nat)
    (out : Bool) (cfg : Fin s → Bool) (sc sc' : Fin (2 ^ kStall)) (sh : Fin (2 ^ kShift))
    (tau : Fin c → Bool) :
    setRegBits (htStallReg s hBits c kStall kShift) (basisBits sc')
      (encodeHTState s hBits c kStall kShift out cfg sc sh tau) =
      encodeHTState s hBits c kStall kShift out cfg sc' sh tau := by
  have hInj := htStallReg_inj s hBits c kStall kShift
  funext w
  by_cases h1 : w.val < 1 + s
  · have hne : ∀ i : Fin kStall, htStallReg s hBits c kStall kShift i ≠ w := fun i heq => by
      have := congrArg Fin.val heq; simp [htStallReg, sliceFin] at this; omega
    rw [setRegBits_outside _ _ hne]
    unfold encodeHTState
    by_cases h0 : w.val = 0
    · simp [h0]
    · simp [h0, h1]
  · by_cases h2 : w.val < 1 + s + kStall
    · have hw : w = htStallReg s hBits c kStall kShift ⟨w.val - (1 + s), by omega⟩ :=
        Fin.ext (by simp [htStallReg, sliceFin]; omega)
      rw [hw, setRegBits_apply hInj]
      unfold encodeHTState htStallReg sliceFin
      simp only [show 1 + s + (w.val - (1 + s)) ≠ 0 by omega,
        show ¬ (1 + s + (w.val - (1 + s)) < 1 + s) by omega,
        show 1 + s + (w.val - (1 + s)) < 1 + s + kStall by omega, ↓reduceDIte]
      exact congrArg (basisBits sc') (Fin.ext (by dsimp only; omega))
    · have hne : ∀ i : Fin kStall, htStallReg s hBits c kStall kShift i ≠ w := fun i heq => by
        have := congrArg Fin.val heq; simp [htStallReg, sliceFin] at this; omega
      rw [setRegBits_outside _ _ hne]
      unfold encodeHTState
      have h0 : w.val ≠ 0 := by omega
      simp only [h0, h1, h2, ↓reduceDIte]

private theorem setRegBits_shift_encodeHTState (s hBits c kStall kShift : Nat)
    (out : Bool) (cfg : Fin s → Bool) (sc : Fin (2 ^ kStall)) (sh sh' : Fin (2 ^ kShift))
    (tau : Fin c → Bool) :
    setRegBits (htShiftReg s hBits c kStall kShift) (basisBits sh')
      (encodeHTState s hBits c kStall kShift out cfg sc sh tau) =
      encodeHTState s hBits c kStall kShift out cfg sc sh' tau := by
  have hInj := htShiftReg_inj s hBits c kStall kShift
  funext w
  by_cases h2 : w.val < 1 + s + kStall
  · have hne : ∀ i : Fin kShift, htShiftReg s hBits c kStall kShift i ≠ w := fun i heq => by
      have := congrArg Fin.val heq; simp [htShiftReg, sliceFin] at this; omega
    rw [setRegBits_outside _ _ hne]
    unfold encodeHTState
    by_cases h0 : w.val = 0
    · simp [h0]
    · by_cases h1 : w.val < 1 + s
      · simp [h0, h1]
      · simp [h0, h1, h2]
  · by_cases h3 : w.val < 1 + s + kStall + kShift
    · have hw : w = htShiftReg s hBits c kStall kShift ⟨w.val - (1 + s + kStall), by omega⟩ :=
        Fin.ext (by simp [htShiftReg, sliceFin]; omega)
      rw [hw, setRegBits_apply hInj]
      unfold encodeHTState htShiftReg sliceFin
      simp only [show 1 + s + kStall + (w.val - (1 + s + kStall)) ≠ 0 by omega,
        show ¬ (1 + s + kStall + (w.val - (1 + s + kStall)) < 1 + s) by omega,
        show ¬ (1 + s + kStall + (w.val - (1 + s + kStall)) < 1 + s + kStall) by omega,
        show 1 + s + kStall + (w.val - (1 + s + kStall)) < 1 + s + kStall + kShift by omega, ↓reduceDIte]
      exact congrArg (basisBits sh') (Fin.ext (by dsimp only; omega))
    · have hne : ∀ i : Fin kShift, htShiftReg s hBits c kStall kShift i ≠ w := fun i heq => by
        have := congrArg Fin.val heq; simp [htShiftReg, sliceFin] at this; omega
      rw [setRegBits_outside _ _ hne]
      unfold encodeHTState
      have h0 : w.val ≠ 0 := by omega
      have h1 : ¬ (w.val < 1 + s) := by omega
      simp only [h0, h1, h2, h3, ↓reduceDIte]

private theorem xorRegBits_cfg_encodeHTState (s hBits c kStall kShift : Nat)
    (out : Bool) (cfg mask : Fin s → Bool) (sc : Fin (2 ^ kStall)) (sh : Fin (2 ^ kShift))
    (tau : Fin c → Bool) :
    xorRegBits (htCfgReg s hBits c kStall kShift) mask
      (encodeHTState s hBits c kStall kShift out cfg sc sh tau) =
      encodeHTState s hBits c kStall kShift out (fun i => xor (cfg i) (mask i)) sc sh tau := by
  have hInj := htCfgReg_inj s hBits c kStall kShift
  funext w
  by_cases h0 : w.val = 0
  · have hne : ∀ i : Fin s, htCfgReg s hBits c kStall kShift i ≠ w := fun i heq => by
      have := congrArg Fin.val heq; simp [htCfgReg, sliceFin] at this; omega
    rw [xorRegBits_outside _ _ hne]
    unfold encodeHTState; simp [h0]
  · by_cases h1 : w.val < 1 + s
    · have hw : w = htCfgReg s hBits c kStall kShift ⟨w.val - 1, by omega⟩ :=
        Fin.ext (by simp [htCfgReg, sliceFin]; omega)
      rw [hw, xorRegBits_apply hInj]
      have hread : encodeHTState s hBits c kStall kShift out cfg sc sh tau
          (htCfgReg s hBits c kStall kShift ⟨w.val - 1, by omega⟩) = cfg ⟨w.val - 1, by omega⟩ :=
        congrFun (encodeHTState_cfg s hBits c kStall kShift out cfg sc sh tau) _
      rw [hread]
      have hread2 := congrFun (encodeHTState_cfg s hBits c kStall kShift out (fun i => xor (cfg i) (mask i)) sc sh tau)
        ⟨w.val - 1, by omega⟩
      exact hread2.symm
    · have hne : ∀ i : Fin s, htCfgReg s hBits c kStall kShift i ≠ w := fun i heq => by
        have := congrArg Fin.val heq; simp [htCfgReg, sliceFin] at this; omega
      rw [xorRegBits_outside _ _ hne]
      unfold encodeHTState
      simp only [h0, h1, ↓reduceDIte]

private theorem xorRegBits_cat_encodeHTState (s hBits c kStall kShift : Nat)
    (out : Bool) (cfg : Fin s → Bool) (sc : Fin (2 ^ kStall)) (sh : Fin (2 ^ kShift))
    (tau mask : Fin c → Bool) :
    xorRegBits (htCatReg s hBits c kStall kShift) mask
      (encodeHTState s hBits c kStall kShift out cfg sc sh tau) =
      encodeHTState s hBits c kStall kShift out cfg sc sh (fun j => xor (tau j) (mask j)) := by
  have hInj := htCatReg_inj s hBits c kStall kShift
  funext w
  by_cases h : 1 + htCleanWidth s hBits kStall kShift ≤ w.val
  · have hlt : w.val - (1 + htCleanWidth s hBits kStall kShift) < c := by
      have := w.isLt; unfold htTotalWires at this; omega
    have hw : w = htCatReg s hBits c kStall kShift ⟨w.val - (1 + htCleanWidth s hBits kStall kShift), hlt⟩ :=
      Fin.ext (by simp [htCatReg, sliceFin]; omega)
    rw [hw, xorRegBits_apply hInj]
    have h1 := congrFun (encodeHTState_cat s hBits c kStall kShift out cfg sc sh tau)
      ⟨w.val - (1 + htCleanWidth s hBits kStall kShift), hlt⟩
    have h2 := congrFun (encodeHTState_cat s hBits c kStall kShift out cfg sc sh (fun j => xor (tau j) (mask j)))
      ⟨w.val - (1 + htCleanWidth s hBits kStall kShift), hlt⟩
    dsimp only [readRegBits] at h1 h2
    rw [h1, h2]
  · have hne : ∀ j : Fin c, htCatReg s hBits c kStall kShift j ≠ w := fun j heq => by
      have := congrArg Fin.val heq; simp [htCatReg, sliceFin] at this; omega
    rw [xorRegBits_outside _ _ hne]
    unfold encodeHTState
    simp only [h, ↓reduceDIte]

private theorem xorRegBits_out_encodeHTState (s hBits c kStall kShift : Nat)
    (out b : Bool) (cfg : Fin s → Bool) (sc : Fin (2 ^ kStall)) (sh : Fin (2 ^ kShift))
    (tau : Fin c → Bool) :
    xorRegBits (htOutReg s hBits c kStall kShift) (fun _ => b)
      (encodeHTState s hBits c kStall kShift out cfg sc sh tau) =
      encodeHTState s hBits c kStall kShift (xor out b) cfg sc sh tau := by
  have hInj := htOutReg_inj s hBits c kStall kShift
  funext w
  by_cases h0 : w.val = 0
  · have hw : w = htOutReg s hBits c kStall kShift 0 := Fin.ext (by simp [htOutReg, sliceFin, h0])
    rw [hw, xorRegBits_apply hInj]
    simp [encodeHTState, htOutReg, sliceFin]
  · have hne : ∀ i : Fin 1, htOutReg s hBits c kStall kShift i ≠ w := fun i heq => by
      have := congrArg Fin.val heq; simp [htOutReg, sliceFin] at this; omega
    rw [xorRegBits_outside _ _ hne]
    unfold encodeHTState; simp only [h0, ↓reduceDIte]

/-! #### Oblivious Catalytic Machine Spec, `compileStallStep`, `compileStallWalk`, & `compileBennettProbe` -/

/-- An oblivious catalytic transition machine on `s` clean bits + `c` catalytic bits (`c ≤ 2^hBits`),
    equipped with local involution `inv`, clean local port rotation `(rho, rhoInv)`, and clean
    root/answer predicates `(atRootClean, ansClean)`. -/
structure ObliviousCatMachine (s hBits c : Nat) where
  hc : c ≤ 2 ^ hBits
  inv : LocalCatInvolution s hBits c
  rho : (Fin s → Bool) → (Fin s → Bool)
  rhoInv : (Fin s → Bool) → (Fin s → Bool)
  rho_left_inv : ∀ a, rhoInv (rho a) = a
  rho_right_inv : ∀ a, rho (rhoInv a) = a
  atRootClean : (Fin s → Bool) → Bool
  ansClean : (Fin s → Bool) → Bool

/-- Induced `LMT00` step `Φ` on bit-vector pairs `(Fin s → Bool) × (Fin c → Bool)`. -/
def ObliviousCatMachine.phiBits {s hBits c : Nat} (M : ObliviousCatMachine s hBits c) :
    (Fin s → Bool) × (Fin c → Bool) → (Fin s → Bool) × (Fin c → Bool) :=
  evalObliviousLMTPhi M.inv M.rho

/-- Induced inverse `Φ⁻¹` on bit-vector pairs. -/
def ObliviousCatMachine.phiInvBits {s hBits c : Nat} (M : ObliviousCatMachine s hBits c) :
    (Fin s → Bool) × (Fin c → Bool) → (Fin s → Bool) × (Fin c → Bool) :=
  evalObliviousLMTPhiInv M.inv M.rhoInv

def ObliviousCatMachine.atRootBits {s hBits c : Nat} (M : ObliviousCatMachine s hBits c) :
    (Fin s → Bool) × (Fin c → Bool) → Bool :=
  fun st => M.atRootClean st.1

def ObliviousCatMachine.ansBits {s hBits c : Nat} (M : ObliviousCatMachine s hBits c) :
    (Fin s → Bool) × (Fin c → Bool) → Bool :=
  fun st => M.ansClean st.1

/-- Induced `LMT00` step `Φ` on `Fin (2^s) × Fin (2^c)` matching `HeavyTailQCL` directly. -/
def ObliviousCatMachine.phiIdx {s hBits c : Nat} (M : ObliviousCatMachine s hBits c) :
    Fin (2 ^ s) × Fin (2 ^ c) → Fin (2 ^ s) × Fin (2 ^ c) :=
  fun (u, tau) => let r := M.phiBits (basisBits u, basisBits tau); (basisIndex r.1, basisIndex r.2)

def ObliviousCatMachine.phiInvIdx {s hBits c : Nat} (M : ObliviousCatMachine s hBits c) :
    Fin (2 ^ s) × Fin (2 ^ c) → Fin (2 ^ s) × Fin (2 ^ c) :=
  fun (u, tau) => let r := M.phiInvBits (basisBits u, basisBits tau); (basisIndex r.1, basisIndex r.2)

theorem ObliviousCatMachine.phiBits_left_inv {s hBits c : Nat} (M : ObliviousCatMachine s hBits c)
    (st : (Fin s → Bool) × (Fin c → Bool)) : M.phiInvBits (M.phiBits st) = st :=
  evalObliviousLMTPhi_left_inv M.inv M.rho M.rhoInv M.rho_left_inv st

theorem ObliviousCatMachine.phiBits_right_inv {s hBits c : Nat} (M : ObliviousCatMachine s hBits c)
    (st : (Fin s → Bool) × (Fin c → Bool)) : M.phiBits (M.phiInvBits st) = st :=
  evalObliviousLMTPhi_right_inv M.inv M.rho M.rhoInv M.rho_right_inv st

theorem ObliviousCatMachine.phiIdx_left_inv {s hBits c : Nat} (M : ObliviousCatMachine s hBits c)
    (p : Fin (2 ^ s) × Fin (2 ^ c)) : M.phiInvIdx (M.phiIdx p) = p := by
  rcases p with ⟨u, tau⟩
  rcases h : M.phiBits (basisBits u, basisBits tau) with ⟨a, b⟩
  have hinv := M.phiBits_left_inv (basisBits u, basisBits tau)
  rw [h] at hinv
  unfold phiIdx phiInvIdx; dsimp only
  rw [h, basisBits_basisIndex, basisBits_basisIndex, hinv, basisIndex_basisBits, basisIndex_basisBits]

theorem ObliviousCatMachine.iter_phiIdx_comm {s hBits c : Nat} (M : ObliviousCatMachine s hBits c)
    (u : Fin (2 ^ s)) (tau : Fin (2 ^ c)) :
    ∀ k : Nat,
      htIter M.phiBits k (basisBits u, basisBits tau) =
        (basisBits (htIter M.phiIdx k (u, tau)).1, basisBits (htIter M.phiIdx k (u, tau)).2)
  | 0 => rfl
  | k + 1 => by
      rw [htIter_succ, htIter_succ, iter_phiIdx_comm M u tau k]
      simp only [phiIdx, basisBits_basisIndex]

/-- **Gate-Level 4-Case Collision-Free Stall Bijection Compiler (`compileStallStepLe`)**:
    Implements the exact two-phase factorization
      `S_x = C-Φ_{[stallCnt = 0]} ∘ C-INC_{atRoot → stallCnt mod (T_cut + 1)}`
    in `O(2^s * s + c * hBits + kStall^2)` elementary `{X, CNOT, Toffoli}` gates with zero garbage. -/
def compileStallStepLe {s hBits c kStall kShift : Nat}
    (M : ObliviousCatMachine s hBits c) (T_cut : Nat) (hT : T_cut + 1 ≤ 2 ^ kStall) :
    CircuitCode (htTotalWires s hBits c kStall kShift) :=
  let cfg := htCfgReg s hBits c kStall kShift
  let stall := htStallReg s hBits c kStall kShift
  let en := htEnFlagWire s hBits c kStall kShift
  let lf := htLutFlagWire s hBits c kStall kShift
  let wf := htWrapFlagWire s hBits c kStall kShift
  let sc := htMcxScratch s hBits c kStall kShift
  let enReg : Fin 1 → Fin (htTotalWires s hBits c kStall kShift) := fun _ => en
  let computeAtRoot := compileLutXor cfg enReg lf sc (fun b _ => M.atRootClean b)
  let checkZero := mcxCleanWires (regMatchPattern stall (fun _ => false)) sc en
  computeAtRoot ++
  compileControlledIncLe T_cut hT en stall wf sc ++
  computeAtRoot ++
  checkZero ++
  compileControlledLMTPhi M.hc en (htStepRegs s hBits c kStall kShift) M.inv M.rho M.rhoInv ++
  checkZero

theorem compileStallStepLe_toffoliOnly {s hBits c kStall kShift : Nat}
    (M : ObliviousCatMachine s hBits c) (T_cut : Nat) (hT : T_cut + 1 ≤ 2 ^ kStall) :
    isToffoliOnlyCircuit (compileStallStepLe (kShift := kShift) M T_cut hT) := by
  unfold compileStallStepLe
  exact isToffoliOnlyCircuit_append
    (isToffoliOnlyCircuit_append
      (isToffoliOnlyCircuit_append
        (isToffoliOnlyCircuit_append
          (isToffoliOnlyCircuit_append
            (compileLutXor_toffoliOnly _ _ _ _ _)
            (compileControlledIncLe_toffoliOnly T_cut hT _ _ _ _))
          (compileLutXor_toffoliOnly _ _ _ _ _))
        (mcxCleanWires_toffoliOnly _ _ _))
      (compileControlledLMTPhi_toffoliOnly M.hc _ _ _ _ _))
    (mcxCleanWires_toffoliOnly _ _ _)

/-- Closed-form polynomial gate-count bound for a single compiled stall step `S_x`. -/
def stallStepGateBound (s hBits c kStall : Nat) : Nat :=
  13 * c * (4 * hBits + 5) + 32 * 2 ^ s * (9 * s + hBits + 35) +
  4 * 2 ^ s * (9 * s + 10) + 2 * (2 ^ s * (8 * s + 3)) + 6 * s +
  4 * kStall * kStall + 22 * kStall + 12

theorem compileStallStepLe_length_le {s hBits c kStall kShift : Nat}
    (M : ObliviousCatMachine s hBits c) (T_cut : Nat) (hT : T_cut + 1 ≤ 2 ^ kStall) :
    (compileStallStepLe (kShift := kShift) M T_cut hT).length ≤
      stallStepGateBound s hBits c kStall := by
  unfold compileStallStepLe stallStepGateBound
  simp only [List.length_append]
  have h1 := compileLutXor_length_le (htCfgReg s hBits c kStall kShift)
    (fun _ : Fin 1 => htEnFlagWire s hBits c kStall kShift)
    (htLutFlagWire s hBits c kStall kShift) (htMcxScratch s hBits c kStall kShift)
    (fun b _ => M.atRootClean b)
  have h2 := compileControlledIncLe_length_le T_cut hT
    (htEnFlagWire s hBits c kStall kShift) (htStallReg s hBits c kStall kShift)
    (htWrapFlagWire s hBits c kStall kShift) (htMcxScratch s hBits c kStall kShift)
  have h3 := mcxCleanWires_length_le_4k1
    (regMatchPattern (htStallReg s hBits c kStall kShift) (fun _ => false))
    (htMcxScratch s hBits c kStall kShift) (htEnFlagWire s hBits c kStall kShift)
  rw [regMatchPattern_length] at h3
  have h4 := compileControlledLMTPhi_length_le M.hc
    (htEnFlagWire s hBits c kStall kShift) (htStepRegs s hBits c kStall kShift) M.inv M.rho M.rhoInv
  have hc1 : 8 * s + 1 + 2 = 8 * s + 3 := by omega
  rw [hc1] at h1
  omega

/-- Auxiliary `Nodup` lemmas for `compileStallStepLe` and `compileShiftCounterCircuit`. -/
private theorem htNodup_cfg_sc_lf (s hBits c kStall kShift : Nat) :
    (regWireList (htCfgReg s hBits c kStall kShift) ++ htMcxScratch s hBits c kStall kShift ++
      [htLutFlagWire s hBits c kStall kShift]).Nodup := by
  have hndCfg := regWireList_nodup_of_inj (htCfgReg_inj s hBits c kStall kShift)
  have hndSc := regWireList_nodup_of_inj (sliceFin_inj (N := htTotalWires s hBits c kStall kShift)
    (base := 1 + s + kStall + kShift + 3 + s + hBits + 4) (len := s + hBits + kStall + kShift + 4)
    (by unfold htTotalWires htCleanWidth; omega))
  rw [List.nodup_append]
  refine ⟨List.nodup_append.mpr ⟨hndCfg, hndSc, fun a ha b hb heq => by
      have := (mem_regWireList_sliceFin _ a).mp ha
      have := (mem_regWireList_sliceFin _ b).mp hb
      subst heq; omega⟩,
    nodup_single _, fun a ha b hb heq => by
      simp only [List.mem_singleton] at hb; subst hb; subst heq
      have hlf : (htLutFlagWire s hBits c kStall kShift).val = 1 + s + kStall + kShift + 3 + s + hBits + 1 := rfl
      rcases List.mem_append.mp ha with h1 | h2
      · have := (mem_regWireList_sliceFin _ _).mp h1; omega
      · have := (mem_regWireList_sliceFin _ _).mp h2; omega⟩

private theorem htNodup_en_stall_sc_wf (s hBits c kStall kShift : Nat) :
    (htEnFlagWire s hBits c kStall kShift :: regWireList (htStallReg s hBits c kStall kShift) ++
      htMcxScratch s hBits c kStall kShift ++ [htWrapFlagWire s hBits c kStall kShift]).Nodup := by
  have hndSt := regWireList_nodup_of_inj (htStallReg_inj s hBits c kStall kShift)
  have hndSc := regWireList_nodup_of_inj (sliceFin_inj (N := htTotalWires s hBits c kStall kShift)
    (base := 1 + s + kStall + kShift + 3 + s + hBits + 4) (len := s + hBits + kStall + kShift + 4)
    (by unfold htTotalWires htCleanWidth; omega))
  rw [List.nodup_append]
  refine ⟨?_, nodup_single _, fun a ha b hb heq => by
      simp only [List.mem_singleton] at hb; subst hb; subst heq
      have hwf : (htWrapFlagWire s hBits c kStall kShift).val = 1 + s + kStall + kShift + 3 + s + hBits + 3 := rfl
      simp only [List.cons_append, List.mem_cons, List.mem_append] at ha
      rcases ha with h0 | h1 | h2
      · have := congrArg Fin.val h0; simp [htWrapFlagWire, htEnFlagWire] at this
      · have := (mem_regWireList_sliceFin _ _).mp h1; omega
      · have := (mem_regWireList_sliceFin _ _).mp h2; omega⟩
  rw [List.cons_append, List.nodup_cons]
  refine ⟨fun hm => ?_, List.nodup_append.mpr ⟨hndSt, hndSc, fun a ha b hb heq => by
      have := (mem_regWireList_sliceFin _ a).mp ha
      have := (mem_regWireList_sliceFin _ b).mp hb
      subst heq; omega⟩⟩
  have hen : (htEnFlagWire s hBits c kStall kShift).val = 1 + s + kStall + kShift + 3 + s + hBits + 2 := rfl
  rcases List.mem_append.mp hm with h1 | h2
  · have := (mem_regWireList_sliceFin _ _).mp h1; omega
  · have := (mem_regWireList_sliceFin _ _).mp h2; omega

private theorem htNodup_en_shift_sc_wf (s hBits c kStall kShift : Nat) :
    (htEnFlagWire s hBits c kStall kShift :: regWireList (htShiftReg s hBits c kStall kShift) ++
      htMcxScratch s hBits c kStall kShift ++ [htWrapFlagWire s hBits c kStall kShift]).Nodup := by
  have hndSh := regWireList_nodup_of_inj (htShiftReg_inj s hBits c kStall kShift)
  have hndSc := regWireList_nodup_of_inj (sliceFin_inj (N := htTotalWires s hBits c kStall kShift)
    (base := 1 + s + kStall + kShift + 3 + s + hBits + 4) (len := s + hBits + kStall + kShift + 4)
    (by unfold htTotalWires htCleanWidth; omega))
  rw [List.nodup_append]
  refine ⟨?_, nodup_single _, fun a ha b hb heq => by
      simp only [List.mem_singleton] at hb; subst hb; subst heq
      have hwf : (htWrapFlagWire s hBits c kStall kShift).val = 1 + s + kStall + kShift + 3 + s + hBits + 3 := rfl
      simp only [List.cons_append, List.mem_cons, List.mem_append] at ha
      rcases ha with h0 | h1 | h2
      · have := congrArg Fin.val h0; simp [htWrapFlagWire, htEnFlagWire] at this
      · have := (mem_regWireList_sliceFin _ _).mp h1; omega
      · have := (mem_regWireList_sliceFin _ _).mp h2; omega⟩
  rw [List.cons_append, List.nodup_cons]
  refine ⟨fun hm => ?_, List.nodup_append.mpr ⟨hndSh, hndSc, fun a ha b hb heq => by
      have := (mem_regWireList_sliceFin _ a).mp ha
      have := (mem_regWireList_sliceFin _ b).mp hb
      subst heq; omega⟩⟩
  have hen : (htEnFlagWire s hBits c kStall kShift).val = 1 + s + kStall + kShift + 3 + s + hBits + 2 := rfl
  rcases List.mem_append.mp hm with h1 | h2
  · have := (mem_regWireList_sliceFin _ _).mp h1; omega
  · have := (mem_regWireList_sliceFin _ _).mp h2; omega

/-- **Exact 4-Case Stall Bijection Semantics (`compileStallStepLe_exact_action`)**:
    For every state with `cnt ≤ T_cut`, `compileStallStepLe` executes the EXACT 4-case
    `HeavyTailQCL.stallStep` bijection on `((cfg, tau), cnt)` with zero garbage on all clean
    scratch wires. -/
theorem compileStallStepLe_exact_action {s hBits c kStall kShift : Nat}
    (M : ObliviousCatMachine s hBits c) (T_cut : Nat) (hT : T_cut + 1 ≤ 2 ^ kStall)
    (out : Bool) (cfg : Fin s → Bool) (cnt : Fin (T_cut + 1))
    (sh : Fin (2 ^ kShift)) (tau : Fin c → Bool) :
    let next := stallStep M.phiBits M.atRootBits T_cut ((cfg, tau), cnt)
    toffoliCircuitAction (compileStallStepLe (kShift := kShift) M T_cut hT)
      (encodeHTState s hBits c kStall kShift out cfg ⟨cnt.val, by have := cnt.isLt; omega⟩ sh tau) =
    encodeHTState s hBits c kStall kShift out next.1.1
      ⟨next.2.val, by have := next.2.isLt; omega⟩ sh next.1.2 := by
  let cfgR := htCfgReg s hBits c kStall kShift
  let stallR := htStallReg s hBits c kStall kShift
  let en := htEnFlagWire s hBits c kStall kShift
  let lf := htLutFlagWire s hBits c kStall kShift
  let wf := htWrapFlagWire s hBits c kStall kShift
  let sc := htMcxScratch s hBits c kStall kShift
  let enReg : Fin 1 → Fin (htTotalWires s hBits c kStall kShift) := fun _ => en
  have hEnInj : Function.Injective enReg := fun a b _ => Fin.ext (by omega)
  have hDisjCfgEn : ∀ i : Fin s, ∀ j : Fin 1, enReg j ≠ cfgR i := fun i _ h => by
    have := congrArg Fin.val h; simp [enReg, en, cfgR, htEnFlagWire, htCfgReg, sliceFin] at this; omega
  have hDisjLfEn : ∀ j : Fin 1, lf ≠ enReg j := fun _ h => by
    have := congrArg Fin.val h; simp [enReg, en, lf, htEnFlagWire, htLutFlagWire] at this
  have hDisjScEn : ∀ s0 ∈ sc, ∀ j : Fin 1, enReg j ≠ s0 := fun s0 hs0 _ h => by
    have hm := (mem_regWireList_sliceFin _ s0).mp hs0
    have := congrArg Fin.val h; simp [enReg, en, htEnFlagWire] at this; omega
  have hDisjStallEn : ∀ i : Fin kStall, stallR i ≠ en := fun i h => by
    have := congrArg Fin.val h; simp [stallR, en, htStallReg, htEnFlagWire, sliceFin] at this; omega
  have hndCheck0 : ((regMatchPattern stallR (fun _ => false)).map Prod.fst ++ sc ++ [en]).Nodup := by
    rw [regMatchPattern_fst]
    have hndSt := regWireList_nodup_of_inj (sliceFin_inj (N := htTotalWires s hBits c kStall kShift)
      (base := 1 + s) (len := kStall) (by unfold htTotalWires htCleanWidth; omega))
    have hndSc := regWireList_nodup_of_inj (sliceFin_inj (N := htTotalWires s hBits c kStall kShift)
      (base := 1 + s + kStall + kShift + 3 + s + hBits + 4) (len := s + hBits + kStall + kShift + 4)
      (by unfold htTotalWires htCleanWidth; omega))
    rw [List.nodup_append]
    refine ⟨List.nodup_append.mpr ⟨hndSt, hndSc, fun a ha b hb heq => by
        have := (mem_regWireList_sliceFin _ a).mp ha
        have := (mem_regWireList_sliceFin _ b).mp hb; subst heq; omega⟩,
      nodup_single _, fun a ha b hb heq => by
        simp only [List.mem_singleton] at hb; subst hb; subst heq
        have henv : en.val = 1 + s + kStall + kShift + 3 + s + hBits + 2 := rfl
        rcases List.mem_append.mp ha with h1 | h2
        · have := (mem_regWireList_sliceFin _ _).mp h1; omega
        · have := (mem_regWireList_sliceFin _ _).mp h2; omega⟩
  let x0 := encodeHTState s hBits c kStall kShift out cfg ⟨cnt.val, by have := cnt.isLt; omega⟩ sh tau
  have hx0Z := encodeHTState_scratchZero s hBits c kStall kShift out cfg ⟨cnt.val, by have := cnt.isLt; omega⟩ sh tau
  have hx0_en : x0 en = false := encodeHTState_enFlag _ _ _ _ _ _ _ _ _ _
  have hx0_wf : x0 wf = false := encodeHTState_wrapFlag _ _ _ _ _ _ _ _ _ _
  dsimp only
  unfold compileStallStepLe
  simp only [toffoliCircuitAction_append]
  -- Phase A, Step 1: `en ← atRootClean cfg`
  rw [compileLutXor_action cfgR enReg lf sc (fun b _ => M.atRootClean b) x0
    (by rw [htMcxScratch_length]; omega) (htNodup_cfg_sc_lf _ _ _ _ _)
    hEnInj hDisjCfgEn hDisjLfEn hDisjScEn hx0Z.2.2.2.2.1 hx0Z.2.2.2.2.2]
  rw [encodeHTState_cfg]
  let x1 := xorRegBits enReg (fun _ => M.atRootClean cfg) x0
  have hx1_en : x1 en = M.atRootClean cfg := by
    have h := xorRegBits_apply hEnInj (fun _ => M.atRootClean cfg) x0 0
    simp only [enReg, hx0_en, Bool.false_bne] at h; exact h
  have hx1_stall : readRegBits stallR x1 = basisBits ⟨cnt.val, by have := cnt.isLt; omega⟩ := by
    rw [readRegBits_xorRegBits_disjoint (fun i _ => (hDisjStallEn i).symm)]
    exact encodeHTState_stall _ _ _ _ _ _ _ _ _ _
  have hx1_wf : x1 wf = false := by
    dsimp only [x1]
    rw [xorRegBits_outside _ _ (fun _ h => by have := congrArg Fin.val h; simp [enReg, en, wf, htEnFlagWire, htWrapFlagWire] at this)]
    exact hx0_wf
  have hx1_sc : ∀ s0 ∈ sc, x1 s0 = false := fun s0 hs0 => by
    dsimp only [x1]
    rw [xorRegBits_outside _ _ (fun j => hDisjScEn s0 hs0 j)]
    exact hx0Z.2.2.2.2.2 s0 hs0
  -- Phase A, Step 2: `compileControlledInc` on `stall` controlled on `en`
  rw [compileControlledIncLe_action T_cut hT en stallR wf sc x1 cnt hx1_stall
    (by rw [htMcxScratch_length]; omega) (htNodup_en_stall_sc_wf _ _ _ _ _) hx1_wf hx1_sc, hx1_en]
  let cnt1 : Fin (T_cut + 1) := if M.atRootClean cfg then modInc cnt else cnt
  let x2_base := encodeHTState s hBits c kStall kShift out cfg ⟨cnt1.val, by have := cnt1.isLt; omega⟩ sh tau
  have hx2_eq :
      (if M.atRootClean cfg then
         setRegBits stallR (basisBits ⟨(modInc cnt).val, by have := (modInc cnt).isLt; omega⟩) x1
       else x1) = xorRegBits enReg (fun _ => M.atRootClean cfg) x2_base := by
    by_cases hr : M.atRootClean cfg = true
    · simp only [hr, ↓reduceIte, cnt1, x2_base]
      funext w
      by_cases hwe : w = en
      · subst hwe
        rw [setRegBits_outside _ _ hDisjStallEn, hx1_en]
        have h := xorRegBits_apply hEnInj (fun _ => true)
          (encodeHTState s hBits c kStall kShift out cfg ⟨(modInc cnt).val, by have := (modInc cnt).isLt; omega⟩ sh tau) 0
        dsimp only [enReg] at h
        rw [encodeHTState_enFlag] at h
        exact hr.trans h.symm
      · have hneE : ∀ j : Fin 1, enReg j ≠ w := fun _ h => hwe h.symm
        rw [xorRegBits_outside _ _ hneE]
        dsimp only [x1]
        rw [← setRegBits_stall_encodeHTState s hBits c kStall kShift out cfg
          ⟨cnt.val, by have := cnt.isLt; omega⟩ ⟨(modInc cnt).val, by have := (modInc cnt).isLt; omega⟩ sh tau]
        by_cases hst : ∃ i : Fin kStall, stallR i = w
        · obtain ⟨i, rfl⟩ := hst
          have hStInj := htStallReg_inj s hBits c kStall kShift
          dsimp only [stallR]
          rw [setRegBits_apply hStInj, setRegBits_apply hStInj]
        · have hneS : ∀ i, stallR i ≠ w := fun i h => hst ⟨i, h⟩
          rw [setRegBits_outside _ _ hneS, setRegBits_outside _ _ hneS, xorRegBits_outside _ _ hneE]
    · have hrf : M.atRootClean cfg = false := Bool.eq_false_iff.mpr hr
      simp [cnt1, hrf, x2_base, x1, x0]
  rw [hx2_eq]
  -- Phase A, Step 3: uncompute `en ← 0`.
  have hx2Z := encodeHTState_scratchZero s hBits c kStall kShift out cfg ⟨cnt1.val, by have := cnt1.isLt; omega⟩ sh tau
  have hx2_lf : xorRegBits enReg (fun _ => M.atRootClean cfg) x2_base lf = false := by
    rw [xorRegBits_outside _ _ (fun j => (hDisjLfEn j).symm)]
    exact hx2Z.2.2.2.2.1
  have hx2_sc : ∀ s0 ∈ sc, xorRegBits enReg (fun _ => M.atRootClean cfg) x2_base s0 = false := fun s0 hs0 => by
    rw [xorRegBits_outside _ _ (fun j => hDisjScEn s0 hs0 j)]
    exact hx2Z.2.2.2.2.2 s0 hs0
  rw [compileLutXor_action cfgR enReg lf sc (fun b _ => M.atRootClean b) _
    (by rw [htMcxScratch_length]; omega) (htNodup_cfg_sc_lf _ _ _ _ _)
    hEnInj hDisjCfgEn hDisjLfEn hDisjScEn hx2_lf hx2_sc]
  rw [readRegBits_xorRegBits_disjoint hDisjCfgEn, encodeHTState_cfg, xorRegBits_involutive]
  -- Now we are cleanly at `x2_base`.
  -- Phase B, Step 4: `en ← (stall == 0)`
  rw [mcxCleanWires_action_on_zero_scratch _ sc en x2_base
    (by rw [regMatchPattern_length, htMcxScratch_length]; omega) hndCheck0 hx2Z.2.2.2.2.2]
  rw [ctrlsMatchWires_regMatchPattern, encodeHTState_stall]
  have hzero_iff : (basisBits (⟨cnt1.val, by have := cnt1.isLt; omega⟩ : Fin (2 ^ kStall)) = fun _ => false) ↔
      cnt1.val = 0 := by
    constructor
    · intro h
      have hbi := congrArg basisIndex h
      rw [basisIndex_basisBits] at hbi
      have hz : basisIndex (fun _ : Fin kStall => false) = zeroBasis kStall := by
        rw [← basisBits_zeroBasis, basisIndex_basisBits]
      rw [hz] at hbi; exact congrArg Fin.val hbi
    · intro h
      have hfin : (⟨cnt1.val, by have := cnt1.isLt; omega⟩ : Fin (2 ^ kStall)) = zeroBasis kStall :=
        Fin.ext h
      rw [hfin, basisBits_zeroBasis]
  have hdec0 : decide (basisBits (⟨cnt1.val, by have := cnt1.isLt; omega⟩ : Fin (2 ^ kStall)) = fun _ => false) =
      decide (cnt1.val = 0) := by
    by_cases h0 : cnt1.val = 0
    · rw [decide_eq_true (hzero_iff.mpr h0), decide_eq_true h0]
    · rw [decide_eq_false (fun h => h0 (hzero_iff.mp h)), decide_eq_false h0]
  rw [hdec0]
  let x3 := if decide (cnt1.val = 0) then toggleWireBit x2_base en else x2_base
  have hx3Z : (htStepRegs s hBits c kStall kShift).ScratchZero x3 := by
    have hen_not : ∀ w ∈ (htStepRegs s hBits c kStall kShift).allWires, w ≠ en := fun w hw h =>
      htEnFlag_notin_stepRegs s hBits c kStall kShift (by dsimp only [en] at h; rw [← h]; exact hw)
    have hkeep : ∀ w ∈ (htStepRegs s hBits c kStall kShift).allWires, x3 w = x2_base w := fun w hw => by
      dsimp only [x3]; cases decide (cnt1.val = 0) <;> simp [toggleWireBit, hen_not w hw]
    refine ⟨fun k => (hkeep _ (by simp [ObliviousStepRegs.allWires, htStepRegs, regWireList])).trans (hx2Z.1 k),
      fun i => (hkeep _ (by simp [ObliviousStepRegs.allWires, htStepRegs, regWireList])).trans (hx2Z.2.1 i),
      fun j => (hkeep _ (by simp [ObliviousStepRegs.allWires, htStepRegs, regWireList])).trans (hx2Z.2.2.1 j),
      (hkeep _ (by simp [ObliviousStepRegs.allWires, htStepRegs])).trans hx2Z.2.2.2.1,
      (hkeep _ (by simp [ObliviousStepRegs.allWires, htStepRegs])).trans hx2Z.2.2.2.2.1,
      fun s0 hs0 => (hkeep s0 (by unfold ObliviousStepRegs.allWires; simp only [List.mem_append]; right; exact hs0)).trans (hx2Z.2.2.2.2.2 s0 hs0)⟩
  -- Phase B, Step 5: `compileControlledLMTPhi` controlled on `en`.
  rw [compileControlledLMTPhi_exact_action M.hc en (htStepRegs s hBits c kStall kShift)
    (htStepRegs_valid s hBits c kStall kShift) (htEnFlag_notin_stepRegs s hBits c kStall kShift)
    (by unfold htStepRegs; dsimp only; rw [htMcxScratch_length]; omega)
    M.inv M.rho M.rhoInv M.rho_left_inv x3 hx3Z]
  have hx3_en : x3 en = decide (cnt1.val = 0) := by
    dsimp only [x3, x2_base, en]; cases decide (cnt1.val = 0) <;> simp [toggleWireBit, encodeHTState_enFlag]
  have hx3_cfg : readRegBits (htStepRegs s hBits c kStall kShift).cfg x3 = cfg := by
    funext i; dsimp only [readRegBits, htStepRegs, x3]
    have hne : htCfgReg s hBits c kStall kShift i ≠ en := (hDisjCfgEn i 0).symm
    cases decide (cnt1.val = 0) <;> simp [toggleWireBit, hne]
    all_goals exact congrFun (encodeHTState_cfg s hBits c kStall kShift out cfg _ sh tau) i
  have hx3_cat : readRegBits (htStepRegs s hBits c kStall kShift).cat x3 = tau := by
    funext j; dsimp only [readRegBits, htStepRegs, x3]
    have hne : htCatReg s hBits c kStall kShift j ≠ en := fun h => by
      have := congrArg Fin.val h; simp [htCatReg, sliceFin, en, htEnFlagWire, htCleanWidth] at this; omega
    cases decide (cnt1.val = 0) <;> simp [toggleWireBit, hne]
    all_goals exact congrFun (encodeHTState_cat s hBits c kStall kShift out cfg _ sh tau) j
  rw [hx3_en, hx3_cfg, hx3_cat]
  let st' := if decide (cnt1.val = 0) then M.phiBits (cfg, tau) else (cfg, tau)
  let x4_base := encodeHTState s hBits c kStall kShift out st'.1 ⟨cnt1.val, by have := cnt1.isLt; omega⟩ sh st'.2
  have hx4_eq :
      setRegBits (htStepRegs s hBits c kStall kShift).cfg st'.1
        (setRegBits (htStepRegs s hBits c kStall kShift).cat st'.2 x3) =
      if decide (cnt1.val = 0) then toggleWireBit x4_base en else x4_base := by
    dsimp only [htStepRegs]
    cases h0 : decide (cnt1.val = 0) with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, x3, h0]
        exact setRegBits_cfg_cat_encodeHTState _ _ _ _ _ _ _ _ _ _ _ _
    | true =>
        simp only [↓reduceIte, x3, h0]
        funext w
        by_cases hwe : w = en
        · subst hwe
          have hneCfg : ∀ i, htCfgReg s hBits c kStall kShift i ≠ en := fun i => (hDisjCfgEn i 0).symm
          have hneCat : ∀ j, htCatReg s hBits c kStall kShift j ≠ en := fun j h => by
            have := congrArg Fin.val h; simp [htCatReg, sliceFin, en, htEnFlagWire, htCleanWidth] at this; omega
          rw [setRegBits_outside _ _ hneCfg, setRegBits_outside _ _ hneCat]
          simp [toggleWireBit, x4_base, x2_base, en, encodeHTState_enFlag]
        · simp only [toggleWireBit, hwe, ↓reduceIte]
          dsimp only [x4_base]
          rw [← setRegBits_cfg_cat_encodeHTState s hBits c kStall kShift out cfg st'.1
            ⟨cnt1.val, by have := cnt1.isLt; omega⟩ sh tau st'.2]
          by_cases hmc : ∃ i, htCfgReg s hBits c kStall kShift i = w
          · obtain ⟨i, rfl⟩ := hmc
            have hCfgInj := htCfgReg_inj s hBits c kStall kShift
            rw [setRegBits_apply hCfgInj, setRegBits_apply hCfgInj]
          · have hneCfg : ∀ i, htCfgReg s hBits c kStall kShift i ≠ w := fun i h => hmc ⟨i, h⟩
            rw [setRegBits_outside _ _ hneCfg, setRegBits_outside _ _ hneCfg]
            by_cases hmcat : ∃ j, htCatReg s hBits c kStall kShift j = w
            · obtain ⟨j, rfl⟩ := hmcat
              have hCatInj := htCatReg_inj s hBits c kStall kShift
              rw [setRegBits_apply hCatInj, setRegBits_apply hCatInj]
            · have hneCat : ∀ j, htCatReg s hBits c kStall kShift j ≠ w := fun j h => hmcat ⟨j, h⟩
              rw [setRegBits_outside _ _ hneCat, setRegBits_outside _ _ hneCat]
              simp [toggleWireBit, hwe, x2_base]
  change toffoliCircuitAction _ (setRegBits (htStepRegs s hBits c kStall kShift).cfg st'.1
      (setRegBits (htStepRegs s hBits c kStall kShift).cat st'.2 x3)) = _
  rw [hx4_eq]
  -- Phase B, Step 6: uncompute `en ← 0`.
  have hx4Z := encodeHTState_scratchZero s hBits c kStall kShift out st'.1 ⟨cnt1.val, by have := cnt1.isLt; omega⟩ sh st'.2
  have hx4_sc : ∀ s0 ∈ sc, (if decide (cnt1.val = 0) then toggleWireBit x4_base en else x4_base) s0 = false :=
    fun s0 hs0 => by
      have hne : s0 ≠ en := (hDisjScEn s0 hs0 0).symm
      cases decide (cnt1.val = 0) <;> simp [toggleWireBit, hne]
      all_goals exact hx4Z.2.2.2.2.2 s0 hs0
  rw [mcxCleanWires_action_on_zero_scratch _ sc en _
    (by rw [regMatchPattern_length, htMcxScratch_length]; omega) hndCheck0 hx4_sc,
    ctrlsMatchWires_regMatchPattern]
  have hx4_stall : readRegBits stallR (if decide (cnt1.val = 0) then toggleWireBit x4_base en else x4_base) =
      basisBits ⟨cnt1.val, by have := cnt1.isLt; omega⟩ := by
    funext i; dsimp only [readRegBits]
    cases decide (cnt1.val = 0) <;> simp [toggleWireBit, hDisjStallEn i]
    all_goals exact congrFun (encodeHTState_stall s hBits c kStall kShift out st'.1 _ sh st'.2) i
  rw [hx4_stall, hdec0]
  have hx4_clean : (if decide (cnt1.val = 0) then
      toggleWireBit (if decide (cnt1.val = 0) then toggleWireBit x4_base en else x4_base) en
    else if decide (cnt1.val = 0) then toggleWireBit x4_base en else x4_base) = x4_base := by
    cases decide (cnt1.val = 0) <;> simp [toggleWireBit_involutive]
  rw [hx4_clean]
  -- Match `(st', cnt1)` with the 4-case definition of `HeavyTailQCL.stallStep`.
  have h4case : (st', cnt1) = stallStep M.phiBits M.atRootBits T_cut ((cfg, tau), cnt) := by
    unfold stallStep ObliviousCatMachine.atRootBits
    dsimp only [st', cnt1]
    by_cases hr : M.atRootClean cfg = true
    · simp only [hr, ↓reduceIte]
      by_cases hlt : cnt.val < T_cut
      · have hmod : (modInc cnt).val = cnt.val + 1 := by
          simp only [modInc]; exact Nat.mod_eq_of_lt (by omega)
        have hne0 : (modInc cnt).val ≠ 0 := by omega
        simp only [hlt, ↓reduceDIte, decide_eq_false hne0, Bool.false_eq_true, ↓reduceIte]
        exact Prod.ext rfl (Fin.ext hmod)
      · have hce : cnt.val = T_cut := by have := cnt.isLt; omega
        have hmod : (modInc cnt).val = 0 := by simp [modInc, hce]
        simp only [hlt, ↓reduceDIte, hmod, decide_true, ↓reduceIte]
        exact Prod.ext rfl (Fin.ext hmod)
    · have hrf : M.atRootClean cfg = false := Bool.eq_false_iff.mpr hr
      simp only [hrf, Bool.false_eq_true, ↓reduceIte]
      by_cases hc0 : cnt.val = 0
      · simp only [hc0, ↓reduceIte, decide_true]
        exact Prod.ext rfl (Fin.ext hc0)
      · simp only [hc0, ↓reduceIte, decide_false, Bool.false_eq_true]
  have hst1 : st'.1 = (stallStep M.phiBits M.atRootBits T_cut ((cfg, tau), cnt)).1.1 :=
    congrArg (fun p => p.1.1) h4case
  have hst2 : st'.2 = (stallStep M.phiBits M.atRootBits T_cut ((cfg, tau), cnt)).1.2 :=
    congrArg (fun p => p.1.2) h4case
  have hcnt_eq : (⟨cnt1.val, by have := cnt1.isLt; omega⟩ : Fin (2 ^ kStall)) =
      ⟨(stallStep M.phiBits M.atRootBits T_cut ((cfg, tau), cnt)).2.val,
        by have := (stallStep M.phiBits M.atRootBits T_cut ((cfg, tau), cnt)).2.isLt; omega⟩ :=
    Fin.ext (congrArg (fun p => p.2.val) h4case)
  dsimp only [x4_base]
  rw [hst1, hst2, hcnt_eq]

/-- `T_cut`-fold iterated stall walk `U_{x, T_cut} = S_x^{T_cut}`. -/
def compileStallWalkLe {s hBits c kStall kShift : Nat}
    (M : ObliviousCatMachine s hBits c) (T_cut : Nat) (hT : T_cut + 1 ≤ 2 ^ kStall) :
    CircuitCode (htTotalWires s hBits c kStall kShift) :=
  repeatCircuit T_cut (compileStallStepLe M T_cut hT)

theorem compileStallWalkLe_toffoliOnly {s hBits c kStall kShift : Nat}
    (M : ObliviousCatMachine s hBits c) (T_cut : Nat) (hT : T_cut + 1 ≤ 2 ^ kStall) :
    isToffoliOnlyCircuit (compileStallWalkLe (kShift := kShift) M T_cut hT) :=
  repeatCircuit_toffoliOnly T_cut (compileStallStepLe_toffoliOnly M T_cut hT)

theorem compileStallWalkLe_length_le {s hBits c kStall kShift : Nat}
    (M : ObliviousCatMachine s hBits c) (T_cut : Nat) (hT : T_cut + 1 ≤ 2 ^ kStall) :
    (compileStallWalkLe (kShift := kShift) M T_cut hT).length ≤
      T_cut * stallStepGateBound s hBits c kStall := by
  unfold compileStallWalkLe
  rw [repeatCircuit_length]
  exact Nat.mul_le_mul_left T_cut (compileStallStepLe_length_le M T_cut hT)

theorem compileStallWalkLe_exact_action {s hBits c kStall kShift : Nat}
    (M : ObliviousCatMachine s hBits c) (T_cut : Nat) (hT : T_cut + 1 ≤ 2 ^ kStall)
    (out : Bool) (sh : Fin (2 ^ kShift))
    (cfg : Fin s → Bool) (cnt : Fin (T_cut + 1)) (tau : Fin c → Bool) :
    let res := htIter (stallStep M.phiBits M.atRootBits T_cut) T_cut ((cfg, tau), cnt)
    toffoliCircuitAction (compileStallWalkLe (kShift := kShift) M T_cut hT)
      (encodeHTState s hBits c kStall kShift out cfg ⟨cnt.val, by have := cnt.isLt; omega⟩ sh tau) =
    encodeHTState s hBits c kStall kShift out res.1.1
      ⟨res.2.val, by have := res.2.isLt; omega⟩ sh res.1.2 := by
  unfold compileStallWalkLe
  rw [repeatCircuit_action]
  have hiter : ∀ (t : Nat) (st : ((Fin s → Bool) × (Fin c → Bool)) × Fin (T_cut + 1)),
      let res := htIter (stallStep M.phiBits M.atRootBits T_cut) t st
      htIter (toffoliCircuitAction (compileStallStepLe (kShift := kShift) M T_cut hT)) t
        (encodeHTState s hBits c kStall kShift out st.1.1 ⟨st.2.val, by have := st.2.isLt; omega⟩ sh st.1.2) =
      encodeHTState s hBits c kStall kShift out res.1.1
        ⟨res.2.val, by have := res.2.isLt; omega⟩ sh res.1.2 := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
        intro st
        dsimp only
        rw [htIter_succ, ih st]
        let r0 := htIter (stallStep M.phiBits M.atRootBits T_cut) t st
        exact compileStallStepLe_exact_action M T_cut hT out r0.1.1 r0.2 sh r0.1.2
  exact hiter T_cut ((cfg, tau), cnt)

theorem compileStallWalkLe_reverse_exact_action {s hBits c kStall kShift : Nat}
    (M : ObliviousCatMachine s hBits c) (T_cut : Nat) (hT : T_cut + 1 ≤ 2 ^ kStall)
    (out : Bool) (sh : Fin (2 ^ kShift))
    (cfg : Fin s → Bool) (cnt : Fin (T_cut + 1)) (tau : Fin c → Bool) :
    let res := htIter (stallStepInv M.phiInvBits M.atRootBits T_cut) T_cut ((cfg, tau), cnt)
    toffoliCircuitAction (compileStallWalkLe (kShift := kShift) M T_cut hT).reverse
      (encodeHTState s hBits c kStall kShift out cfg ⟨cnt.val, by have := cnt.isLt; omega⟩ sh tau) =
    encodeHTState s hBits c kStall kShift out res.1.1
      ⟨res.2.val, by have := res.2.isLt; omega⟩ sh res.1.2 := by
  let enc : (((Fin s → Bool) × (Fin c → Bool)) × Fin (T_cut + 1)) →
      (Fin (htTotalWires s hBits c kStall kShift) → Bool) := fun st =>
    encodeHTState s hBits c kStall kShift out st.1.1 ⟨st.2.val, by have := st.2.isLt; omega⟩ sh st.1.2
  exact toffoliCircuitAction_reverse_of_clean_bijection
    (compileStallWalkLe M T_cut hT) enc
    (htIter (stallStep M.phiBits M.atRootBits T_cut) T_cut)
    (htIter (stallStepInv M.phiInvBits M.atRootBits T_cut) T_cut)
    (htIter_right_inv _ _ (stallStep_right_inv M.phiBits M.phiInvBits M.phiBits_right_inv M.atRootBits T_cut) T_cut)
    (fun ⟨⟨cfg0, tau0⟩, cnt0⟩ => compileStallWalkLe_exact_action M T_cut hT out sh cfg0 cnt0 tau0)
    ((cfg, tau), cnt)

/-- **Gate-Level Truncated Bennett Probe Compiler (`compileBennettProbeLe`)**:
    `prepClean0 ++ S_x^{T_cut} ++ CCNOT_{atRoot ∧ ans → out} ++ (S_x^{T_cut})† ++ prepClean0†`
    in `≤ 2 * T_cut * stallStepGateBound + 2^s * (8*s + 3) + 2*s` `{X, CNOT, Toffoli}` gates. -/
def compileBennettProbeLe {s hBits c kStall kShift : Nat}
    (M : ObliviousCatMachine s hBits c) (clean0 : Fin s → Bool)
    (T_cut : Nat) (hT : T_cut + 1 ≤ 2 ^ kStall) :
    CircuitCode (htTotalWires s hBits c kStall kShift) :=
  let cfg := htCfgReg s hBits c kStall kShift
  let outR := htOutReg s hBits c kStall kShift
  let lf := htLutFlagWire s hBits c kStall kShift
  let sc := htMcxScratch s hBits c kStall kShift
  let prep := compileXorConst cfg clean0
  let walk := compileStallWalkLe (kShift := kShift) M T_cut hT
  let readout := compileLutXor cfg outR lf sc (fun b _ => M.atRootClean b && M.ansClean b)
  prep ++ walk ++ readout ++ walk.reverse ++ prep.reverse

theorem compileBennettProbeLe_toffoliOnly {s hBits c kStall kShift : Nat}
    (M : ObliviousCatMachine s hBits c) (clean0 : Fin s → Bool)
    (T_cut : Nat) (hT : T_cut + 1 ≤ 2 ^ kStall) :
    isToffoliOnlyCircuit (compileBennettProbeLe (kShift := kShift) M clean0 T_cut hT) := by
  unfold compileBennettProbeLe
  exact isToffoliOnlyCircuit_append
    (isToffoliOnlyCircuit_append
      (isToffoliOnlyCircuit_append
        (isToffoliOnlyCircuit_append (compileXorConst_toffoliOnly _ _)
          (compileStallWalkLe_toffoliOnly M T_cut hT))
        (compileLutXor_toffoliOnly _ _ _ _ _))
      (isToffoliOnlyCircuit_reverse (compileStallWalkLe_toffoliOnly M T_cut hT)))
    (isToffoliOnlyCircuit_reverse (compileXorConst_toffoliOnly _ _))

theorem compileBennettProbeLe_length_le {s hBits c kStall kShift : Nat}
    (M : ObliviousCatMachine s hBits c) (clean0 : Fin s → Bool)
    (T_cut : Nat) (hT : T_cut + 1 ≤ 2 ^ kStall) :
    (compileBennettProbeLe (kShift := kShift) M clean0 T_cut hT).length ≤
      2 * (T_cut * stallStepGateBound s hBits c kStall) + 2 ^ s * (8 * s + 3) + 2 * s := by
  unfold compileBennettProbeLe
  simp only [List.length_append, List.length_reverse]
  have hp := compileXorConst_length_le (htCfgReg s hBits c kStall kShift) clean0
  have hw := compileStallWalkLe_length_le (kShift := kShift) M T_cut hT
  have hr := compileLutXor_length_le (htCfgReg s hBits c kStall kShift)
    (htOutReg s hBits c kStall kShift) (htLutFlagWire s hBits c kStall kShift)
    (htMcxScratch s hBits c kStall kShift) (fun b _ => M.atRootClean b && M.ansClean b)
  have hc1 : 8 * s + 1 + 2 = 8 * s + 3 := by omega
  rw [hc1] at hr; omega

theorem compileBennettProbeLe_exact_action {s hBits c kStall kShift : Nat}
    (M : ObliviousCatMachine s hBits c) (clean0 : Fin s → Bool)
    (T_cut : Nat) (hT : T_cut + 1 ≤ 2 ^ kStall)
    (out : Bool) (sh : Fin (2 ^ kShift)) (tau : Fin c → Bool) :
    let dMid := (htIter (stallStep M.phiBits M.atRootBits T_cut) T_cut
      ((clean0, tau), ⟨0, Nat.zero_lt_succ T_cut⟩)).1
    toffoliCircuitAction (compileBennettProbeLe (kShift := kShift) M clean0 T_cut hT)
      (encodeHTState s hBits c kStall kShift out (fun _ => false) (zeroBasis kStall) sh tau) =
    encodeHTState s hBits c kStall kShift (xor out (M.atRootBits dMid && M.ansBits dMid))
      (fun _ => false) (zeroBasis kStall) sh tau := by
  have hCfgInj := htCfgReg_inj s hBits c kStall kShift
  have hOutInj := htOutReg_inj s hBits c kStall kShift
  have hDisjCfgOut : ∀ i : Fin s, ∀ j : Fin 1, htOutReg s hBits c kStall kShift j ≠ htCfgReg s hBits c kStall kShift i :=
    fun i j h => by have := congrArg Fin.val h; simp [htOutReg, htCfgReg, sliceFin] at this; omega
  have hDisjLfOut : ∀ j : Fin 1, htLutFlagWire s hBits c kStall kShift ≠ htOutReg s hBits c kStall kShift j :=
    fun j h => by have := congrArg Fin.val h; simp [htOutReg, htLutFlagWire, sliceFin] at this
  have hDisjScOut : ∀ s0 ∈ htMcxScratch s hBits c kStall kShift, ∀ j : Fin 1,
      htOutReg s hBits c kStall kShift j ≠ s0 := fun s0 hs0 j h => by
    have hm := (mem_regWireList_sliceFin _ s0).mp hs0
    have := congrArg Fin.val h; simp [htOutReg, sliceFin] at this; omega
  dsimp only
  unfold compileBennettProbeLe
  simp only [toffoliCircuitAction_append]
  -- Step 1: `prepClean0`
  rw [compileXorConst_action _ clean0 hCfgInj, xorRegBits_cfg_encodeHTState]
  have h0xor : (fun i : Fin s => xor false (clean0 i)) = clean0 := funext (fun i => Bool.false_bne _)
  rw [h0xor]
  -- Step 2: `walk`
  have hz_eq : zeroBasis kStall = ⟨(⟨0, Nat.zero_lt_succ T_cut⟩ : Fin (T_cut + 1)).val, by omega⟩ := rfl
  rw [hz_eq, compileStallWalkLe_exact_action M T_cut hT out sh clean0 ⟨0, Nat.zero_lt_succ T_cut⟩ tau]
  let res := htIter (stallStep M.phiBits M.atRootBits T_cut) T_cut ((clean0, tau), ⟨0, Nat.zero_lt_succ T_cut⟩)
  have hresZ := encodeHTState_scratchZero s hBits c kStall kShift out res.1.1
    ⟨res.2.val, by have := res.2.isLt; omega⟩ sh res.1.2
  -- Step 3: `readout`
  rw [compileLutXor_action _ _ _ _ _ _ (by rw [htMcxScratch_length]; omega)
    (htNodup_cfg_sc_lf _ _ _ _ _) hOutInj hDisjCfgOut hDisjLfOut hDisjScOut hresZ.2.2.2.2.1 hresZ.2.2.2.2.2]
  rw [encodeHTState_cfg, xorRegBits_out_encodeHTState]
  -- Step 4: `walk.reverse`
  rw [compileStallWalkLe_reverse_exact_action M T_cut hT (xor out (M.atRootClean res.1.1 && M.ansClean res.1.1))
    sh res.1.1 res.2 res.1.2]
  have hback : htIter (stallStepInv M.phiInvBits M.atRootBits T_cut) T_cut res =
      ((clean0, tau), ⟨0, Nat.zero_lt_succ T_cut⟩) :=
    htIter_left_inv _ _ (stallStep_left_inv M.phiBits M.phiInvBits M.phiBits_left_inv M.atRootBits T_cut) T_cut _
  have hb1 : (htIter (stallStepInv M.phiInvBits M.atRootBits T_cut) T_cut res).1.1 = clean0 :=
    congrArg (fun p => p.1.1) hback
  have hb2 : (htIter (stallStepInv M.phiInvBits M.atRootBits T_cut) T_cut res).1.2 = tau :=
    congrArg (fun p => p.1.2) hback
  have hbc : (⟨(htIter (stallStepInv M.phiInvBits M.atRootBits T_cut) T_cut res).2.val, by omega⟩ : Fin (2 ^ kStall)) =
      zeroBasis kStall := Fin.ext (congrArg (fun p => p.2.val) hback)
  rw [hb1, hb2, hbc]
  -- Step 5: `prepClean0.reverse`
  have hprep_rev := toffoliCircuitAction_reverse_of_clean_bijection
    (compileXorConst (htCfgReg s hBits c kStall kShift) clean0)
    (fun cfg => encodeHTState s hBits c kStall kShift
      (xor out (M.atRootClean res.1.1 && M.ansClean res.1.1)) cfg (zeroBasis kStall) sh tau)
    (fun cfg i => xor (cfg i) (clean0 i)) (fun cfg i => xor (cfg i) (clean0 i))
    (fun cfg => funext (fun i => by cases cfg i <;> cases clean0 i <;> rfl))
    (fun cfg => by rw [compileXorConst_action _ clean0 hCfgInj, xorRegBits_cfg_encodeHTState])
    clean0
  rw [hprep_rev]
  have hself : (fun i : Fin s => xor (clean0 i) (clean0 i)) = fun _ => false :=
    funext (fun i => by cases clean0 i <;> rfl)
  rw [hself]; rfl

/-- **Flagship Theorem (`compiled_rclp_evalCircuitMat_exact_le` & `compiled_rclp_realizesCatalytic`)**:
    For any oblivious catalytic machine `M` halting from `(clean0, τ)` within `T_max` steps with
    output `f_x` on every catalyst `τ ∈ Fin (2^c)` (e.g. any `RCLP` machine), the compiled
    elementary `{X, CNOT, Toffoli}` circuit `compileBennettProbeLe M clean0 T_max hT`:
    1. Contains strictly `{pauliX, cnot, toffoli}` gates (`hadamardCount = 0`).
    2. Obeys the explicit closed-form polynomial gate-count bound.
    3. Satisfies `Syntax.RealizesCatalytic (boolXorMat f_x) (evalCircuitMat circ)`.
    4. Acts on every entangled catalyst+reference state `|b0⟩ |0^a⟩ |Ψ⟩_{CR}` via
       `(evalCircuitMat circ ⊗ I_{dR})` as `|b0 ⊕ f_x⟩ |0^a⟩ |Ψ⟩_{CR}` with exact `0` error. -/
theorem compiled_rclp_evalCircuitMat_exact_le {s hBits c kStall Rdim : Nat}
    (M : ObliviousCatMachine s hBits c) (clean0 : Fin (2 ^ s))
    (T_max : Nat) (hT : T_max + 1 ≤ 2 ^ kStall) (f_x : Bool)
    (tHit : Fin (2 ^ c) → Nat)
    (hTle : ∀ tau, tHit tau ≤ T_max)
    (hhit : ∀ tau,
      M.atRootClean (basisBits (htIter M.phiIdx (tHit tau) (clean0, tau)).1) = true ∧
      M.ansClean (basisBits (htIter M.phiIdx (tHit tau) (clean0, tau)).1) = f_x)
    (hfirst : ∀ tau j, j < tHit tau →
      M.atRootClean (basisBits (htIter M.phiIdx j (clean0, tau)).1) = false) :
    let circ := compileBennettProbeLe (kShift := 0) M (basisBits clean0) T_max hT
    isToffoliOnlyCircuit circ ∧
    hadamardCount circ = 0 ∧
    circ.length ≤ 2 * (T_max * stallStepGateBound s hBits c kStall) + 2 ^ s * (8 * s + 3) + 2 * s ∧
    RealizesCatalytic (k := 1) (a := htCleanWidth s hBits kStall 0) (c := c)
      (boolXorMat f_x) (evalCircuitMat circ) ∧
    ∀ (b0 : Bool) (psiCR : Fin (2 ^ c) → Fin Rdim → DyadicQ),
      applyCircuitTensor circ (initCompiledEPR b0 psiCR) =
        initCompiledEPR (xor b0 f_x) psiCR := by
  intro circ
  have htof := compileBennettProbeLe_toffoliOnly (kShift := 0) M (basisBits clean0) T_max hT
  have hreal : RealizesCatalytic (k := 1) (a := htCleanWidth s hBits kStall 0) (c := c)
      (boolXorMat f_x) (evalCircuitMat circ) := by
    apply realizesCatalytic_of_encodeHTState circ htof f_x
    intro b tau
    rw [compileBennettProbeLe_exact_action M (basisBits clean0) T_max hT b (zeroBasis 0) (basisBits tau)]
    have hfast := stallStep_pow_Tcut_fast M.phiBits M.atRootBits T_max (basisBits clean0, basisBits tau)
      (hTle tau)
      (by rw [M.iter_phiIdx_comm]; exact (hhit tau).1)
      (fun j hj => by rw [M.iter_phiIdx_comm]; exact hfirst tau j hj)
    rw [hfast, M.iter_phiIdx_comm]
    simp only [ObliviousCatMachine.atRootBits, ObliviousCatMachine.ansBits, (hhit tau).1, (hhit tau).2,
      Bool.true_and]
  exact ⟨htof, hadamardCount_eq_zero_of_toffoliOnly htof,
    compileBennettProbeLe_length_le M (basisBits clean0) T_max hT,
    hreal,
    fun b0 psiCR => applyCircuitTensor_of_realizesCatalytic circ f_x hreal b0 psiCR⟩

/-! #### Strict-width interfaces

The stall chain above is stated under the tight width `T + 1 ≤ 2^kStall` (counter values
`0..T` fit; see `compileControlledIncLe`). The original strict-width names below are the
`T + 1 < 2^kStall` specializations, with unchanged circuits on that range. -/

/-- Strict-width form of `compileStallStepLe` (`T + 1 < 2^kStall`). -/
def compileStallStep {s hBits c kStall kShift : Nat}
    (M : ObliviousCatMachine s hBits c) (T_cut : Nat) (hT : T_cut + 1 < 2 ^ kStall) :
    CircuitCode (htTotalWires s hBits c kStall kShift) :=
  compileStallStepLe M T_cut (Nat.le_of_lt hT)

theorem compileStallStep_toffoliOnly {s hBits c kStall kShift : Nat}
    (M : ObliviousCatMachine s hBits c) (T_cut : Nat) (hT : T_cut + 1 < 2 ^ kStall) :
    isToffoliOnlyCircuit (compileStallStep (kShift := kShift) M T_cut hT) :=
  compileStallStepLe_toffoliOnly (kShift := kShift) M T_cut (Nat.le_of_lt hT)

theorem compileStallStep_length_le {s hBits c kStall kShift : Nat}
    (M : ObliviousCatMachine s hBits c) (T_cut : Nat) (hT : T_cut + 1 < 2 ^ kStall) :
    (compileStallStep (kShift := kShift) M T_cut hT).length ≤
      stallStepGateBound s hBits c kStall :=
  compileStallStepLe_length_le (kShift := kShift) M T_cut (Nat.le_of_lt hT)

theorem compileStallStep_exact_action {s hBits c kStall kShift : Nat}
    (M : ObliviousCatMachine s hBits c) (T_cut : Nat) (hT : T_cut + 1 < 2 ^ kStall)
    (out : Bool) (cfg : Fin s → Bool) (cnt : Fin (T_cut + 1))
    (sh : Fin (2 ^ kShift)) (tau : Fin c → Bool) :
    let next := stallStep M.phiBits M.atRootBits T_cut ((cfg, tau), cnt)
    toffoliCircuitAction (compileStallStep (kShift := kShift) M T_cut hT)
      (encodeHTState s hBits c kStall kShift out cfg ⟨cnt.val, by have := cnt.isLt; omega⟩ sh tau) =
    encodeHTState s hBits c kStall kShift out next.1.1
      ⟨next.2.val, by have := next.2.isLt; omega⟩ sh next.1.2 :=
  compileStallStepLe_exact_action (kShift := kShift) M T_cut (Nat.le_of_lt hT) out cfg cnt sh tau

/-- Strict-width form of `compileStallWalkLe` (`T + 1 < 2^kStall`). -/
def compileStallWalk {s hBits c kStall kShift : Nat}
    (M : ObliviousCatMachine s hBits c) (T_cut : Nat) (hT : T_cut + 1 < 2 ^ kStall) :
    CircuitCode (htTotalWires s hBits c kStall kShift) :=
  compileStallWalkLe M T_cut (Nat.le_of_lt hT)

theorem compileStallWalk_toffoliOnly {s hBits c kStall kShift : Nat}
    (M : ObliviousCatMachine s hBits c) (T_cut : Nat) (hT : T_cut + 1 < 2 ^ kStall) :
    isToffoliOnlyCircuit (compileStallWalk (kShift := kShift) M T_cut hT) :=
  compileStallWalkLe_toffoliOnly (kShift := kShift) M T_cut (Nat.le_of_lt hT)

theorem compileStallWalk_length_le {s hBits c kStall kShift : Nat}
    (M : ObliviousCatMachine s hBits c) (T_cut : Nat) (hT : T_cut + 1 < 2 ^ kStall) :
    (compileStallWalk (kShift := kShift) M T_cut hT).length ≤
      T_cut * stallStepGateBound s hBits c kStall :=
  compileStallWalkLe_length_le (kShift := kShift) M T_cut (Nat.le_of_lt hT)

theorem compileStallWalk_exact_action {s hBits c kStall kShift : Nat}
    (M : ObliviousCatMachine s hBits c) (T_cut : Nat) (hT : T_cut + 1 < 2 ^ kStall)
    (out : Bool) (sh : Fin (2 ^ kShift))
    (cfg : Fin s → Bool) (cnt : Fin (T_cut + 1)) (tau : Fin c → Bool) :
    let res := htIter (stallStep M.phiBits M.atRootBits T_cut) T_cut ((cfg, tau), cnt)
    toffoliCircuitAction (compileStallWalk (kShift := kShift) M T_cut hT)
      (encodeHTState s hBits c kStall kShift out cfg ⟨cnt.val, by have := cnt.isLt; omega⟩ sh tau) =
    encodeHTState s hBits c kStall kShift out res.1.1
      ⟨res.2.val, by have := res.2.isLt; omega⟩ sh res.1.2 :=
  compileStallWalkLe_exact_action (kShift := kShift) M T_cut (Nat.le_of_lt hT) out sh cfg cnt tau

theorem compileStallWalk_reverse_exact_action {s hBits c kStall kShift : Nat}
    (M : ObliviousCatMachine s hBits c) (T_cut : Nat) (hT : T_cut + 1 < 2 ^ kStall)
    (out : Bool) (sh : Fin (2 ^ kShift))
    (cfg : Fin s → Bool) (cnt : Fin (T_cut + 1)) (tau : Fin c → Bool) :
    let res := htIter (stallStepInv M.phiInvBits M.atRootBits T_cut) T_cut ((cfg, tau), cnt)
    toffoliCircuitAction (compileStallWalk (kShift := kShift) M T_cut hT).reverse
      (encodeHTState s hBits c kStall kShift out cfg ⟨cnt.val, by have := cnt.isLt; omega⟩ sh tau) =
    encodeHTState s hBits c kStall kShift out res.1.1
      ⟨res.2.val, by have := res.2.isLt; omega⟩ sh res.1.2 :=
  compileStallWalkLe_reverse_exact_action (kShift := kShift) M T_cut (Nat.le_of_lt hT) out sh cfg cnt tau

/-- Strict-width form of `compileBennettProbeLe` (`T + 1 < 2^kStall`). -/
def compileBennettProbe {s hBits c kStall kShift : Nat}
    (M : ObliviousCatMachine s hBits c) (clean0 : Fin s → Bool)
    (T_cut : Nat) (hT : T_cut + 1 < 2 ^ kStall) :
    CircuitCode (htTotalWires s hBits c kStall kShift) :=
  compileBennettProbeLe M clean0 T_cut (Nat.le_of_lt hT)

theorem compileBennettProbe_toffoliOnly {s hBits c kStall kShift : Nat}
    (M : ObliviousCatMachine s hBits c) (clean0 : Fin s → Bool)
    (T_cut : Nat) (hT : T_cut + 1 < 2 ^ kStall) :
    isToffoliOnlyCircuit (compileBennettProbe (kShift := kShift) M clean0 T_cut hT) :=
  compileBennettProbeLe_toffoliOnly (kShift := kShift) M clean0 T_cut (Nat.le_of_lt hT)

theorem compileBennettProbe_length_le {s hBits c kStall kShift : Nat}
    (M : ObliviousCatMachine s hBits c) (clean0 : Fin s → Bool)
    (T_cut : Nat) (hT : T_cut + 1 < 2 ^ kStall) :
    (compileBennettProbe (kShift := kShift) M clean0 T_cut hT).length ≤
      2 * (T_cut * stallStepGateBound s hBits c kStall) + 2 ^ s * (8 * s + 3) + 2 * s :=
  compileBennettProbeLe_length_le (kShift := kShift) M clean0 T_cut (Nat.le_of_lt hT)

theorem compileBennettProbe_exact_action {s hBits c kStall kShift : Nat}
    (M : ObliviousCatMachine s hBits c) (clean0 : Fin s → Bool)
    (T_cut : Nat) (hT : T_cut + 1 < 2 ^ kStall)
    (out : Bool) (sh : Fin (2 ^ kShift)) (tau : Fin c → Bool) :
    let dMid := (htIter (stallStep M.phiBits M.atRootBits T_cut) T_cut
      ((clean0, tau), ⟨0, Nat.zero_lt_succ T_cut⟩)).1
    toffoliCircuitAction (compileBennettProbe (kShift := kShift) M clean0 T_cut hT)
      (encodeHTState s hBits c kStall kShift out (fun _ => false) (zeroBasis kStall) sh tau) =
    encodeHTState s hBits c kStall kShift (xor out (M.atRootBits dMid && M.ansBits dMid))
      (fun _ => false) (zeroBasis kStall) sh tau :=
  compileBennettProbeLe_exact_action (kShift := kShift) M clean0 T_cut (Nat.le_of_lt hT) out sh tau

theorem compiled_rclp_evalCircuitMat_exact {s hBits c kStall Rdim : Nat}
    (M : ObliviousCatMachine s hBits c) (clean0 : Fin (2 ^ s))
    (T_max : Nat) (hT : T_max + 1 < 2 ^ kStall) (f_x : Bool)
    (tHit : Fin (2 ^ c) → Nat)
    (hTle : ∀ tau, tHit tau ≤ T_max)
    (hhit : ∀ tau,
      M.atRootClean (basisBits (htIter M.phiIdx (tHit tau) (clean0, tau)).1) = true ∧
      M.ansClean (basisBits (htIter M.phiIdx (tHit tau) (clean0, tau)).1) = f_x)
    (hfirst : ∀ tau j, j < tHit tau →
      M.atRootClean (basisBits (htIter M.phiIdx j (clean0, tau)).1) = false) :
    let circ := compileBennettProbe (kShift := 0) M (basisBits clean0) T_max hT
    isToffoliOnlyCircuit circ ∧
    hadamardCount circ = 0 ∧
    circ.length ≤ 2 * (T_max * stallStepGateBound s hBits c kStall) + 2 ^ s * (8 * s + 3) + 2 * s ∧
    RealizesCatalytic (k := 1) (a := htCleanWidth s hBits kStall 0) (c := c)
      (boolXorMat f_x) (evalCircuitMat circ) ∧
    ∀ (b0 : Bool) (psiCR : Fin (2 ^ c) → Fin Rdim → DyadicQ),
      applyCircuitTensor circ (initCompiledEPR b0 psiCR) =
        initCompiledEPR (xor b0 f_x) psiCR :=
  compiled_rclp_evalCircuitMat_exact_le M clean0 T_max (Nat.le_of_lt hT) f_x tHit hTle hhit hfirst

/-- Direct alias `compiled_rclp_realizesCatalytic` extracting the `Syntax.RealizesCatalytic` contract. -/
theorem compiled_rclp_realizesCatalytic {s hBits c kStall : Nat}
    (M : ObliviousCatMachine s hBits c) (clean0 : Fin (2 ^ s))
    (T_max : Nat) (hT : T_max + 1 < 2 ^ kStall) (f_x : Bool)
    (tHit : Fin (2 ^ c) → Nat)
    (hTle : ∀ tau, tHit tau ≤ T_max)
    (hhit : ∀ tau,
      M.atRootClean (basisBits (htIter M.phiIdx (tHit tau) (clean0, tau)).1) = true ∧
      M.ansClean (basisBits (htIter M.phiIdx (tHit tau) (clean0, tau)).1) = f_x)
    (hfirst : ∀ tau j, j < tHit tau →
      M.atRootClean (basisBits (htIter M.phiIdx j (clean0, tau)).1) = false) :
    RealizesCatalytic (k := 1) (a := htCleanWidth s hBits kStall 0) (c := c)
      (boolXorMat f_x) (evalCircuitMat (compileBennettProbe (kShift := 0) M (basisBits clean0) T_max hT)) :=
  (compiled_rclp_evalCircuitMat_exact (Rdim := 1) M clean0 T_max hT f_x tHit hTle hhit hfirst).2.2.2.1

/-! #### Pauli-X Shift Conjugation (`compileXorShift`) & Symmetric Shift-Counter Circuit (`compileShiftCounterCircuit`) -/

/-- **Pauli-X Shift Conjugation (`compileXorShift`)**: applies `≤ c` `.pauliX` gates to `htCatReg`. -/
def compileXorShift {s hBits c kStall kShift : Nat} (r : Fin c → Bool) :
    CircuitCode (htTotalWires s hBits c kStall kShift) :=
  compileXorConst (htCatReg s hBits c kStall kShift) r

theorem compileXorShift_toffoliOnly {s hBits c kStall kShift : Nat} (r : Fin c → Bool) :
    isToffoliOnlyCircuit (compileXorShift (s := s) (hBits := hBits) (kStall := kStall) (kShift := kShift) r) :=
  compileXorConst_toffoliOnly _ r

theorem compileXorShift_length_le {s hBits c kStall kShift : Nat} (r : Fin c → Bool) :
    (compileXorShift (s := s) (hBits := hBits) (kStall := kStall) (kShift := kShift) r).length ≤ c :=
  compileXorConst_length_le _ r

/-- Single forward shifted-probe increment circuit `X(r) · S_x^{-T} · C-INC_{atRoot ∧ ans → shiftCnt} · S_x^T · X(r)`. -/
def compileShiftedProbeInc {s hBits c kStall kShift : Nat}
    (M : ObliviousCatMachine s hBits c) (clean0 : Fin s → Bool)
    (T_cut : Nat) (hT : T_cut + 1 < 2 ^ kStall)
    (M_cnt : Nat) (hM : M_cnt + 1 < 2 ^ kShift) (r : Fin c → Bool) :
    CircuitCode (htTotalWires s hBits c kStall kShift) :=
  let cfg := htCfgReg s hBits c kStall kShift
  let shift := htShiftReg s hBits c kStall kShift
  let en := htEnFlagWire s hBits c kStall kShift
  let lf := htLutFlagWire s hBits c kStall kShift
  let wf := htWrapFlagWire s hBits c kStall kShift
  let sc := htMcxScratch s hBits c kStall kShift
  let enReg : Fin 1 → Fin (htTotalWires s hBits c kStall kShift) := fun _ => en
  let xShift := compileXorShift (s := s) (hBits := hBits) (kStall := kStall) (kShift := kShift) r
  let prep := compileXorConst cfg clean0
  let walk := compileStallWalk (kShift := kShift) M T_cut hT
  let computeHit := compileLutXor cfg enReg lf sc (fun b _ => M.atRootClean b && M.ansClean b)
  xShift ++ prep ++ walk ++ computeHit ++
  compileControlledInc M_cnt hM en shift wf sc ++
  computeHit ++ walk.reverse ++ prep.reverse ++ xShift

theorem compileShiftedProbeInc_toffoliOnly {s hBits c kStall kShift : Nat}
    (M : ObliviousCatMachine s hBits c) (clean0 : Fin s → Bool)
    (T_cut : Nat) (hT : T_cut + 1 < 2 ^ kStall)
    (M_cnt : Nat) (hM : M_cnt + 1 < 2 ^ kShift) (r : Fin c → Bool) :
    isToffoliOnlyCircuit (compileShiftedProbeInc M clean0 T_cut hT M_cnt hM r) := by
  unfold compileShiftedProbeInc
  exact isToffoliOnlyCircuit_append
    (isToffoliOnlyCircuit_append
      (isToffoliOnlyCircuit_append
        (isToffoliOnlyCircuit_append
          (isToffoliOnlyCircuit_append
            (isToffoliOnlyCircuit_append
              (isToffoliOnlyCircuit_append
                (isToffoliOnlyCircuit_append (compileXorShift_toffoliOnly r) (compileXorConst_toffoliOnly _ _))
                (compileStallWalk_toffoliOnly M T_cut hT))
              (compileLutXor_toffoliOnly _ _ _ _ _))
            (compileControlledInc_toffoliOnly M_cnt hM _ _ _ _))
          (compileLutXor_toffoliOnly _ _ _ _ _))
        (isToffoliOnlyCircuit_reverse (compileStallWalk_toffoliOnly M T_cut hT)))
      (isToffoliOnlyCircuit_reverse (compileXorConst_toffoliOnly _ _)))
    (compileXorShift_toffoliOnly r)

/-- Closed-form polynomial gate-count bound for one shifted-probe increment. -/
def shiftedProbeGateBound (s hBits c kStall kShift T_cut : Nat) : Nat :=
  2 * (T_cut * stallStepGateBound s hBits c kStall) +
  2 * (2 ^ s * (8 * s + 3)) + 2 * c + 2 * s + 4 * kShift * kShift + 14 * kShift + 10

theorem compileShiftedProbeInc_length_le {s hBits c kStall kShift : Nat}
    (M : ObliviousCatMachine s hBits c) (clean0 : Fin s → Bool)
    (T_cut : Nat) (hT : T_cut + 1 < 2 ^ kStall)
    (M_cnt : Nat) (hM : M_cnt + 1 < 2 ^ kShift) (r : Fin c → Bool) :
    (compileShiftedProbeInc M clean0 T_cut hT M_cnt hM r).length ≤
      shiftedProbeGateBound s hBits c kStall kShift T_cut := by
  unfold compileShiftedProbeInc shiftedProbeGateBound
  simp only [List.length_append, List.length_reverse]
  have hx := compileXorShift_length_le (s := s) (hBits := hBits) (kStall := kStall) (kShift := kShift) r
  have hp := compileXorConst_length_le (htCfgReg s hBits c kStall kShift) clean0
  have hw := compileStallWalk_length_le (kShift := kShift) M T_cut hT
  have hl := compileLutXor_length_le (htCfgReg s hBits c kStall kShift)
    (fun _ : Fin 1 => htEnFlagWire s hBits c kStall kShift)
    (htLutFlagWire s hBits c kStall kShift) (htMcxScratch s hBits c kStall kShift)
    (fun b _ => M.atRootClean b && M.ansClean b)
  have hi := compileControlledInc_length_le M_cnt hM
    (htEnFlagWire s hBits c kStall kShift) (htShiftReg s hBits c kStall kShift)
    (htWrapFlagWire s hBits c kStall kShift) (htMcxScratch s hBits c kStall kShift)
  have hc1 : 8 * s + 1 + 2 = 8 * s + 3 := by omega
  rw [hc1] at hl; omega

theorem compileShiftedProbeInc_exact_action {s hBits c kStall kShift : Nat}
    (M : ObliviousCatMachine s hBits c) (clean0 : Fin s → Bool)
    (T_cut : Nat) (hT : T_cut + 1 < 2 ^ kStall)
    (M_cnt : Nat) (hM : M_cnt + 1 < 2 ^ kShift) (r : Fin (2 ^ c))
    (out : Bool) (cnt : Fin (M_cnt + 1)) (tau : Fin (2 ^ c)) :
    let dMid := (htIter (stallStep M.phiBits M.atRootBits T_cut) T_cut
      ((clean0, basisBits (htFinXor tau r)), ⟨0, Nat.zero_lt_succ T_cut⟩)).1
    let cnt' : Fin (M_cnt + 1) := if M.atRootBits dMid && M.ansBits dMid then modInc cnt else cnt
    toffoliCircuitAction (compileShiftedProbeInc M clean0 T_cut hT M_cnt hM (basisBits r))
      (encodeHTState s hBits c kStall kShift out (fun _ => false) (zeroBasis kStall)
        ⟨cnt.val, by have := cnt.isLt; omega⟩ (basisBits tau)) =
    encodeHTState s hBits c kStall kShift out (fun _ => false) (zeroBasis kStall)
      ⟨cnt'.val, by have := cnt'.isLt; omega⟩ (basisBits tau) := by
  have hCfgInj := htCfgReg_inj s hBits c kStall kShift
  have hCatInj := htCatReg_inj s hBits c kStall kShift
  let en := htEnFlagWire s hBits c kStall kShift
  let lf := htLutFlagWire s hBits c kStall kShift
  let wf := htWrapFlagWire s hBits c kStall kShift
  let sc := htMcxScratch s hBits c kStall kShift
  let enReg : Fin 1 → Fin (htTotalWires s hBits c kStall kShift) := fun _ => en
  have hEnInj : Function.Injective enReg := fun a b _ => Fin.ext (by omega)
  have hDisjCfgEn : ∀ i : Fin s, ∀ j : Fin 1, enReg j ≠ htCfgReg s hBits c kStall kShift i := fun i _ h => by
    have := congrArg Fin.val h; simp [enReg, en, htEnFlagWire, htCfgReg, sliceFin] at this; omega
  have hDisjLfEn : ∀ j : Fin 1, lf ≠ enReg j := fun _ h => by
    have := congrArg Fin.val h; simp [enReg, en, lf, htEnFlagWire, htLutFlagWire] at this
  have hDisjScEn : ∀ s0 ∈ sc, ∀ j : Fin 1, enReg j ≠ s0 := fun s0 hs0 _ h => by
    have hm := (mem_regWireList_sliceFin _ s0).mp hs0
    have := congrArg Fin.val h; simp [enReg, en, htEnFlagWire] at this; omega
  have hDisjShiftEn : ∀ i : Fin kShift, htShiftReg s hBits c kStall kShift i ≠ en := fun i h => by
    have := congrArg Fin.val h; simp [htShiftReg, en, htEnFlagWire, sliceFin] at this; omega
  dsimp only
  unfold compileShiftedProbeInc compileXorShift
  simp only [toffoliCircuitAction_append]
  -- 1. `X(r)`
  rw [compileXorConst_action (htCatReg s hBits c kStall kShift) (basisBits r) hCatInj
    (encodeHTState s hBits c kStall kShift out (fun _ => false) (zeroBasis kStall)
      ⟨cnt.val, by have := cnt.isLt; omega⟩ (basisBits tau)),
    xorRegBits_cat_encodeHTState, ← basisBits_htFinXor]
  -- 2. `prepClean0`
  rw [compileXorConst_action _ clean0 hCfgInj, xorRegBits_cfg_encodeHTState]
  have h0xor : (fun i : Fin s => xor false (clean0 i)) = clean0 := funext (fun i => Bool.false_bne _)
  rw [h0xor]
  -- 3. `walk`
  have hz_eq : zeroBasis kStall = ⟨(⟨0, Nat.zero_lt_succ T_cut⟩ : Fin (T_cut + 1)).val, by omega⟩ := rfl
  rw [hz_eq, compileStallWalk_exact_action M T_cut hT out ⟨cnt.val, by have := cnt.isLt; omega⟩
    clean0 ⟨0, Nat.zero_lt_succ T_cut⟩ (basisBits (htFinXor tau r))]
  let res := htIter (stallStep M.phiBits M.atRootBits T_cut) T_cut
    ((clean0, basisBits (htFinXor tau r)), ⟨0, Nat.zero_lt_succ T_cut⟩)
  let hitBit := M.atRootClean res.1.1 && M.ansClean res.1.1
  let cnt' : Fin (M_cnt + 1) := if hitBit then modInc cnt else cnt
  let xMid := encodeHTState s hBits c kStall kShift out res.1.1
    ⟨res.2.val, by have := res.2.isLt; omega⟩ ⟨cnt.val, by have := cnt.isLt; omega⟩ res.1.2
  have hxMidZ := encodeHTState_scratchZero s hBits c kStall kShift out res.1.1
    ⟨res.2.val, by have := res.2.isLt; omega⟩ ⟨cnt.val, by have := cnt.isLt; omega⟩ res.1.2
  -- 4. `computeHit`: `en ← hitBit`
  rw [compileLutXor_action _ enReg lf sc (fun b _ => M.atRootClean b && M.ansClean b) xMid
    (by rw [htMcxScratch_length]; omega) (htNodup_cfg_sc_lf _ _ _ _ _)
    hEnInj hDisjCfgEn hDisjLfEn hDisjScEn hxMidZ.2.2.2.2.1 hxMidZ.2.2.2.2.2]
  rw [encodeHTState_cfg]
  let x1 := xorRegBits enReg (fun _ => hitBit) xMid
  have hx1_en : x1 en = hitBit := by
    have h := xorRegBits_apply hEnInj (fun _ => hitBit) xMid 0
    dsimp only [enReg, xMid] at h
    rw [encodeHTState_enFlag, Bool.false_xor] at h
    exact h
  have hx1_shift : readRegBits (htShiftReg s hBits c kStall kShift) x1 =
      basisBits ⟨cnt.val, by have := cnt.isLt; omega⟩ := by
    rw [readRegBits_xorRegBits_disjoint (fun i _ => (hDisjShiftEn i).symm)]
    exact encodeHTState_shift _ _ _ _ _ _ _ _ _ _
  have hx1_wf : x1 wf = false := by
    dsimp only [x1]
    rw [xorRegBits_outside _ _ (fun _ h => by have := congrArg Fin.val h; simp [enReg, en, wf, htEnFlagWire, htWrapFlagWire] at this)]
    exact encodeHTState_wrapFlag _ _ _ _ _ _ _ _ _ _
  have hx1_sc : ∀ s0 ∈ sc, x1 s0 = false := fun s0 hs0 => by
    dsimp only [x1]
    rw [xorRegBits_outside _ _ (fun j => hDisjScEn s0 hs0 j)]
    exact hxMidZ.2.2.2.2.2 s0 hs0
  -- 5. `compileControlledInc` on `shiftCnt`
  rw [compileControlledInc_action M_cnt hM en (htShiftReg s hBits c kStall kShift) wf sc x1 cnt hx1_shift
    (by rw [htMcxScratch_length]; omega) (htNodup_en_shift_sc_wf _ _ _ _ _) hx1_wf hx1_sc, hx1_en]
  let xMid2 := encodeHTState s hBits c kStall kShift out res.1.1
    ⟨res.2.val, by have := res.2.isLt; omega⟩ ⟨cnt'.val, by have := cnt'.isLt; omega⟩ res.1.2
  have hx2_eq :
      (if hitBit then
         setRegBits (htShiftReg s hBits c kStall kShift)
           (basisBits ⟨(modInc cnt).val, by have := (modInc cnt).isLt; omega⟩) x1
       else x1) = xorRegBits enReg (fun _ => hitBit) xMid2 := by
    by_cases hb : hitBit = true
    · simp only [hb, ↓reduceIte, cnt', xMid2]
      funext w
      by_cases hwe : w = en
      · subst hwe
        rw [setRegBits_outside _ _ hDisjShiftEn, hx1_en]
        have h := xorRegBits_apply hEnInj (fun _ => true)
          (encodeHTState s hBits c kStall kShift out res.1.1 ⟨res.2.val, by have := res.2.isLt; omega⟩
            ⟨(modInc cnt).val, by have := (modInc cnt).isLt; omega⟩ res.1.2) 0
        dsimp only [enReg] at h
        rw [encodeHTState_enFlag] at h
        exact hb.trans h.symm
      · have hneE : ∀ j : Fin 1, enReg j ≠ w := fun _ h => hwe h.symm
        rw [xorRegBits_outside _ _ hneE]; dsimp only [x1]
        rw [← setRegBits_shift_encodeHTState s hBits c kStall kShift out res.1.1
          ⟨res.2.val, by have := res.2.isLt; omega⟩ ⟨cnt.val, by have := cnt.isLt; omega⟩
          ⟨(modInc cnt).val, by have := (modInc cnt).isLt; omega⟩ res.1.2]
        by_cases hsh : ∃ i : Fin kShift, htShiftReg s hBits c kStall kShift i = w
        · obtain ⟨i, rfl⟩ := hsh
          have hShInj := htShiftReg_inj s hBits c kStall kShift
          rw [setRegBits_apply hShInj, setRegBits_apply hShInj]
        · have hneSh : ∀ i, htShiftReg s hBits c kStall kShift i ≠ w := fun i h => hsh ⟨i, h⟩
          rw [setRegBits_outside _ _ hneSh, setRegBits_outside _ _ hneSh, xorRegBits_outside _ _ hneE]
    · have hbf : hitBit = false := Bool.eq_false_iff.mpr hb
      simp [cnt', hbf, xMid2, x1, xMid]
  rw [hx2_eq]
  -- 6. Uncompute `en ← 0`
  have hxMid2Z := encodeHTState_scratchZero s hBits c kStall kShift out res.1.1
    ⟨res.2.val, by have := res.2.isLt; omega⟩ ⟨cnt'.val, by have := cnt'.isLt; omega⟩ res.1.2
  have hx2_lf : xorRegBits enReg (fun _ => hitBit) xMid2 lf = false := by
    rw [xorRegBits_outside _ _ (fun j => (hDisjLfEn j).symm)]
    exact hxMid2Z.2.2.2.2.1
  have hx2_sc : ∀ s0 ∈ sc, xorRegBits enReg (fun _ => hitBit) xMid2 s0 = false := fun s0 hs0 => by
    rw [xorRegBits_outside _ _ (fun j => hDisjScEn s0 hs0 j)]
    exact hxMid2Z.2.2.2.2.2 s0 hs0
  rw [compileLutXor_action _ enReg lf sc (fun b _ => M.atRootClean b && M.ansClean b) _
    (by rw [htMcxScratch_length]; omega) (htNodup_cfg_sc_lf _ _ _ _ _)
    hEnInj hDisjCfgEn hDisjLfEn hDisjScEn hx2_lf hx2_sc]
  rw [readRegBits_xorRegBits_disjoint hDisjCfgEn, encodeHTState_cfg, xorRegBits_involutive]
  -- 7. `walk.reverse`
  rw [compileStallWalk_reverse_exact_action M T_cut hT out ⟨cnt'.val, by have := cnt'.isLt; omega⟩
    res.1.1 res.2 res.1.2]
  have hback : htIter (stallStepInv M.phiInvBits M.atRootBits T_cut) T_cut res =
      ((clean0, basisBits (htFinXor tau r)), ⟨0, Nat.zero_lt_succ T_cut⟩) :=
    htIter_left_inv _ _ (stallStep_left_inv M.phiBits M.phiInvBits M.phiBits_left_inv M.atRootBits T_cut) T_cut _
  have hb1 : (htIter (stallStepInv M.phiInvBits M.atRootBits T_cut) T_cut res).1.1 = clean0 :=
    congrArg (fun p => p.1.1) hback
  have hb2 : (htIter (stallStepInv M.phiInvBits M.atRootBits T_cut) T_cut res).1.2 = basisBits (htFinXor tau r) :=
    congrArg (fun p => p.1.2) hback
  have hbc : (⟨(htIter (stallStepInv M.phiInvBits M.atRootBits T_cut) T_cut res).2.val, by omega⟩ : Fin (2 ^ kStall)) =
      zeroBasis kStall := Fin.ext (congrArg (fun p => p.2.val) hback)
  rw [hb1, hb2, hbc]
  -- 8. `prepClean0.reverse`
  have hprep_rev := toffoliCircuitAction_reverse_of_clean_bijection
    (compileXorConst (htCfgReg s hBits c kStall kShift) clean0)
    (fun cfg => encodeHTState s hBits c kStall kShift out cfg (zeroBasis kStall)
      ⟨cnt'.val, by have := cnt'.isLt; omega⟩ (basisBits (htFinXor tau r)))
    (fun cfg i => xor (cfg i) (clean0 i)) (fun cfg i => xor (cfg i) (clean0 i))
    (fun cfg => funext (fun i => by cases cfg i <;> cases clean0 i <;> rfl))
    (fun cfg => by rw [compileXorConst_action _ clean0 hCfgInj, xorRegBits_cfg_encodeHTState])
    clean0
  rw [hprep_rev]
  have hself : (fun i : Fin s => xor (clean0 i) (clean0 i)) = fun _ => false :=
    funext (fun i => by cases clean0 i <;> rfl)
  rw [hself]
  -- 9. `X(r)` restores `tau`.
  rw [compileXorConst_action _ (basisBits r) hCatInj, xorRegBits_cat_encodeHTState,
    ← basisBits_htFinXor, htFinXor_involutive]
  rfl

/-- Forward shift sweep `W_fwd` iterating `compileShiftedProbeInc` over all shifts `r ∈ rs`. -/
def compileShiftSweepFwd {s hBits c kStall kShift : Nat}
    (M : ObliviousCatMachine s hBits c) (clean0 : Fin s → Bool)
    (T_cut : Nat) (hT : T_cut + 1 < 2 ^ kStall)
    (M_cnt : Nat) (hM : M_cnt + 1 < 2 ^ kShift) (rs : List (Fin (2 ^ c))) :
    CircuitCode (htTotalWires s hBits c kStall kShift) :=
  rs.flatMap (fun r => compileShiftedProbeInc M clean0 T_cut hT M_cnt hM (basisBits r))

/-- Non-zero counter readout flipping `outWire` iff `shiftCnt ≠ 0` in `≤ 4 * kShift + 2` gates. -/
def compileReadoutNonZeroCnt (s hBits c kStall kShift : Nat) :
    CircuitCode (htTotalWires s hBits c kStall kShift) :=
  [GateCode.pauliX (htOutWire s hBits c kStall kShift)] ++
  mcxCleanWires (regMatchPattern (htShiftReg s hBits c kStall kShift) (fun _ => false))
    (htMcxScratch s hBits c kStall kShift) (htOutWire s hBits c kStall kShift)

/-- **Full Compiled Symmetric Shift-Counter Circuit (`compileShiftCounterCircuit`)**:
    `W_sym := W_fwd ++ CNOT_{[cnt ≠ 0] → out} ++ W_fwd†`
    compiled 100% down to `{pauliX, cnot, toffoli}` `Syntax.CircuitCode`. -/
def compileShiftCounterCircuit {s hBits c kStall kShift : Nat}
    (M : ObliviousCatMachine s hBits c) (clean0 : Fin s → Bool)
    (T_cut : Nat) (hT : T_cut + 1 < 2 ^ kStall)
    (M_cnt : Nat) (hM : M_cnt + 1 < 2 ^ kShift) (rs : List (Fin (2 ^ c))) :
    CircuitCode (htTotalWires s hBits c kStall kShift) :=
  let fwd := compileShiftSweepFwd M clean0 T_cut hT M_cnt hM rs
  fwd ++ compileReadoutNonZeroCnt s hBits c kStall kShift ++ fwd.reverse

/-- **Deliverable 3(1) (`compileShiftCounterCircuit_toffoliOnly`)**:
    100% `{pauliX, cnot, toffoli}` (`0` Hadamard gates). -/
theorem compileShiftCounterCircuit_toffoliOnly {s hBits c kStall kShift : Nat}
    (M : ObliviousCatMachine s hBits c) (clean0 : Fin s → Bool)
    (T_cut : Nat) (hT : T_cut + 1 < 2 ^ kStall)
    (M_cnt : Nat) (hM : M_cnt + 1 < 2 ^ kShift) (rs : List (Fin (2 ^ c))) :
    isToffoliOnlyCircuit (compileShiftCounterCircuit M clean0 T_cut hT M_cnt hM rs) := by
  have hfwd : isToffoliOnlyCircuit (compileShiftSweepFwd M clean0 T_cut hT M_cnt hM rs) :=
    isToffoliOnlyCircuit_flatMap (fun r _ => compileShiftedProbeInc_toffoliOnly M clean0 T_cut hT M_cnt hM (basisBits r))
  have hro : isToffoliOnlyCircuit (compileReadoutNonZeroCnt s hBits c kStall kShift) :=
    isToffoliOnlyCircuit_append (isToffoliOnlyCircuit_cons rfl isToffoliOnlyCircuit_nil)
      (mcxCleanWires_toffoliOnly _ _ _)
  exact isToffoliOnlyCircuit_append (isToffoliOnlyCircuit_append hfwd hro)
    (isToffoliOnlyCircuit_reverse hfwd)

/-- **Deliverable 3(2) (`compileShiftCounterCircuit_length_le`)**:
    Explicit closed-form polynomial gate-count bound
    `≤ 2 * rs.length * shiftedProbeGateBound(s, hBits, c, kStall, kShift, T_cut) + (4 * kShift + 2)`
    (which is `O(M * T_cut * (S * s + c * hBits + kStall^2) + M * kShift^2)`). -/
theorem compileShiftCounterCircuit_length_le {s hBits c kStall kShift : Nat}
    (M : ObliviousCatMachine s hBits c) (clean0 : Fin s → Bool)
    (T_cut : Nat) (hT : T_cut + 1 < 2 ^ kStall)
    (M_cnt : Nat) (hM : M_cnt + 1 < 2 ^ kShift) (rs : List (Fin (2 ^ c))) :
    (compileShiftCounterCircuit M clean0 T_cut hT M_cnt hM rs).length ≤
      2 * (rs.length * shiftedProbeGateBound s hBits c kStall kShift T_cut) + 4 * kShift + 2 := by
  unfold compileShiftCounterCircuit compileShiftSweepFwd compileReadoutNonZeroCnt
  simp only [List.length_append, List.length_reverse, List.length_singleton]
  have hfwd := flatMap_length_le rs
    (fun r => compileShiftedProbeInc M clean0 T_cut hT M_cnt hM (basisBits r))
    (shiftedProbeGateBound s hBits c kStall kShift T_cut)
    (fun r _ => compileShiftedProbeInc_length_le M clean0 T_cut hT M_cnt hM (basisBits r))
  have hro := mcxCleanWires_length_le_4k1
    (regMatchPattern (htShiftReg s hBits c kStall kShift) (fun _ => false))
    (htMcxScratch s hBits c kStall kShift) (htOutWire s hBits c kStall kShift)
  rw [regMatchPattern_length] at hro
  omega

/-- Exact correspondence between `compileShiftSweepFwd` and `HeavyTailQCL.shiftSweepFwd`. -/
private theorem compileShiftSweepFwd_exact_action {s hBits c kStall kShift : Nat}
    (M : ObliviousCatMachine s hBits c) (clean0 : Fin (2 ^ s))
    (T_cut : Nat) (hT : T_cut + 1 < 2 ^ kStall)
    (M_cnt : Nat) (hM : M_cnt + 1 < 2 ^ kShift)
    (out : Bool) (tau : Fin (2 ^ c)) :
    ∀ (rs : List (Fin (2 ^ c))) (cnt : Fin (M_cnt + 1)),
      let cntOut := (shiftSweepFwd (T_cut := T_cut) (M := M_cnt) M.phiIdx M.phiInvIdx
        (fun p => M.atRootClean (basisBits p.1)) (fun p => M.ansClean (basisBits p.1))
        rs (cnt, ((clean0, tau), ⟨0, Nat.zero_lt_succ T_cut⟩))).1
      toffoliCircuitAction (compileShiftSweepFwd M (basisBits clean0) T_cut hT M_cnt hM rs)
        (encodeHTState s hBits c kStall kShift out (fun _ => false) (zeroBasis kStall)
          ⟨cnt.val, by have := cnt.isLt; omega⟩ (basisBits tau)) =
      encodeHTState s hBits c kStall kShift out (fun _ => false) (zeroBasis kStall)
        ⟨cntOut.val, by have := cntOut.isLt; omega⟩ (basisBits tau)
  | [], cnt => by simp [compileShiftSweepFwd, shiftSweepFwd, toffoliCircuitAction]
  | r :: rs, cnt => by
      dsimp only
      unfold compileShiftSweepFwd
      rw [List.flatMap_cons, toffoliCircuitAction_append]
      rw [compileShiftedProbeInc_exact_action M (basisBits clean0) T_cut hT M_cnt hM r out cnt tau]
      -- Show the `stallStep` walk on bit-vectors agrees with `HeavyTailQCL.stallStep` on `Fin (2^s) × Fin (2^c)`.
      have hstep_comm : ∀ (p : (Fin (2 ^ s) × Fin (2 ^ c)) × Fin (T_cut + 1)),
          let r1 := stallStep M.phiIdx (fun q => M.atRootClean (basisBits q.1)) T_cut p
          stallStep M.phiBits M.atRootBits T_cut ((basisBits p.1.1, basisBits p.1.2), p.2) =
            ((basisBits r1.1.1, basisBits r1.1.2), r1.2) := by
        intro ⟨⟨u, v⟩, c0⟩
        unfold stallStep ObliviousCatMachine.atRootBits
        dsimp only
        by_cases hr : M.atRootClean (basisBits u) = true
        · simp only [hr, ↓reduceIte]
          by_cases hlt : c0.val < T_cut
          · simp [hlt]
          · simp [hlt, ObliviousCatMachine.phiIdx, basisBits_basisIndex]
        · have hrf : M.atRootClean (basisBits u) = false := Bool.eq_false_iff.mpr hr
          simp only [hrf, Bool.false_eq_true, ↓reduceIte]
          by_cases hc0 : c0.val = 0
          · simp [hc0, ObliviousCatMachine.phiIdx, basisBits_basisIndex]
          · simp [hc0]
      have hwalk_comm : ∀ (t : Nat) (st : (Fin (2 ^ s) × Fin (2 ^ c)) × Fin (T_cut + 1)),
          let r1 := htIter (stallStep M.phiIdx (fun p => M.atRootClean (basisBits p.1)) T_cut) t st
          htIter (stallStep M.phiBits M.atRootBits T_cut) t ((basisBits st.1.1, basisBits st.1.2), st.2) =
            ((basisBits r1.1.1, basisBits r1.1.2), r1.2) := by
        intro t; induction t with
        | zero => intro _; rfl
        | succ t ih =>
            intro st
            dsimp only
            rw [htIter_succ, htIter_succ, ih st]
            exact hstep_comm _
      have hstep_eq :
          (let dMid := (htIter (stallStep M.phiBits M.atRootBits T_cut) T_cut
             ((basisBits clean0, basisBits (htFinXor tau r)), ⟨0, Nat.zero_lt_succ T_cut⟩)).1
           if M.atRootBits dMid && M.ansBits dMid then modInc cnt else cnt) =
          (shiftedProbeInc (T_cut := T_cut) (M := M_cnt) M.phiIdx M.phiInvIdx
            (fun p => M.atRootClean (basisBits p.1)) (fun p => M.ansClean (basisBits p.1))
            r (cnt, ((clean0, tau), ⟨0, Nat.zero_lt_succ T_cut⟩))).1 := by
        rw [shiftedProbeInc_diagonal M.phiIdx M.phiInvIdx M.phiIdx_left_inv]
        dsimp only [shiftCatState]
        rw [hwalk_comm T_cut ((clean0, htFinXor tau r), ⟨0, Nat.zero_lt_succ T_cut⟩)]
        rfl
      have hstate_eq :
          shiftedProbeInc (T_cut := T_cut) (M := M_cnt) M.phiIdx M.phiInvIdx
            (fun p => M.atRootClean (basisBits p.1)) (fun p => M.ansClean (basisBits p.1))
            r (cnt, ((clean0, tau), ⟨0, Nat.zero_lt_succ T_cut⟩)) =
          ((shiftedProbeInc (T_cut := T_cut) (M := M_cnt) M.phiIdx M.phiInvIdx
            (fun p => M.atRootClean (basisBits p.1)) (fun p => M.ansClean (basisBits p.1))
            r (cnt, ((clean0, tau), ⟨0, Nat.zero_lt_succ T_cut⟩))).1,
           ((clean0, tau), ⟨0, Nat.zero_lt_succ T_cut⟩)) := by
        rw [shiftedProbeInc_diagonal M.phiIdx M.phiInvIdx M.phiIdx_left_inv]
      simp only [hstep_eq]
      have ih := compileShiftSweepFwd_exact_action M clean0 T_cut hT M_cnt hM out tau rs
        (shiftedProbeInc (T_cut := T_cut) (M := M_cnt) M.phiIdx M.phiInvIdx
          (fun p => M.atRootClean (basisBits p.1)) (fun p => M.ansClean (basisBits p.1))
          r (cnt, ((clean0, tau), ⟨0, Nat.zero_lt_succ T_cut⟩))).1
      dsimp only at ih
      unfold compileShiftSweepFwd at ih
      rw [ih]
      have hcnt_eq :
          (⟨(shiftSweepFwd (T_cut := T_cut) (M := M_cnt) M.phiIdx M.phiInvIdx
              (fun p => M.atRootClean (basisBits p.1)) (fun p => M.ansClean (basisBits p.1)) rs
              ((shiftedProbeInc (T_cut := T_cut) (M := M_cnt) M.phiIdx M.phiInvIdx
                (fun p => M.atRootClean (basisBits p.1)) (fun p => M.ansClean (basisBits p.1))
                r (cnt, ((clean0, tau), ⟨0, Nat.zero_lt_succ T_cut⟩))).1,
               ((clean0, tau), ⟨0, Nat.zero_lt_succ T_cut⟩))).1.val, by omega⟩ : Fin (2 ^ kShift)) =
          ⟨(shiftSweepFwd (T_cut := T_cut) (M := M_cnt) M.phiIdx M.phiInvIdx
              (fun p => M.atRootClean (basisBits p.1)) (fun p => M.ansClean (basisBits p.1))
              (r :: rs) (cnt, ((clean0, tau), ⟨0, Nat.zero_lt_succ T_cut⟩))).1.val, by omega⟩ := by
        apply Fin.ext
        simp only [shiftSweepFwd]
        rw [← hstate_eq]
      rw [hcnt_eq]

/-- **Core Shift-Counter `Syntax.RealizesCatalytic` Theorem (`compiled_shiftCounter_realizesCatalytic`)**:
    Whenever `rs : List (Fin (2^c))` of length `≤ M_cnt` hits the good set (`inBad (τ ⊕ r) = false`)
    for every catalyst `τ ∈ Fin (2^c)`, the compiled `{X, CNOT, Toffoli}` circuit
    `compileShiftCounterCircuit` satisfies `Syntax.RealizesCatalytic (boolXorMat f_x)` AND acts
    on every entangled `|Ψ⟩_{CR}` with exact `0` error. -/
theorem compiled_shiftCounter_realizesCatalytic {s hBits c kStall kShift Rdim : Nat}
    (M : ObliviousCatMachine s hBits c) (clean0 : Fin (2 ^ s))
    (T_cut : Nat) (hT : T_cut + 1 < 2 ^ kStall)
    (M_cnt : Nat) (hM : M_cnt + 1 < 2 ^ kShift)
    (f_x : Bool) (inBad : Fin (2 ^ c) → Bool)
    (hfast : ∀ tau, inBad tau = false →
      ∃ t0, t0 ≤ T_cut ∧
        M.atRootClean (basisBits (htIter M.phiIdx t0 (clean0, tau)).1) = true ∧
        M.ansClean (basisBits (htIter M.phiIdx t0 (clean0, tau)).1) = f_x ∧
        ∀ j, j < t0 → M.atRootClean (basisBits (htIter M.phiIdx j (clean0, tau)).1) = false)
    (hslow : ∀ tau, inBad tau = true →
      ∀ t, t ≤ T_cut → M.atRootClean (basisBits (htIter M.phiIdx t (clean0, tau)).1) = false)
    (rs : List (Fin (2 ^ c))) (hlen : rs.length ≤ M_cnt)
    (hhit : ∀ tau : Fin (2 ^ c), ∃ r ∈ rs, inBad (htFinXor tau r) = false) :
    let circ := compileShiftCounterCircuit M (basisBits clean0) T_cut hT M_cnt hM rs
    isToffoliOnlyCircuit circ ∧
    hadamardCount circ = 0 ∧
    circ.length ≤ 2 * (rs.length * shiftedProbeGateBound s hBits c kStall kShift T_cut) + 4 * kShift + 2 ∧
    RealizesCatalytic (k := 1) (a := htCleanWidth s hBits kStall kShift) (c := c)
      (boolXorMat f_x) (evalCircuitMat circ) ∧
    ∀ (b0 : Bool) (psiCR : Fin (2 ^ c) → Fin Rdim → DyadicQ),
      applyCircuitTensor circ (initCompiledEPR b0 psiCR) =
        initCompiledEPR (xor b0 f_x) psiCR := by
  intro circ
  have htof := compileShiftCounterCircuit_toffoliOnly M (basisBits clean0) T_cut hT M_cnt hM rs
  have hndRo : ((regMatchPattern (htShiftReg s hBits c kStall kShift) (fun _ => false)).map Prod.fst ++
      htMcxScratch s hBits c kStall kShift ++ [htOutWire s hBits c kStall kShift]).Nodup := by
    rw [regMatchPattern_fst]
    have hndSh := regWireList_nodup_of_inj (sliceFin_inj (N := htTotalWires s hBits c kStall kShift)
      (base := 1 + s + kStall) (len := kShift) (by unfold htTotalWires htCleanWidth; omega))
    have hndSc := regWireList_nodup_of_inj (sliceFin_inj (N := htTotalWires s hBits c kStall kShift)
      (base := 1 + s + kStall + kShift + 3 + s + hBits + 4) (len := s + hBits + kStall + kShift + 4)
      (by unfold htTotalWires htCleanWidth; omega))
    rw [List.nodup_append]
    refine ⟨List.nodup_append.mpr ⟨hndSh, hndSc, fun a ha b hb heq => by
        have := (mem_regWireList_sliceFin _ a).mp ha
        have := (mem_regWireList_sliceFin _ b).mp hb; subst heq; omega⟩,
      nodup_single _, fun a ha b hb heq => by
        simp only [List.mem_singleton] at hb; subst hb; subst heq
        have houtv : (htOutWire s hBits c kStall kShift).val = 0 := rfl
        rcases List.mem_append.mp ha with h1 | h2
        · have := (mem_regWireList_sliceFin _ _).mp h1; omega
        · have := (mem_regWireList_sliceFin _ _).mp h2; omega⟩
  have hreal : RealizesCatalytic (k := 1) (a := htCleanWidth s hBits kStall kShift) (c := c)
      (boolXorMat f_x) (evalCircuitMat circ) := by
    apply realizesCatalytic_of_encodeHTState circ htof f_x
    intro b tau
    dsimp only [circ]
    unfold compileShiftCounterCircuit
    simp only [toffoliCircuitAction_append]
    -- 1. Forward shift sweep `W_fwd`
    have hz_sh : zeroBasis kShift = ⟨(⟨0, Nat.zero_lt_succ M_cnt⟩ : Fin (M_cnt + 1)).val, by omega⟩ := rfl
    rw [hz_sh, compileShiftSweepFwd_exact_action M clean0 T_cut hT M_cnt hM b tau rs ⟨0, Nat.zero_lt_succ M_cnt⟩]
    let cntOut := (shiftSweepFwd (T_cut := T_cut) (M := M_cnt) M.phiIdx M.phiInvIdx
      (fun p => M.atRootClean (basisBits p.1)) (fun p => M.ansClean (basisBits p.1))
      rs (⟨0, Nat.zero_lt_succ M_cnt⟩, ((clean0, tau), ⟨0, Nat.zero_lt_succ T_cut⟩))).1
    have hcnt_eval : cntOut.val = (if f_x then countGoodShifts inBad tau rs else 0) % (M_cnt + 1) := by
      dsimp only [cntOut]
      rw [shiftSweepFwd_eval_clean M.phiIdx M.phiInvIdx M.phiIdx_left_inv
        (fun p => M.atRootClean (basisBits p.1)) (fun p => M.ansClean (basisBits p.1))
        clean0 f_x inBad hfast hslow rs ⟨0, Nat.zero_lt_succ M_cnt⟩ tau]
      simp
    have hcnt_nz : decide (cntOut.val ≠ 0) = f_x := by
      rw [hcnt_eval]
      cases f_x with
      | false => simp
      | true =>
          have hpos := countGoodShifts_pos_of_exists inBad tau (hhit tau)
          have hle := Nat.le_trans (countGoodShifts_le_length inBad tau rs) hlen
          have hlt : countGoodShifts inBad tau rs < M_cnt + 1 := Nat.lt_succ_of_le hle
          simp only [↓reduceIte, Nat.mod_eq_of_lt hlt]
          exact decide_eq_true (Nat.ne_of_gt hpos)
    -- 2. Non-zero counter readout flipping `outWire` iff `cntOut ≠ 0` (= `f_x`).
    unfold compileReadoutNonZeroCnt
    simp only [toffoliCircuitAction_append, toffoliCircuitAction, toffoliGateAction]
    have htog_out : ∀ o, toggleWireBit
        (encodeHTState s hBits c kStall kShift o (fun _ => false) (zeroBasis kStall)
          ⟨cntOut.val, by have := cntOut.isLt; omega⟩ (basisBits tau))
        (htOutWire s hBits c kStall kShift) =
        encodeHTState s hBits c kStall kShift (!o) (fun _ => false) (zeroBasis kStall)
          ⟨cntOut.val, by have := cntOut.isLt; omega⟩ (basisBits tau) := fun o => by
      funext w; unfold toggleWireBit encodeHTState htOutWire
      by_cases h0 : w.val = 0
      · have hw : w = ⟨0, by unfold htTotalWires htCleanWidth; omega⟩ := Fin.ext h0
        simp [hw]
      · have hne : w ≠ ⟨0, by unfold htTotalWires htCleanWidth; omega⟩ := fun h => h0 (congrArg Fin.val h)
        simp [hne, h0]
    rw [htog_out b]
    have hroZ := encodeHTState_scratchZero s hBits c kStall kShift (!b) (fun _ => false)
      (zeroBasis kStall) ⟨cntOut.val, by have := cntOut.isLt; omega⟩ (basisBits tau)
    rw [mcxCleanWires_action_on_zero_scratch _ _ _ _
      (by rw [regMatchPattern_length, htMcxScratch_length]; omega) hndRo hroZ.2.2.2.2.2,
      ctrlsMatchWires_regMatchPattern, encodeHTState_shift]
    have hzero_iff : (basisBits (⟨cntOut.val, by have := cntOut.isLt; omega⟩ : Fin (2 ^ kShift)) = fun _ => false) ↔
        cntOut.val = 0 := by
      constructor
      · intro h; have hbi := congrArg basisIndex h; rw [basisIndex_basisBits] at hbi
        have hz : basisIndex (fun _ : Fin kShift => false) = zeroBasis kShift := by
          rw [← basisBits_zeroBasis, basisIndex_basisBits]
        rw [hz] at hbi; exact congrArg Fin.val hbi
      · intro h; rw [show (⟨cntOut.val, by have := cntOut.isLt; omega⟩ : Fin (2 ^ kShift)) = zeroBasis kShift from Fin.ext h,
          basisBits_zeroBasis]
    have hro_eq :
        (if decide (basisBits (⟨cntOut.val, by have := cntOut.isLt; omega⟩ : Fin (2 ^ kShift)) = fun _ => false) then
           toggleWireBit (encodeHTState s hBits c kStall kShift (!b) (fun _ => false) (zeroBasis kStall)
             ⟨cntOut.val, by have := cntOut.isLt; omega⟩ (basisBits tau)) (htOutWire s hBits c kStall kShift)
         else encodeHTState s hBits c kStall kShift (!b) (fun _ => false) (zeroBasis kStall)
           ⟨cntOut.val, by have := cntOut.isLt; omega⟩ (basisBits tau)) =
        encodeHTState s hBits c kStall kShift (xor b f_x) (fun _ => false) (zeroBasis kStall)
          ⟨cntOut.val, by have := cntOut.isLt; omega⟩ (basisBits tau) := by
      by_cases hc0 : cntOut.val = 0
      · have hfx : f_x = false := by rw [← hcnt_nz]; simp [hc0]
        rw [decide_eq_true (hzero_iff.mpr hc0), htog_out (!b)]; simp [hfx]
      · have hfx : f_x = true := by rw [← hcnt_nz]; simp [hc0]
        rw [decide_eq_false (fun h => hc0 (hzero_iff.mp h))]; simp [hfx]
    rw [hro_eq]
    -- 3. Reverse shift sweep `W_fwd†` uncomputes `cntOut` back to `0`.
    have hfwd_rev := toffoliCircuitAction_reverse_of_clean_bijection
      (compileShiftSweepFwd M (basisBits clean0) T_cut hT M_cnt hM rs)
      (fun cnt : Fin (M_cnt + 1) =>
        encodeHTState s hBits c kStall kShift (xor b f_x) (fun _ => false) (zeroBasis kStall)
          ⟨cnt.val, by have := cnt.isLt; omega⟩ (basisBits tau))
      (fun cnt => (shiftSweepFwd (T_cut := T_cut) (M := M_cnt) M.phiIdx M.phiInvIdx
        (fun p => M.atRootClean (basisBits p.1)) (fun p => M.ansClean (basisBits p.1))
        rs (cnt, ((clean0, tau), ⟨0, Nat.zero_lt_succ T_cut⟩))).1)
      (fun cnt => (shiftSweepInv (T_cut := T_cut) (M := M_cnt) M.phiIdx M.phiInvIdx
        (fun p => M.atRootClean (basisBits p.1)) (fun p => M.ansClean (basisBits p.1))
        rs (cnt, ((clean0, tau), ⟨0, Nat.zero_lt_succ T_cut⟩))).1)
      (fun cnt => by
        have hkeep : ∀ l c0,
            (shiftSweepInv (T_cut := T_cut) (M := M_cnt) M.phiIdx M.phiInvIdx
              (fun p => M.atRootClean (basisBits p.1)) (fun p => M.ansClean (basisBits p.1))
              l (c0, ((clean0, tau), ⟨0, Nat.zero_lt_succ T_cut⟩))).2 =
              ((clean0, tau), ⟨0, Nat.zero_lt_succ T_cut⟩) := by
          intro l; induction l with
          | nil => intro _; rfl
          | cons r0 tl ihl =>
              intro c0; simp only [shiftSweepInv]
              have hinv := shiftedProbeDec_diagonal (T_cut := T_cut) (M := M_cnt) M.phiIdx M.phiInvIdx
                M.phiIdx_left_inv (fun p => M.atRootClean (basisBits p.1))
                (fun p => M.ansClean (basisBits p.1)) r0
              rcases hsp : shiftSweepInv (T_cut := T_cut) (M := M_cnt) M.phiIdx M.phiInvIdx
                (fun p => M.atRootClean (basisBits p.1)) (fun p => M.ansClean (basisBits p.1))
                tl (c0, ((clean0, tau), ⟨0, Nat.zero_lt_succ T_cut⟩)) with ⟨c1, st1⟩
              rw [hinv c1 st1]
              have := ihl c0; rw [hsp] at this; exact this
        have hr := shiftSweepFwd_right_inv (T_cut := T_cut) (M := M_cnt) M.phiIdx M.phiInvIdx
          M.phiIdx_left_inv (fun p => M.atRootClean (basisBits p.1))
          (fun p => M.ansClean (basisBits p.1)) rs
          (cnt, ((clean0, tau), ⟨0, Nat.zero_lt_succ T_cut⟩))
        have hpair : shiftSweepInv (T_cut := T_cut) (M := M_cnt) M.phiIdx M.phiInvIdx
            (fun p => M.atRootClean (basisBits p.1)) (fun p => M.ansClean (basisBits p.1))
            rs (cnt, ((clean0, tau), ⟨0, Nat.zero_lt_succ T_cut⟩)) =
            ((shiftSweepInv (T_cut := T_cut) (M := M_cnt) M.phiIdx M.phiInvIdx
              (fun p => M.atRootClean (basisBits p.1)) (fun p => M.ansClean (basisBits p.1))
              rs (cnt, ((clean0, tau), ⟨0, Nat.zero_lt_succ T_cut⟩))).1,
             ((clean0, tau), ⟨0, Nat.zero_lt_succ T_cut⟩)) := Prod.ext rfl (hkeep rs cnt)
        rw [hpair] at hr
        exact congrArg Prod.fst hr)
      (fun cnt => compileShiftSweepFwd_exact_action M clean0 T_cut hT M_cnt hM (xor b f_x) tau rs cnt)
      cntOut
    rw [hfwd_rev]
    have hcnt_back :
        (shiftSweepInv (T_cut := T_cut) (M := M_cnt) M.phiIdx M.phiInvIdx
          (fun p => M.atRootClean (basisBits p.1)) (fun p => M.ansClean (basisBits p.1))
          rs (cntOut, ((clean0, tau), ⟨0, Nat.zero_lt_succ T_cut⟩))).1 =
        ⟨0, Nat.zero_lt_succ M_cnt⟩ := by
      have hpair : shiftSweepFwd (T_cut := T_cut) (M := M_cnt) M.phiIdx M.phiInvIdx
          (fun p => M.atRootClean (basisBits p.1)) (fun p => M.ansClean (basisBits p.1))
          rs (⟨0, Nat.zero_lt_succ M_cnt⟩, ((clean0, tau), ⟨0, Nat.zero_lt_succ T_cut⟩)) =
          (cntOut, ((clean0, tau), ⟨0, Nat.zero_lt_succ T_cut⟩)) := by
        rw [shiftSweepFwd_eval_clean M.phiIdx M.phiInvIdx M.phiIdx_left_inv
          (fun p => M.atRootClean (basisBits p.1)) (fun p => M.ansClean (basisBits p.1))
          clean0 f_x inBad hfast hslow rs ⟨0, Nat.zero_lt_succ M_cnt⟩ tau]
        exact Prod.ext (Fin.ext (by simp [hcnt_eval])) rfl
      have hleft := shiftSweepFwd_left_inv (T_cut := T_cut) (M := M_cnt) M.phiIdx M.phiInvIdx
        M.phiIdx_left_inv (fun p => M.atRootClean (basisBits p.1))
        (fun p => M.ansClean (basisBits p.1)) rs
        (⟨0, Nat.zero_lt_succ M_cnt⟩, ((clean0, tau), ⟨0, Nat.zero_lt_succ T_cut⟩))
      rw [hpair] at hleft
      exact congrArg Prod.fst hleft
    rw [hcnt_back, ← hz_sh]
  exact ⟨htof, hadamardCount_eq_zero_of_toffoliOnly htof,
    compileShiftCounterCircuit_length_le M (basisBits clean0) T_cut hT M_cnt hM rs,
    hreal,
    fun b0 psiCR => applyCircuitTensor_of_realizesCatalytic circ f_x hreal b0 psiCR⟩

/-- **Flagship Theorem (`compiled_cl_poly_realizesCatalytic`, Gate-Level `CL/poly ⊆ EQ_U CL/poly`)**:
    For any input-indexed family of oblivious catalytic machines `M_x` (`x ∈ Fin (2^n)`) with
    `S = 2^s` clean configurations, `c`-qubit catalyst, and `LMT00` Euler-tour hitting times
    satisfying the Kac bound `∑_τ tHit x τ ≤ 2 * (2^s * 2^c)`, there exists a SINGLE constructive,
    `Classical.choice`-free, input-independent advice list of `M = n + c + 1` shift masks such
    that for every `x : Fin (2^n)`, the compiled elementary `{X, CNOT, Toffoli}` circuit
    `c_x := compileShiftCounterCircuit (M x) ...` at cutoff `T_cut = 4 * 2^s`:
    1. Uses strictly `{pauliX, cnot, toffoli}` gates (`0` Hadamards).
    2. Obeys the explicit closed-form polynomial gate-count bound in `(n, c, S = 2^s)`.
    3. Satisfies `Syntax.RealizesCatalytic (boolXorMat (f x)) (evalCircuitMat c_x)`.
    4. Acts on every entangled `|Ψ⟩_{CR}` via `(evalCircuitMat c_x ⊗ I_{dR})` with exact `0` error. -/
theorem compiled_cl_poly_realizesCatalytic {n s hBits c kStall kShift Rdim : Nat}
    (hT : 4 * 2 ^ s + 1 < 2 ^ kStall)
    (hM : (n + c + 1) + 1 < 2 ^ kShift)
    (M : Fin (2 ^ n) → ObliviousCatMachine s hBits c)
    (clean0 : Fin (2 ^ s)) (f : Fin (2 ^ n) → Bool)
    (tHit : Fin (2 ^ n) → Fin (2 ^ c) → Nat)
    (hkac : ∀ x, htFinSumNat (tHit x) ≤ 2 * (2 ^ s * 2 ^ c))
    (hhit : ∀ x tau,
      (M x).atRootClean (basisBits (htIter (M x).phiIdx (tHit x tau) (clean0, tau)).1) = true ∧
      (M x).ansClean (basisBits (htIter (M x).phiIdx (tHit x tau) (clean0, tau)).1) = f x)
    (hfirst : ∀ x tau j, j < tHit x tau →
      (M x).atRootClean (basisBits (htIter (M x).phiIdx j (clean0, tau)).1) = false) :
    ∃ shifts : Fin (n + c + 1) → Fin (2 ^ c),
      ∀ (x : Fin (2 ^ n)),
        let rs := (List.finRange (n + c + 1)).map shifts
        let circ := compileShiftCounterCircuit (M x) (basisBits clean0) (4 * 2 ^ s) hT (n + c + 1) hM rs
        isToffoliOnlyCircuit circ ∧
        hadamardCount circ = 0 ∧
        circ.length ≤
          2 * ((n + c + 1) * shiftedProbeGateBound s hBits c kStall kShift (4 * 2 ^ s)) + 4 * kShift + 2 ∧
        RealizesCatalytic (k := 1) (a := htCleanWidth s hBits kStall kShift) (c := c)
          (boolXorMat (f x)) (evalCircuitMat circ) ∧
        ∀ (b0 : Bool) (psiCR : Fin (2 ^ c) → Fin Rdim → DyadicQ),
          applyCircuitTensor circ (initCompiledEPR b0 psiCR) =
            initCompiledEPR (xor b0 (f x)) psiCR := by
  let S := 2 ^ s
  let B : Fin (2 ^ n) → Fin (2 ^ c) → Bool := fun x tau => decide (4 * S < tHit x tau)
  have hbal : ∀ x, 2 * htCountFin (B x) ≤ 2 ^ c := fun x => by
    have hle_cnt : htCountFin (B x) ≤ htCountFin (fun tau => decide (4 * S ≤ tHit x tau)) := by
      unfold htCountFin; apply htFinSumNat_le; intro tau
      by_cases h : 4 * S < tHit x tau
      · simp [B, h, Nat.le_of_lt h]
      · simp [B, h]
    have hm := htMarkov_count_le (tHit x) (2 * (S * 2 ^ c)) (4 * S) (hkac x)
    have h2S : 0 < 2 * S := by have := Nat.two_pow_pos s; omega
    have hre : (2 * S) * (2 * htCountFin (B x)) ≤ (2 * S) * 2 ^ c := by
      calc (2 * S) * (2 * htCountFin (B x))
          = (4 * S) * htCountFin (B x) := by ac_rfl
        _ ≤ (4 * S) * htCountFin (fun tau => decide (4 * S ≤ tHit x tau)) :=
            Nat.mul_le_mul_left (4 * S) hle_cnt
        _ ≤ 2 * (S * 2 ^ c) := hm
        _ = (2 * S) * 2 ^ c := by ac_rfl
    exact Nat.le_of_mul_le_mul_left hre h2S
  obtain ⟨shifts, hcov⟩ := exists_shift_cover_constructive n c B hbal
  refine ⟨shifts, fun x => ?_⟩
  let rs := (List.finRange (n + c + 1)).map shifts
  have hlen_eq : rs.length = n + c + 1 := by simp [rs]
  have hhit_rs : ∀ tau : Fin (2 ^ c), ∃ r ∈ rs, B x (htFinXor tau r) = false := fun tau => by
    obtain ⟨j, hj⟩ := hcov x tau
    exact ⟨shifts j, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩, hj⟩
  have hfast : ∀ tau, B x tau = false →
      ∃ t0, t0 ≤ 4 * S ∧
        (M x).atRootClean (basisBits (htIter (M x).phiIdx t0 (clean0, tau)).1) = true ∧
        (M x).ansClean (basisBits (htIter (M x).phiIdx t0 (clean0, tau)).1) = f x ∧
        ∀ j, j < t0 → (M x).atRootClean (basisBits (htIter (M x).phiIdx j (clean0, tau)).1) = false := by
    intro tau hbf
    have hle : tHit x tau ≤ 4 * S := by simp only [B, decide_eq_false_iff_not] at hbf; omega
    exact ⟨tHit x tau, hle, (hhit x tau).1, (hhit x tau).2, hfirst x tau⟩
  have hslow : ∀ tau, B x tau = true →
      ∀ t, t ≤ 4 * S → (M x).atRootClean (basisBits (htIter (M x).phiIdx t (clean0, tau)).1) = false := by
    intro tau hbt t ht
    have hlt : 4 * S < tHit x tau := of_decide_eq_true hbt
    exact hfirst x tau t (by omega)
  have hmain := compiled_shiftCounter_realizesCatalytic (Rdim := Rdim) (M x) clean0
    (4 * 2 ^ s) hT (n + c + 1) hM (f x) (B x) hfast hslow rs (by omega) hhit_rs
  simpa [hlen_eq] using hmain

/-- **Gate-Level HSG Derandomization (`compiled_hsg_derandomizes_cl_to_equ_cl`)**:
    Upgrades `HeavyTailQCL.hsg_derandomizes_cl_to_equ_cl` to explicit `{X, CNOT, Toffoli}`
    `Syntax.CircuitCode`, closed-form polynomial gate count, `Syntax.RealizesCatalytic`, and
    exact entangled reference-tensor preservation. -/
theorem compiled_hsg_derandomizes_cl_to_equ_cl {s hBits c kStall kShift M_cnt Rdim : Nat}
    (hT : 8 * 2 ^ s + 1 < 2 ^ kStall)
    (hM : M_cnt + 1 < 2 ^ kShift)
    (admissible : (Fin (2 ^ c) → Bool) → Prop)
    (H : QuarterHSG c M_cnt admissible)
    (M : ObliviousCatMachine s hBits c)
    (clean0 : Fin (2 ^ s)) (f_x : Bool)
    (tHit : Fin (2 ^ c) → Nat)
    (hkac : htFinSumNat tHit ≤ 2 * (2 ^ s * 2 ^ c))
    (hhit : ∀ tau,
      M.atRootClean (basisBits (htIter M.phiIdx (tHit tau) (clean0, tau)).1) = true ∧
      M.ansClean (basisBits (htIter M.phiIdx (tHit tau) (clean0, tau)).1) = f_x)
    (hfirst : ∀ tau j, j < tHit tau →
      M.atRootClean (basisBits (htIter M.phiIdx j (clean0, tau)).1) = false)
    (hadm : ∀ tau : Fin (2 ^ c),
      admissible (fun r : Fin (2 ^ c) => !(decide (8 * 2 ^ s < tHit (htFinXor tau r))))) :
    let rs := (List.finRange M_cnt).map H.gen
    let circ := compileShiftCounterCircuit M (basisBits clean0) (8 * 2 ^ s) hT M_cnt hM rs
    isToffoliOnlyCircuit circ ∧
    hadamardCount circ = 0 ∧
    circ.length ≤
      2 * (M_cnt * shiftedProbeGateBound s hBits c kStall kShift (8 * 2 ^ s)) + 4 * kShift + 2 ∧
    RealizesCatalytic (k := 1) (a := htCleanWidth s hBits kStall kShift) (c := c)
      (boolXorMat f_x) (evalCircuitMat circ) ∧
    ∀ (b0 : Bool) (psiCR : Fin (2 ^ c) → Fin Rdim → DyadicQ),
      applyCircuitTensor circ (initCompiledEPR b0 psiCR) =
        initCompiledEPR (xor b0 f_x) psiCR := by
  let S := 2 ^ s
  let inBad : Fin (2 ^ c) → Bool := fun tau => decide (8 * S < tHit tau)
  have hbad_quarter : 4 * htCountFin inBad ≤ 2 ^ c := by
    have hle_cnt : htCountFin inBad ≤ htCountFin (fun tau => decide (8 * S ≤ tHit tau)) := by
      unfold htCountFin; apply htFinSumNat_le; intro tau
      by_cases h : 8 * S < tHit tau
      · simp [inBad, h, Nat.le_of_lt h]
      · simp [inBad, h]
    have hm := htMarkov_count_le tHit (2 * (S * 2 ^ c)) (8 * S) hkac
    have h2S : 0 < 2 * S := by have := Nat.two_pow_pos s; omega
    have hre : (2 * S) * (4 * htCountFin inBad) ≤ (2 * S) * 2 ^ c := by
      calc (2 * S) * (4 * htCountFin inBad)
          = (8 * S) * htCountFin inBad := by ac_rfl
        _ ≤ (8 * S) * htCountFin (fun tau => decide (8 * S ≤ tHit tau)) :=
            Nat.mul_le_mul_left (8 * S) hle_cnt
        _ ≤ 2 * (S * 2 ^ c) := hm
        _ = (2 * S) * 2 ^ c := by ac_rfl
    exact Nat.le_of_mul_le_mul_left hre h2S
  let rs := (List.finRange M_cnt).map H.gen
  have hlen_eq : rs.length = M_cnt := by simp [rs]
  have hhit_rs : ∀ tau : Fin (2 ^ c), ∃ r ∈ rs, inBad (htFinXor tau r) = false := fun tau => by
    let D : Fin (2 ^ c) → Bool := fun r => !(inBad (htFinXor tau r))
    have hD_add : htCountFin D + htCountFin (fun r => inBad (htFinXor tau r)) = 2 ^ c := by
      unfold htCountFin; rw [← htFinSumNat_add]
      calc htFinSumNat (fun r : Fin (2 ^ c) => (if D r then 1 else 0) + (if inBad (htFinXor tau r) then 1 else 0))
          = htFinSumNat (fun _ : Fin (2 ^ c) => 1) :=
              htFinSumNat_congr (fun r => by
                dsimp only [D]
                by_cases h : inBad (htFinXor tau r) = true <;> simp [h])
        _ = 2 ^ c * 1 := htFinSumNat_const (2 ^ c) 1
        _ = 2 ^ c := Nat.mul_one _
    have hD_shift : htCountFin (fun r => inBad (htFinXor tau r)) = htCountFin inBad :=
      htFinSumNat_bijection (fun r => htFinXor tau r) (fun r => htFinXor tau r)
        (htFinXor_involutive_left tau) (htFinXor_involutive_left tau)
        (fun u => if inBad u then 1 else 0)
    have hD_large : 3 * 2 ^ c ≤ 4 * htCountFin D := by rw [hD_shift] at hD_add; omega
    obtain ⟨j, hj⟩ := H.hits D (hadm tau) hD_large
    exact ⟨H.gen j, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩,
      by simp only [D, Bool.not_eq_true'] at hj; exact hj⟩
  have hfast : ∀ tau, inBad tau = false →
      ∃ t0, t0 ≤ 8 * S ∧
        M.atRootClean (basisBits (htIter M.phiIdx t0 (clean0, tau)).1) = true ∧
        M.ansClean (basisBits (htIter M.phiIdx t0 (clean0, tau)).1) = f_x ∧
        ∀ j, j < t0 → M.atRootClean (basisBits (htIter M.phiIdx j (clean0, tau)).1) = false := by
    intro tau hbf
    have hle : tHit tau ≤ 8 * S := by simp only [inBad, decide_eq_false_iff_not] at hbf; omega
    exact ⟨tHit tau, hle, (hhit tau).1, (hhit tau).2, hfirst tau⟩
  have hslow : ∀ tau, inBad tau = true →
      ∀ t, t ≤ 8 * S → M.atRootClean (basisBits (htIter M.phiIdx t (clean0, tau)).1) = false := by
    intro tau hbt t ht
    have hlt : 8 * S < tHit tau := of_decide_eq_true hbt
    exact hfirst tau t (by omega)
  have hmain := compiled_shiftCounter_realizesCatalytic (Rdim := Rdim) M clean0
    (8 * 2 ^ s) hT M_cnt hM f_x inBad hfast hslow rs (by omega) hhit_rs
  simpa [hlen_eq] using hmain

/-- **End-to-End `LMT00` Configuration-Graph to Compiled `Syntax.CircuitCode` Theorem
    (`compiled_lmt00_cl_poly_realizesCatalytic`)**:
    Combines `HeavyTailQCL.lmt00_euler_kac_sum_le` directly with `compiled_cl_poly_realizesCatalytic`.
    Given any input-indexed family of `LMT00` configuration graphs `G x : LMTGraph (Fin S_v × Fin (2^c)) D_max`
    (`S_v ≤ 2^s`) simulated by oblivious catalytic machines `M x` on `s` clean bits + `c` catalytic
    bits (`toDart ((M x).phiIdx st) = lmtPhi (G x) (toDart st)`), the Kac sum bound
    `∑_τ tHit x τ ≤ 2 * (S_v * 2^c) ≤ 2 * (2^s * 2^c)` is DERIVED automatically (not assumed),
    yielding an explicit, `Classical.choice`-free, input-independent advice list of `M = n + c + 1`
    shifts whose compiled `{pauliX, cnot, toffoli}` `Syntax.CircuitCode` computes `f x` with exact
    `0` error under `Syntax.RealizesCatalytic` and on every entangled `|Ψ⟩_{CR}`. -/
theorem compiled_lmt00_cl_poly_realizesCatalytic {n s hBits c kStall kShift S_v D_max Rdim : Nat}
    (hSv : S_v ≤ 2 ^ s)
    (hT : 4 * 2 ^ s + 1 < 2 ^ kStall)
    (hM : (n + c + 1) + 1 < 2 ^ kShift)
    (G : Fin (2 ^ n) → LMTGraph (Fin S_v × Fin (2 ^ c)) D_max)
    (label : Fin (2 ^ n) → Fin S_v × Fin (2 ^ c) → Option (Fin (2 ^ c)))
    (hconst : ∀ x u v, (G x).parent u = some v → label x u = label x v)
    (M : Fin (2 ^ n) → ObliviousCatMachine s hBits c)
    (toDart : Fin (2 ^ n) → Fin (2 ^ s) × Fin (2 ^ c) → LMTDart (Fin S_v × Fin (2 ^ c)) D_max)
    (hsim : ∀ x st, toDart x ((M x).phiIdx st) = lmtPhi (G x) (toDart x st))
    (clean0 : Fin (2 ^ s))
    (hvalid0 : ∀ x tau, lmtValidDart (G x) (toDart x (clean0, tau)) = true)
    (hlabel0 : ∀ x tau, label x (toDart x (clean0, tau)).1 = some tau)
    (isRoot : Fin (2 ^ n) → LMTDart (Fin S_v × Fin (2 ^ c)) D_max → Bool)
    (hroot_agree : ∀ x st, isRoot x (toDart x st) = (M x).atRootClean (basisBits st.1))
    (f : Fin (2 ^ n) → Bool)
    (tHit : Fin (2 ^ n) → Fin (2 ^ c) → Nat)
    (hhit : ∀ x tau,
      (M x).atRootClean (basisBits (htIter (M x).phiIdx (tHit x tau) (clean0, tau)).1) = true ∧
      (M x).ansClean (basisBits (htIter (M x).phiIdx (tHit x tau) (clean0, tau)).1) = f x)
    (hfirst : ∀ x tau j, j < tHit x tau →
      (M x).atRootClean (basisBits (htIter (M x).phiIdx j (clean0, tau)).1) = false) :
    ∃ shifts : Fin (n + c + 1) → Fin (2 ^ c),
      ∀ (x : Fin (2 ^ n)),
        let rs := (List.finRange (n + c + 1)).map shifts
        let circ := compileShiftCounterCircuit (M x) (basisBits clean0) (4 * 2 ^ s) hT (n + c + 1) hM rs
        isToffoliOnlyCircuit circ ∧
        hadamardCount circ = 0 ∧
        circ.length ≤
          2 * ((n + c + 1) * shiftedProbeGateBound s hBits c kStall kShift (4 * 2 ^ s)) + 4 * kShift + 2 ∧
        RealizesCatalytic (k := 1) (a := htCleanWidth s hBits kStall kShift) (c := c)
          (boolXorMat (f x)) (evalCircuitMat circ) ∧
        ∀ (b0 : Bool) (psiCR : Fin (2 ^ c) → Fin Rdim → DyadicQ),
          applyCircuitTensor circ (initCompiledEPR b0 psiCR) =
            initCompiledEPR (xor b0 (f x)) psiCR := by
  have hsim_iter : ∀ x t st, toDart x (htIter (M x).phiIdx t st) = htIter (lmtPhi (G x)) t (toDart x st) := by
    intro x t; induction t with
    | zero => intro _; rfl
    | succ t ih => intro st; rw [htIter_succ, htIter_succ, hsim, ih]
  have hkac : ∀ x, htFinSumNat (tHit x) ≤ 2 * (2 ^ s * 2 ^ c) := fun x => by
    have hk := lmt00_euler_kac_sum_le (G x) (label x) (hconst x)
      (fun tau => toDart x (clean0, tau)) (hvalid0 x) (hlabel0 x) (isRoot x) (tHit x)
      (fun tau => by rw [← hsim_iter, hroot_agree]; exact (hhit x tau).1)
      (fun tau k hk => by rw [← hsim_iter, hroot_agree]; exact hfirst x tau k hk)
    exact Nat.le_trans hk (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right (2 ^ c) hSv))
  exact compiled_cl_poly_realizesCatalytic (Rdim := Rdim) hT hM M clean0 f tHit hkac hhit hfirst

end CompiledStallBennettShiftCounter

/-! ### Part 4: Concrete Deterministic Halting Catalytic Machines to `LMTGraph` and Circuits

A concrete deterministic machine `next : Config → Option Config` on
`Fin (2^s) × Fin (2^c)` is compiled into its configuration `LMTGraph` (parent map literally
`next`), with the tree labeling, label constancy, start-dart validity, disjointness of the
catalyst trees, and both Kac bounds derived from the machine itself. -/

section ConcreteDetCatMachineCompiler

/-- Pair decoding `Fin (S * C) → Fin S × Fin C`, inverse of `htEncodePair`. -/
def htDecodePair {S C : Nat} (j : Fin (S * C)) : Fin S × Fin C :=
  have hC : 0 < C := Nat.pos_of_ne_zero (fun h => by have := j.isLt; simp [h] at this)
  (⟨j.val / C, (Nat.div_lt_iff_lt_mul hC).mpr j.isLt⟩, ⟨j.val % C, Nat.mod_lt _ hC⟩)

theorem htDecodePair_encodePair {S C : Nat} (p : Fin S × Fin C) :
    htDecodePair (htEncodePair p) = p := by
  have hC : 0 < C := Nat.lt_of_le_of_lt (Nat.zero_le _) p.2.isLt
  apply Prod.ext
  · apply Fin.ext
    show (p.1.val * C + p.2.val) / C = p.1.val
    rw [Nat.mul_comm, Nat.mul_add_div hC, Nat.div_eq_of_lt p.2.isLt, Nat.add_zero]
  · apply Fin.ext
    show (p.1.val * C + p.2.val) % C = p.2.val
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]

theorem htEncodePair_decodePair {S C : Nat} (j : Fin (S * C)) :
    htEncodePair (htDecodePair j) = j := by
  apply Fin.ext
  show j.val / C * C + j.val % C = j.val
  rw [Nat.mul_comm]; exact Nat.div_add_mod j.val C

/-- **Concrete deterministic halting catalytic configuration machine** on
    `Config := Fin (2 ^ s) × Fin (2 ^ c)` (clean state, catalyst):
    - `next u = none` marks a halted configuration, `next u = some u'` is the deterministic
      one-step transition;
    - `clean0` is the initial clean state, `ansAtRoot` reads the output bit from the clean
      state of the halting configuration;
    - `halts`: from EVERY configuration, `fuel` total steps (halted configurations stay put)
      reach a halted configuration, so the configuration graph is a forest of in-trees rooted
      at halted configurations;
    - `restores`: the catalytic contract, the run from `(clean0, tau)` halts with catalyst `tau`. -/
structure ConcreteDetCatMachine (s c : Nat) where
  next : Fin (2 ^ s) × Fin (2 ^ c) → Option (Fin (2 ^ s) × Fin (2 ^ c))
  clean0 : Fin (2 ^ s)
  ansAtRoot : Fin (2 ^ s) → Bool
  fuel : Nat
  halts : ∀ u, next (htIter (fun v => (next v).getD v) fuel u) = none
  restores : ∀ tau, (htIter (fun v => (next v).getD v) fuel (clean0, tau)).2 = tau

namespace ConcreteDetCatMachine

variable {s c : Nat} (M : ConcreteDetCatMachine s c)

/-- Total step: follow `next`, stay put at halted configurations. -/
def stepT (u : Fin (2 ^ s) × Fin (2 ^ c)) : Fin (2 ^ s) × Fin (2 ^ c) := (M.next u).getD u

/-- Halting root of the in-tree containing `u`. -/
def rootOf (u : Fin (2 ^ s) × Fin (2 ^ c)) : Fin (2 ^ s) × Fin (2 ^ c) := htIter M.stepT M.fuel u

/-- Output bit on catalyst `tau`: `ansAtRoot` of the halting clean state. -/
def answer (tau : Fin (2 ^ c)) : Bool := M.ansAtRoot (M.rootOf (M.clean0, tau)).1

/-- First halting time from `u`, searched within `f` steps. -/
def haltTimeWithin : Nat → (Fin (2 ^ s) × Fin (2 ^ c)) → Nat
  | 0, _ => 0
  | f + 1, u =>
      match M.next u with
      | none => 0
      | some v => haltTimeWithin f v + 1

/-- Running time of the machine on catalyst `tau`. -/
def runTime (tau : Fin (2 ^ c)) : Nat := M.haltTimeWithin M.fuel (M.clean0, tau)

theorem stepT_of_next_none {u : Fin (2 ^ s) × Fin (2 ^ c)} (h : M.next u = none) :
    M.stepT u = u := by simp [stepT, h]

theorem stepT_of_next_some {u v : Fin (2 ^ s) × Fin (2 ^ c)} (h : M.next u = some v) :
    M.stepT u = v := by simp [stepT, h]

/-- Halted configurations are fixed by every iterate of `stepT`. -/
theorem iter_of_halted {u : Fin (2 ^ s) × Fin (2 ^ c)} (h : M.next u = none) :
    ∀ k, htIter M.stepT k u = u
  | 0 => rfl
  | k + 1 => by rw [htIter_succ, iter_of_halted h k, M.stepT_of_next_none h]

/-- Once halted at time `t`, the trajectory stays put. -/
theorem iter_stable {u : Fin (2 ^ s) × Fin (2 ^ c)} {t : Nat}
    (h : M.next (htIter M.stepT t u) = none) {t' : Nat} (ht : t ≤ t') :
    htIter M.stepT t' u = htIter M.stepT t u := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [htIter_add, M.iter_of_halted h d]

theorem rootOf_halted (u : Fin (2 ^ s) × Fin (2 ^ c)) : M.next (M.rootOf u) = none := M.halts u

/-- The root is constant along every `next` edge. -/
theorem rootOf_next {u v : Fin (2 ^ s) × Fin (2 ^ c)} (h : M.next u = some v) :
    M.rootOf u = M.rootOf v := by
  unfold rootOf
  have h1 : htIter M.stepT (M.fuel + 1) u = htIter M.stepT M.fuel v := by
    rw [htIter_succ_inside, M.stepT_of_next_some h]
  rw [← M.iter_stable (M.halts u) (Nat.le_succ M.fuel), h1]

/-- Specification of the bounded first-halting search. -/
theorem haltTimeWithin_spec :
    ∀ (f : Nat) (u : Fin (2 ^ s) × Fin (2 ^ c)),
      M.next (htIter M.stepT f u) = none →
      M.haltTimeWithin f u ≤ f ∧
      M.next (htIter M.stepT (M.haltTimeWithin f u) u) = none ∧
      ∀ k, k < M.haltTimeWithin f u → M.next (htIter M.stepT k u) ≠ none
  | 0, u, h => ⟨Nat.le_refl 0, h, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | f + 1, u, h => by
      unfold haltTimeWithin
      cases hn : M.next u with
      | none => exact ⟨Nat.zero_le _, hn, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
      | some v =>
          have hsv := M.stepT_of_next_some hn
          have hshift : ∀ k, htIter M.stepT (k + 1) u = htIter M.stepT k v := fun k => by
            rw [htIter_succ_inside, hsv]
          rw [hshift f] at h
          obtain ⟨hle, hhalt, hfirst⟩ := haltTimeWithin_spec f v h
          refine ⟨by simp only; omega, by simp only; rw [hshift]; exact hhalt, ?_⟩
          intro k hk
          simp only at hk
          cases k with
          | zero => rw [htIter_zero, hn]; simp
          | succ k => rw [hshift]; exact hfirst k (by omega)

theorem runTime_spec (tau : Fin (2 ^ c)) :
    M.runTime tau ≤ M.fuel ∧
    M.next (htIter M.stepT (M.runTime tau) (M.clean0, tau)) = none ∧
    (∀ k, k < M.runTime tau → M.next (htIter M.stepT k (M.clean0, tau)) ≠ none) ∧
    htIter M.stepT (M.runTime tau) (M.clean0, tau) = M.rootOf (M.clean0, tau) := by
  obtain ⟨hle, hhalt, hfirst⟩ := M.haltTimeWithin_spec M.fuel (M.clean0, tau) (M.halts _)
  exact ⟨hle, hhalt, hfirst, (M.iter_stable hhalt hle).symm⟩

/-- The run from `(clean0, tau)` halts at `(clean, tau)`: catalyst restored. -/
theorem run_restores (tau : Fin (2 ^ c)) :
    (htIter M.stepT (M.runTime tau) (M.clean0, tau)).2 = tau := by
  rw [(M.runTime_spec tau).2.2.2]; exact M.restores tau

/-- Distinct catalysts start in disjoint in-trees: equal roots force equal catalysts. -/
theorem trees_disjoint {tau1 tau2 : Fin (2 ^ c)}
    (h : M.rootOf (M.clean0, tau1) = M.rootOf (M.clean0, tau2)) : tau1 = tau2 := by
  have h2 := congrArg Prod.snd h
  have r1 : (M.rootOf (M.clean0, tau1)).2 = tau1 := M.restores tau1
  have r2 : (M.rootOf (M.clean0, tau2)).2 = tau2 := M.restores tau2
  rw [r1, r2] at h2; exact h2

/-- **Unconditional machine-time Kac bound**: for every concrete deterministic halting
    catalytic machine, `∑_tau (runTime tau) ≤ 2^s * 2^c` (trajectories from distinct
    catalysts are disjoint because each halts with its own catalyst restored). -/
theorem runTime_sum_le : htFinSumNat M.runTime ≤ 2 ^ s * 2 ^ c :=
  disjoint_trajectory_kac_sum_le M.stepT (fun u => M.next u = none) M.clean0 M.runTime
    (fun tau => (M.runTime_spec tau).2.1)
    (fun tau t ht => (M.runTime_spec tau).2.2.1 t ht)
    M.run_restores

/-- **Configuration graph as an `LMTGraph`** with `D_max = 2^s * 2^c`:
    `parent := next`, the children of `u` are the predecessors `v` (`next v = some u`), each
    sitting at port `htEncodePair v`, so the Euler rotation visits them in canonical `Fin`
    order. -/
def toLMTGraph : LMTGraph (Fin (2 ^ s) × Fin (2 ^ c)) (2 ^ s * 2 ^ c) where
  parent := M.next
  parentPort u := htEncodePair u
  childAt u j :=
    if M.next (htDecodePair j) = some u then some (htDecodePair j) else none
  child_matches_parent v j u h := by
    by_cases hp : M.next (htDecodePair j) = some v
    · simp only [hp, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨hp, htEncodePair_decodePair j⟩
    · simp [hp] at h
  parent_matches_child u v h := by
    simp [htDecodePair_encodePair, h]

theorem toLMTGraph_parent : M.toLMTGraph.parent = M.next := rfl

/-- Tree label: the catalyst of the halting root of `u`. -/
def treeLabel (u : Fin (2 ^ s) × Fin (2 ^ c)) : Option (Fin (2 ^ c)) := some (M.rootOf u).2

theorem treeLabel_const (u v : Fin (2 ^ s) × Fin (2 ^ c))
    (h : M.toLMTGraph.parent u = some v) : M.treeLabel u = M.treeLabel v := by
  unfold treeLabel; rw [M.rootOf_next h]

theorem treeLabel_start (tau : Fin (2 ^ c)) : M.treeLabel (M.clean0, tau) = some tau :=
  congrArg some (M.restores tau)

/-- Euler-walk start dart: the UP dart at `(clean0, tau)`. -/
def startDart (tau : Fin (2 ^ c)) : LMTDart (Fin (2 ^ s) × Fin (2 ^ c)) (2 ^ s * 2 ^ c) :=
  ((M.clean0, tau), 0)

/-- Root darts: darts sitting at a halted configuration. -/
def isRootDart (d : LMTDart (Fin (2 ^ s) × Fin (2 ^ c)) (2 ^ s * 2 ^ c)) : Bool :=
  (M.next d.1).isNone

end ConcreteDetCatMachine

/-- Variant of `lmt00_euler_kac_sum_le` that only needs a valid start dart when the hitting
    time is positive (an empty segment needs no dart). -/
theorem lmt00_euler_kac_sum_le_of_pos
    {S C D_max : Nat} (G : LMTGraph (Fin S × Fin C) D_max)
    (label : Fin S × Fin C → Option (Fin C))
    (hconst : ∀ u v, G.parent u = some v → label u = label v)
    (d0 : Fin C → LMTDart (Fin S × Fin C) D_max)
    (isRoot : LMTDart (Fin S × Fin C) D_max → Bool)
    (tHit : Fin C → Nat)
    (hvalid0 : ∀ tau, 0 < tHit tau → lmtValidDart G (d0 tau) = true)
    (hlabel0 : ∀ tau, label (d0 tau).1 = some tau)
    (h_hit : ∀ tau, isRoot (htIter (lmtPhi G) (tHit tau) (d0 tau)) = true)
    (h_first : ∀ tau k, k < tHit tau → isRoot (htIter (lmtPhi G) k (d0 tau)) = false) :
    htFinSumNat tHit ≤ 2 * (S * C) := by
  have hvalid_iter : ∀ tau k, 0 < tHit tau →
      lmtValidDart G (htIter (lmtPhi G) k (d0 tau)) = true := by
    intro tau k hpos
    induction k with
    | zero => exact hvalid0 tau hpos
    | succ k ih => rw [htIter_succ, lmtPhi_preserves_valid]; exact ih
  have hlabel_iter : ∀ tau k, label (htIter (lmtPhi G) k (d0 tau)).1 = some tau := by
    intro tau k
    induction k with
    | zero => exact hlabel0 tau
    | succ k ih => rw [htIter_succ, lmtPhi_preserves_label G label hconst]; exact ih
  apply htDisjoint_segments_sum_le (C := C) (M := 2 * (S * C)) tHit
    (fun tau k => encodeValidDart G (htIter (lmtPhi G) k.val (d0 tau)))
  intro tau1 tau2 k1 k2 henc
  have hd : htIter (lmtPhi G) k1.val (d0 tau1) = htIter (lmtPhi G) k2.val (d0 tau2) :=
    encodeValidDart_injective G (hvalid_iter tau1 k1.val (Nat.lt_of_le_of_lt (Nat.zero_le _) k1.isLt))
      (hvalid_iter tau2 k2.val (Nat.lt_of_le_of_lt (Nat.zero_le _) k2.isLt)) henc
  have htau : tau1 = tau2 := by
    have hl := congrArg (fun d => label d.1) hd
    rw [hlabel_iter, hlabel_iter] at hl
    exact Option.some.inj hl
  refine ⟨htau, ?_⟩
  subst htau
  have hno_lt : ∀ {a b : Nat}, a < b → b < tHit tau1 →
      htIter (lmtPhi G) a (d0 tau1) ≠ htIter (lmtPhi G) b (d0 tau1) := by
    intro a b hab hbt hcol
    have hinj := (lmt00_phi_bijective G).1
    have hba : (b - a) + a = b := by omega
    rw [← hba, htIter_add] at hcol
    have hper : htIter (lmtPhi G) (b - a) (d0 tau1) = d0 tau1 :=
      (htIter_inj hinj a hcol).symm
    have hp : 0 < b - a := by omega
    have hmod := htIter_mod_eq_of_period (lmtPhi G) hp hper (tHit tau1)
    have hmlt : tHit tau1 % (b - a) < tHit tau1 :=
      Nat.lt_trans (Nat.mod_lt _ hp) (by omega)
    have hr1 := h_first tau1 (tHit tau1 % (b - a)) hmlt
    rw [hmod, h_hit tau1] at hr1
    cases hr1
  by_cases hlt : k1.val < k2.val
  · exact absurd hd (hno_lt hlt k2.isLt)
  · by_cases hgt : k2.val < k1.val
    · exact absurd hd.symm (hno_lt hgt k1.isLt)
    · omega

/-- **`concrete_det_cat_machine_kac_and_lmt_graph_of_hits`**: every concrete deterministic halting
    catalytic machine `M` on `Fin (2^s) × Fin (2^c)` induces, with no external graph or
    labeling hypotheses:
    1. the `LMTGraph` `M.toLMTGraph` whose parent map is literally `M.next`;
    2. a tree labeling constant along every parent edge, labeling `(clean0, tau)` by `tau`,
       so distinct catalysts lie in disjoint in-trees;
    3. a total bijection `lmtPhi M.toLMTGraph` on the dart space;
    4. the unconditional machine-time bound `∑_tau runTime tau ≤ 2^s * 2^c`, with each run
       halting at `(clean, tau)` and outputting `M.answer tau`;
    5. for the Euler walk from the UP dart at `(clean0, tau)`, any first-hitting times
       `tEuler` of the halted-configuration darts obey `∑_tau tEuler tau ≤ 2 * (2^s * 2^c)`. -/
theorem concrete_det_cat_machine_kac_and_lmt_graph_of_hits {s c : Nat} (M : ConcreteDetCatMachine s c) :
    M.toLMTGraph.parent = M.next ∧
    (∀ u v, M.toLMTGraph.parent u = some v → M.treeLabel u = M.treeLabel v) ∧
    (∀ tau, M.treeLabel (M.clean0, tau) = some tau) ∧
    (∀ tau1 tau2, M.rootOf (M.clean0, tau1) = M.rootOf (M.clean0, tau2) → tau1 = tau2) ∧
    HTBijective (lmtPhi M.toLMTGraph) ∧
    (∀ tau, M.runTime tau ≤ M.fuel ∧
      M.next (htIter M.stepT (M.runTime tau) (M.clean0, tau)) = none ∧
      htIter M.stepT (M.runTime tau) (M.clean0, tau) =
        ((htIter M.stepT (M.runTime tau) (M.clean0, tau)).1, tau) ∧
      M.ansAtRoot (htIter M.stepT (M.runTime tau) (M.clean0, tau)).1 = M.answer tau) ∧
    htFinSumNat M.runTime ≤ 2 ^ s * 2 ^ c ∧
    (∀ tEuler : Fin (2 ^ c) → Nat,
      (∀ tau, M.isRootDart (htIter (lmtPhi M.toLMTGraph) (tEuler tau) (M.startDart tau)) = true) →
      (∀ tau k, k < tEuler tau →
        M.isRootDart (htIter (lmtPhi M.toLMTGraph) k (M.startDart tau)) = false) →
      htFinSumNat tEuler ≤ 2 * (2 ^ s * 2 ^ c)) := by
  refine ⟨rfl, M.treeLabel_const, M.treeLabel_start, fun _ _ h => M.trees_disjoint h,
    lmt00_phi_bijective _, fun tau => ?_, M.runTime_sum_le, ?_⟩
  · obtain ⟨hle, hhalt, _, hroot⟩ := M.runTime_spec tau
    refine ⟨hle, hhalt, Prod.ext rfl (M.run_restores tau), ?_⟩
    rw [hroot]; rfl
  · intro tEuler h_hit h_first
    apply lmt00_euler_kac_sum_le_of_pos M.toLMTGraph M.treeLabel M.treeLabel_const
      M.startDart M.isRootDart tEuler _ (fun tau => M.treeLabel_start tau) h_hit h_first
    intro tau hpos
    have h0 := h_first tau 0 hpos
    simp only [ConcreteDetCatMachine.isRootDart, htIter_zero, ConcreteDetCatMachine.startDart] at h0
    simp only [ConcreteDetCatMachine.startDart, lmtValidDart, lmtValidPort, Fin.cases_zero]
    cases hn : M.next (M.clean0, tau) with
    | none => simp [hn] at h0
    | some v => simp [ConcreteDetCatMachine.toLMTGraph, hn]

/-- **Concrete machine to compiled circuit (`concrete_det_cat_machine_compiled_cl_poly`)**:
    `compiled_lmt00_cl_poly_realizesCatalytic` with the configuration graph, tree labeling,
    label constancy, start-dart validity and Kac bound all DERIVED from a family of concrete
    deterministic halting catalytic machines `D x` (no `G`, `label`, `hconst`, `hvalid0`,
    `hlabel0` inputs). The remaining input is an oblivious stepper `M x` realizing the Euler
    rotation `lmtPhi (D x).toLMTGraph` through `toDart`, starting at the UP dart of
    `((D x).clean0, tau)`, whose root flag agrees with halted configurations. -/
theorem concrete_det_cat_machine_compiled_cl_poly {n s s' hBits c kStall kShift Rdim : Nat}
    (hss : s ≤ s')
    (hT : 4 * 2 ^ s' + 1 < 2 ^ kStall)
    (hM : (n + c + 1) + 1 < 2 ^ kShift)
    (D : Fin (2 ^ n) → ConcreteDetCatMachine s c)
    (M : Fin (2 ^ n) → ObliviousCatMachine s' hBits c)
    (toDart : Fin (2 ^ n) → Fin (2 ^ s') × Fin (2 ^ c) →
      LMTDart (Fin (2 ^ s) × Fin (2 ^ c)) (2 ^ s * 2 ^ c))
    (hsim : ∀ x st, toDart x ((M x).phiIdx st) = lmtPhi (D x).toLMTGraph (toDart x st))
    (clean0 : Fin (2 ^ s'))
    (hstart : ∀ x tau, toDart x (clean0, tau) = (D x).startDart tau)
    (hroot_agree : ∀ x st, (D x).isRootDart (toDart x st) = (M x).atRootClean (basisBits st.1))
    (f : Fin (2 ^ n) → Bool)
    (tHit : Fin (2 ^ n) → Fin (2 ^ c) → Nat)
    (hhit : ∀ x tau,
      (M x).atRootClean (basisBits (htIter (M x).phiIdx (tHit x tau) (clean0, tau)).1) = true ∧
      (M x).ansClean (basisBits (htIter (M x).phiIdx (tHit x tau) (clean0, tau)).1) = f x)
    (hfirst : ∀ x tau j, j < tHit x tau →
      (M x).atRootClean (basisBits (htIter (M x).phiIdx j (clean0, tau)).1) = false) :
    ∃ shifts : Fin (n + c + 1) → Fin (2 ^ c),
      ∀ (x : Fin (2 ^ n)),
        let rs := (List.finRange (n + c + 1)).map shifts
        let circ := compileShiftCounterCircuit (M x) (basisBits clean0) (4 * 2 ^ s') hT (n + c + 1) hM rs
        isToffoliOnlyCircuit circ ∧
        hadamardCount circ = 0 ∧
        circ.length ≤
          2 * ((n + c + 1) * shiftedProbeGateBound s' hBits c kStall kShift (4 * 2 ^ s')) + 4 * kShift + 2 ∧
        RealizesCatalytic (k := 1) (a := htCleanWidth s' hBits kStall kShift) (c := c)
          (boolXorMat (f x)) (evalCircuitMat circ) ∧
        ∀ (b0 : Bool) (psiCR : Fin (2 ^ c) → Fin Rdim → DyadicQ),
          applyCircuitTensor circ (initCompiledEPR b0 psiCR) =
            initCompiledEPR (xor b0 (f x)) psiCR := by
  have hsim_iter : ∀ x t st, toDart x (htIter (M x).phiIdx t st) =
      htIter (lmtPhi (D x).toLMTGraph) t (toDart x st) := by
    intro x t; induction t with
    | zero => intro _; rfl
    | succ t ih => intro st; rw [htIter_succ, htIter_succ, hsim, ih]
  have hkac : ∀ x, htFinSumNat (tHit x) ≤ 2 * (2 ^ s' * 2 ^ c) := fun x => by
    have hk := (concrete_det_cat_machine_kac_and_lmt_graph_of_hits (D x)).2.2.2.2.2.2.2 (tHit x)
      (fun tau => by rw [← hstart, ← hsim_iter, hroot_agree]; exact (hhit x tau).1)
      (fun tau k hk => by rw [← hstart, ← hsim_iter, hroot_agree]; exact hfirst x tau k hk)
    exact Nat.le_trans hk (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right (2 ^ c)
      (Nat.pow_le_pow_right (by decide) hss)))
  exact compiled_cl_poly_realizesCatalytic (Rdim := Rdim) hT hM M clean0 f tHit hkac hhit hfirst

/-! #### The Euler walk reaches the halting root

Ports at every vertex are visited in cyclic order; a walk entering the subtree of a child
`c` through its UP dart returns to the UP dart `(c, 0)` (`returnsUp_all`, by induction on the
height of the subtree, bounded by `fuel`). From the UP dart of any non-halted `u`, one step
reaches the parent, whose remaining ports are then exhausted until its own UP dart, and so on
until a halted vertex is reached (`reaches_root`). -/

/-- Forward cyclic port rotation from a valid port either wraps to port `0` (when valid) or
    strictly increases the port index. -/
theorem nextValidPort_eq_zero_or_gt {K : Nat} (valid : Fin (K + 1) → Bool) (p : Fin (K + 1))
    (hv : valid p = true) (h0 : valid 0 = true) :
    (nextValidPort valid p).val = 0 ∨ p.val < (nextValidPort valid p).val := by
  unfold nextValidPort
  simp only [hv, ↓reduceIte]
  have hend : valid (htAddMod p (1 + (K + 1 - 1))) = true := by
    have h1 : 1 + (K + 1 - 1) = K + 1 := by omega
    rw [h1, htAddMod_full]; exact hv
  obtain ⟨h1, h2, _, hmin⟩ :=
    htFindFirstOffset_spec (fun off => valid (htAddMod p off)) (K + 1 - 1) 1 hend
  unfold nextValidOffset
  generalize hoff : htFindFirstOffset (fun off => valid (htAddMod p off)) (K + 1 - 1) 1 = off at h1 h2 hmin
  have hp := p.isLt
  show (p.val + off) % (K + 1) = 0 ∨ p.val < (p.val + off) % (K + 1)
  by_cases hlt : p.val + off < K + 1
  · rw [Nat.mod_eq_of_lt hlt]; right; omega
  · have hge : K + 1 ≤ p.val + off := by omega
    have hmod : (p.val + off) % (K + 1) = p.val + off - (K + 1) := by
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    by_cases hz : p.val + off - (K + 1) = 0
    · left; exact hz
    · exfalso
      have hm := hmin (K + 1 - p.val) (by omega) (by omega)
      have hz0 : htAddMod p (K + 1 - p.val) = 0 := by
        apply Fin.ext
        show (p.val + (K + 1 - p.val)) % (K + 1) = 0
        rw [show p.val + (K + 1 - p.val) = K + 1 by omega, Nat.mod_self]
      simp only [hz0, h0] at hm
      exact Bool.noConfusion hm

namespace ConcreteDetCatMachine

variable {s c : Nat} (M : ConcreteDetCatMachine s c)

theorem validPort_zero (u : Fin (2 ^ s) × Fin (2 ^ c)) :
    lmtValidPort M.toLMTGraph u 0 = (M.next u).isSome := rfl

theorem childAt_encode {u w : Fin (2 ^ s) × Fin (2 ^ c)} (h : M.next u = some w) :
    M.toLMTGraph.childAt w (htEncodePair u) = some u :=
  M.toLMTGraph.parent_matches_child u w h

theorem validPort_child {u w : Fin (2 ^ s) × Fin (2 ^ c)} (h : M.next u = some w) :
    lmtValidPort M.toLMTGraph w (htEncodePair u).succ = true := by
  show (M.toLMTGraph.childAt w (htEncodePair u)).isSome = true
  rw [M.childAt_encode h]; rfl

/-- One Euler step from the UP dart of `u` lands at the parent of `u`. -/
theorem phi_up {u w : Fin (2 ^ s) × Fin (2 ^ c)} (h : M.next u = some w) :
    lmtPhi M.toLMTGraph (u, 0) =
      (w, nextValidPort (lmtValidPort M.toLMTGraph w) (htEncodePair u).succ) := by
  have hp : M.toLMTGraph.parent u = some w := h
  simp only [lmtPhi, lmtAlpha, Fin.cases_zero, hp, lmtRho]
  rfl

/-- One Euler step along the DOWN dart towards child `u` lands at `u`. -/
theorem phi_down {u w : Fin (2 ^ s) × Fin (2 ^ c)} (h : M.next u = some w) :
    lmtPhi M.toLMTGraph (w, (htEncodePair u).succ) =
      (u, nextValidPort (lmtValidPort M.toLMTGraph u) 0) := by
  simp only [lmtPhi, lmtAlpha, Fin.cases_succ, M.childAt_encode h, lmtRho]

/-- The subtree walk entered at `c` returns to the UP dart `(c, 0)`. -/
def ReturnsUp (u : Fin (2 ^ s) × Fin (2 ^ c)) : Prop :=
  ∃ n, htIter (lmtPhi M.toLMTGraph) n (u, nextValidPort (lmtValidPort M.toLMTGraph u) 0) = (u, 0)

/-- `v` is a descendant of `w` at distance `m` in the configuration forest. -/
def descAt : Nat → (Fin (2 ^ s) × Fin (2 ^ c)) → (Fin (2 ^ s) × Fin (2 ^ c)) → Prop
  | 0, v, w => v = w
  | m + 1, v, w => ∃ u, M.next u = some w ∧ descAt m v u

theorem descAt_run : ∀ (m : Nat) (v w : Fin (2 ^ s) × Fin (2 ^ c)), M.descAt m v w →
    htIter M.stepT m v = w ∧ ∀ k, k < m → M.next (htIter M.stepT k v) ≠ none
  | 0, v, w, h => ⟨h.symm ▸ rfl, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | m + 1, v, w, ⟨u, hu, hd⟩ => by
      obtain ⟨hrun, hnh⟩ := descAt_run m v u hd
      refine ⟨by rw [htIter_succ, hrun, M.stepT_of_next_some hu], fun k hk => ?_⟩
      by_cases hkm : k < m
      · exact hnh k hkm
      · have hkeq : k = m := by omega
        rw [hkeq, hrun, hu]; simp

/-- Subtree heights are bounded by `fuel`. -/
theorem not_descAt_fuel_succ (v w : Fin (2 ^ s) × Fin (2 ^ c)) : ¬ M.descAt (M.fuel + 1) v w :=
  fun h => (M.descAt_run _ v w h).2 M.fuel (Nat.lt_succ_self _) (M.halts v)

/-- Port exhaustion at `w`: if every child subtree returns, then from any valid port of a
    non-halted `w` the walk reaches the UP dart `(w, 0)`. -/
theorem port_return (w : Fin (2 ^ s) × Fin (2 ^ c)) (hw : M.next w ≠ none)
    (hR : ∀ u, M.next u = some w → M.ReturnsUp u) :
    ∀ p : Fin (2 ^ s * 2 ^ c + 1), lmtValidPort M.toLMTGraph w p = true →
      ∃ n, htIter (lmtPhi M.toLMTGraph) n (w, p) = (w, 0) := by
  have h0 : lmtValidPort M.toLMTGraph w 0 = true := by
    rw [M.validPort_zero]; cases hn : M.next w with
    | none => exact absurd hn hw
    | some _ => rfl
  have key : ∀ r (p : Fin (2 ^ s * 2 ^ c + 1)), 2 ^ s * 2 ^ c + 1 - p.val ≤ r →
      lmtValidPort M.toLMTGraph w p = true →
      ∃ n, htIter (lmtPhi M.toLMTGraph) n (w, p) = (w, 0) := by
    intro r
    induction r with
    | zero =>
      intro p hr _
      exact absurd (Nat.lt_of_lt_of_le (Nat.sub_pos_of_lt p.isLt) hr) (Nat.lt_irrefl 0)
    | succ r ih =>
      intro p hr hv
      rcases p with ⟨pv, hpv⟩
      cases pv with
      | zero => exact ⟨0, rfl⟩
      | succ j =>
        let jj : Fin (2 ^ s * 2 ^ c) := ⟨j, by omega⟩
        have hpj : (⟨j + 1, hpv⟩ : Fin (2 ^ s * 2 ^ c + 1)) = jj.succ := rfl
        rw [hpj] at hv ⊢
        have hch : (M.toLMTGraph.childAt w jj).isSome = true := hv
        cases hcj : M.toLMTGraph.childAt w jj with
        | none => rw [hcj] at hch; exact Bool.noConfusion hch
        | some u =>
          obtain ⟨hpu, hport⟩ := M.toLMTGraph.child_matches_parent w jj u hcj
          have hnu : M.next u = some w := hpu
          have henc : htEncodePair u = jj := hport
          obtain ⟨m, hm⟩ := hR u hnu
          let q := nextValidPort (lmtValidPort M.toLMTGraph w) jj.succ
          have hqv : lmtValidPort M.toLMTGraph w q = true := by
            exact (nextValidPort_preserves_valid _ _).trans hv
          have e1 : htIter (lmtPhi M.toLMTGraph) 1 (w, jj.succ) =
              (u, nextValidPort (lmtValidPort M.toLMTGraph u) 0) := by
            rw [← henc]; exact M.phi_down hnu
          have e2 : htIter (lmtPhi M.toLMTGraph) 1 (u, 0) = (w, q) := by
            show lmtPhi M.toLMTGraph (u, 0) = _
            rw [M.phi_up hnu, henc]
          have hjoin : ∀ n', htIter (lmtPhi M.toLMTGraph) n' (w, q) = (w, 0) →
              ∃ n, htIter (lmtPhi M.toLMTGraph) n (w, jj.succ) = (w, 0) := fun n' hn' =>
            ⟨1 + m + 1 + n', by rw [htIter_add, htIter_add, htIter_add, e1, hm, e2, hn']⟩
          rcases nextValidPort_eq_zero_or_gt _ jj.succ hv h0 with hq0 | hqgt
          · apply hjoin 0
            show (w, q) = (w, 0)
            exact Prod.ext rfl (Fin.ext hq0)
          · obtain ⟨n', hn'⟩ := ih q (by
              have : jj.succ.val < q.val := hqgt
              have : jj.succ.val = j + 1 := rfl
              omega) hqv
            exact hjoin n' hn'
  intro p hv
  exact key _ p (Nat.le_refl _) hv

/-- Every child subtree walk returns to its UP dart. -/
theorem returnsUp_all (u : Fin (2 ^ s) × Fin (2 ^ c)) (hu : M.next u ≠ none) : M.ReturnsUp u := by
  have H : ∀ k (w : Fin (2 ^ s) × Fin (2 ^ c)), (∀ v, ¬ M.descAt k v w) →
      M.next w ≠ none → M.ReturnsUp w := by
    intro k
    induction k with
    | zero => intro w hno _; exact absurd rfl (hno w)
    | succ k ih =>
      intro w hno hw
      have hR : ∀ u, M.next u = some w → M.ReturnsUp u := fun u hu' =>
        ih u (fun v hd => hno v ⟨u, hu', hd⟩) (by simp [hu'])
      have h0 : lmtValidPort M.toLMTGraph w 0 = true := by
        rw [M.validPort_zero]; cases hn : M.next w with
        | none => exact absurd hn hw
        | some _ => rfl
      exact M.port_return w hw hR _ ((nextValidPort_preserves_valid _ _).trans h0)
  exact H (M.fuel + 1) u (fun v => M.not_descAt_fuel_succ v u) hu

/-- **The Euler walk reaches the halting root**: from the UP dart of any configuration,
    iterating `lmtPhi M.toLMTGraph` reaches a dart at a halted configuration. -/
theorem reaches_root :
    ∀ (f : Nat) (u : Fin (2 ^ s) × Fin (2 ^ c)), M.next (htIter M.stepT f u) = none →
      ∃ n, M.isRootDart (htIter (lmtPhi M.toLMTGraph) n (u, 0)) = true := by
  intro f
  induction f with
  | zero => intro u h; exact ⟨0, by simp [isRootDart, htIter_zero] at h ⊢; exact h⟩
  | succ f ih =>
    intro u h
    cases hu : M.next u with
    | none => exact ⟨0, by simp [isRootDart, htIter_zero, hu]⟩
    | some w =>
      have e1 : htIter (lmtPhi M.toLMTGraph) 1 (u, 0) =
          (w, nextValidPort (lmtValidPort M.toLMTGraph w) (htEncodePair u).succ) := M.phi_up hu
      cases hw : M.next w with
      | none => exact ⟨1, by rw [e1]; simp [isRootDart, hw]⟩
      | some w' =>
        have hwn : M.next w ≠ none := by simp [hw]
        obtain ⟨m, hm⟩ := M.port_return w hwn (fun v hv => M.returnsUp_all v
          (by simp [hv])) _
          ((nextValidPort_preserves_valid _ _).trans (M.validPort_child hu))
        have hrun : htIter M.stepT f w = htIter M.stepT (f + 1) u := by
          rw [htIter_succ_inside, M.stepT_of_next_some hu]
        obtain ⟨n', hn'⟩ := ih w (by rw [hrun]; exact h)
        exact ⟨1 + m + n', by rw [htIter_add, htIter_add, e1, hm]; exact hn'⟩

theorem startDart_valid {tau : Fin (2 ^ c)} (h : M.next (M.clean0, tau) ≠ none) :
    lmtValidDart M.toLMTGraph (M.startDart tau) = true := by
  show (M.next (M.clean0, tau)).isSome = true
  cases hn : M.next (M.clean0, tau) with
  | none => exact absurd hn h
  | some _ => rfl

/-- Explicit Euler-walk first-hitting time of a halted configuration from `startDart tau`,
    searched over `[0, 2 * (2^s * 2^c)]`. -/
def tEuler (tau : Fin (2 ^ c)) : Nat :=
  htFindFirstOffset (fun k => M.isRootDart (htIter (lmtPhi M.toLMTGraph) k (M.startDart tau)) ||
    decide (k = 2 * (2 ^ s * 2 ^ c))) (2 * (2 ^ s * 2 ^ c)) 0

end ConcreteDetCatMachine

/-- Before the first hit of `isRoot`, the `lmtPhi` orbit has no repeated dart. -/
theorem lmtPhi_orbit_injective_before_hit {V : Type} {D_max : Nat} (G : LMTGraph V D_max)
    (d0 : LMTDart V D_max) (isRoot : LMTDart V D_max → Bool) (t : Nat)
    (h_hit : isRoot (htIter (lmtPhi G) t d0) = true)
    (h_first : ∀ k, k < t → isRoot (htIter (lmtPhi G) k d0) = false)
    {a b : Nat} (hab : a < b) (hbt : b < t) :
    htIter (lmtPhi G) a d0 ≠ htIter (lmtPhi G) b d0 := by
  intro hcol
  have hinj := (lmt00_phi_bijective G).1
  have hba : (b - a) + a = b := by omega
  rw [← hba, htIter_add] at hcol
  have hper : htIter (lmtPhi G) (b - a) d0 = d0 := (htIter_inj hinj a hcol).symm
  have hp : 0 < b - a := by omega
  have hmod := htIter_mod_eq_of_period (lmtPhi G) hp hper t
  have hr1 := h_first (t % (b - a)) (Nat.lt_trans (Nat.mod_lt _ hp) (by omega))
  rw [hmod, h_hit] at hr1
  cases hr1

/-- A first-hitting time of a single valid orbit is at most the number of valid darts. -/
theorem lmtPhi_first_hit_le {S C D_max : Nat} (G : LMTGraph (Fin S × Fin C) D_max)
    (d0 : LMTDart (Fin S × Fin C) D_max) (isRoot : LMTDart (Fin S × Fin C) D_max → Bool) (t : Nat)
    (hvalid0 : 0 < t → lmtValidDart G d0 = true)
    (h_hit : isRoot (htIter (lmtPhi G) t d0) = true)
    (h_first : ∀ k, k < t → isRoot (htIter (lmtPhi G) k d0) = false) :
    t ≤ 2 * (S * C) := by
  have hvalid_iter : ∀ k, 0 < t → lmtValidDart G (htIter (lmtPhi G) k d0) = true := by
    intro k hpos
    induction k with
    | zero => exact hvalid0 hpos
    | succ k ih => rw [htIter_succ, lmtPhi_preserves_valid]; exact ih
  have hs := htDisjoint_segments_sum_le (C := 1) (M := 2 * (S * C)) (fun _ => t)
    (fun _ k => encodeValidDart G (htIter (lmtPhi G) k.val d0)) (by
      intro tau1 tau2 k1 k2 henc
      refine ⟨Fin.ext (by have := tau1.isLt; have := tau2.isLt; omega), ?_⟩
      have hd := encodeValidDart_injective G
        (hvalid_iter k1.val (Nat.lt_of_le_of_lt (Nat.zero_le _) k1.isLt))
        (hvalid_iter k2.val (Nat.lt_of_le_of_lt (Nat.zero_le _) k2.isLt)) henc
      by_cases hlt : k1.val < k2.val
      · exact absurd hd (lmtPhi_orbit_injective_before_hit G d0 isRoot t h_hit h_first hlt k2.isLt)
      · by_cases hgt : k2.val < k1.val
        · exact absurd hd.symm
            (lmtPhi_orbit_injective_before_hit G d0 isRoot t h_hit h_first hgt k1.isLt)
        · omega)
  simpa [htFinSumNat] using hs

namespace ConcreteDetCatMachine

variable {s c : Nat} (M : ConcreteDetCatMachine s c)

/-- `tEuler tau` is the exact first time the Euler walk from `startDart tau` sits at a
    halted configuration. -/
theorem tEuler_spec (tau : Fin (2 ^ c)) :
    M.isRootDart (htIter (lmtPhi M.toLMTGraph) (M.tEuler tau) (M.startDart tau)) = true ∧
    ∀ k, k < M.tEuler tau →
      M.isRootDart (htIter (lmtPhi M.toLMTGraph) k (M.startDart tau)) = false := by
  let G := M.toLMTGraph
  let f : Nat → Bool := fun k => M.isRootDart (htIter (lmtPhi G) k (M.startDart tau))
  obtain ⟨n, hn⟩ := M.reaches_root M.fuel (M.clean0, tau) (M.halts _)
  -- first hit `m ≤ n`
  have hendn : (fun k => f k || decide (k = n)) (0 + n) = true := by simp
  obtain ⟨_, hmn, hmtrue, hmmin⟩ :=
    htFindFirstOffset_spec (fun k => f k || decide (k = n)) n 0 hendn
  generalize hmdef : htFindFirstOffset (fun k => f k || decide (k = n)) n 0 = m at hmn hmtrue hmmin
  have hfirst : ∀ k, k < m → f k = false := fun k hk => by
    have := hmmin k (Nat.zero_le _) hk
    simp only [Bool.or_eq_false_iff] at this; exact this.1
  have hhit : f m = true := by
    by_cases hmeq : m = n
    · rw [hmeq]; exact hn
    · simpa [hmeq] using hmtrue
  have hle : m ≤ 2 * (2 ^ s * 2 ^ c) :=
    lmtPhi_first_hit_le G (M.startDart tau) M.isRootDart m
      (fun hpos => M.startDart_valid (by
        have h0 := hfirst 0 hpos
        simp only [f, isRootDart, htIter_zero, startDart] at h0
        cases hc : M.next (M.clean0, tau) with
        | none => rw [hc] at h0; exact Bool.noConfusion h0
        | some _ => simp))
      hhit hfirst
  have huniq : M.tEuler tau = m := by
    show htFindFirstOffset (fun k => f k || decide (k = 2 * (2 ^ s * 2 ^ c))) _ 0 = m
    apply htFindFirstOffset_unique _ (Nat.zero_le _) (by omega)
    · show (f m || decide (m = 2 * (2 ^ s * 2 ^ c))) = true
      rw [hhit]; rfl
    · intro k _ hk
      show (f k || decide (k = 2 * (2 ^ s * 2 ^ c))) = false
      rw [hfirst k hk, Bool.false_or, decide_eq_false_iff_not]
      omega
    · simp
  rw [huniq]
  exact ⟨hhit, hfirst⟩

/-- **Unconditional Euler-walk Kac bound**: `∑_tau tEuler tau ≤ 2 * (2^s * 2^c)`. -/
theorem tEuler_sum_le : htFinSumNat M.tEuler ≤ 2 * (2 ^ s * 2 ^ c) :=
  lmt00_euler_kac_sum_le_of_pos M.toLMTGraph M.treeLabel M.treeLabel_const
    M.startDart M.isRootDart M.tEuler
    (fun tau hpos => M.startDart_valid (by
      have h0 := (M.tEuler_spec tau).2 0 hpos
      simp only [isRootDart, htIter_zero, startDart] at h0
      cases hc : M.next (M.clean0, tau) with
      | none => rw [hc] at h0; exact Bool.noConfusion h0
      | some _ => simp))
    M.treeLabel_start (fun tau => (M.tEuler_spec tau).1) (fun tau => (M.tEuler_spec tau).2)

end ConcreteDetCatMachine

/-- **`concrete_det_cat_machine_kac_and_lmt_graph`**: every concrete deterministic halting
    catalytic machine `M` on `Fin (2^s) × Fin (2^c)` induces, with no external graph, labeling
    or hitting-time hypotheses:
    1. the `LMTGraph` `M.toLMTGraph` whose parent map is literally `M.next`;
    2. a tree labeling constant along every parent edge, labeling `(clean0, tau)` by `tau`,
       so distinct catalysts lie in disjoint in-trees;
    3. a total bijection `lmtPhi M.toLMTGraph` on the dart space;
    4. the machine-time bound `∑_tau runTime tau ≤ 2^s * 2^c`, each run halting at
       `(clean, tau)` with output `M.answer tau`;
    5. the explicit Euler-walk times `M.tEuler tau` are exact first-hitting times of a
       halted configuration from the UP dart at `(clean0, tau)`, and
       `∑_tau tEuler tau ≤ 2 * (2^s * 2^c)`. -/
theorem concrete_det_cat_machine_kac_and_lmt_graph {s c : Nat} (M : ConcreteDetCatMachine s c) :
    M.toLMTGraph.parent = M.next ∧
    (∀ u v, M.toLMTGraph.parent u = some v → M.treeLabel u = M.treeLabel v) ∧
    (∀ tau, M.treeLabel (M.clean0, tau) = some tau) ∧
    (∀ tau1 tau2, M.rootOf (M.clean0, tau1) = M.rootOf (M.clean0, tau2) → tau1 = tau2) ∧
    HTBijective (lmtPhi M.toLMTGraph) ∧
    (∀ tau, M.runTime tau ≤ M.fuel ∧
      M.next (htIter M.stepT (M.runTime tau) (M.clean0, tau)) = none ∧
      htIter M.stepT (M.runTime tau) (M.clean0, tau) =
        ((htIter M.stepT (M.runTime tau) (M.clean0, tau)).1, tau) ∧
      M.ansAtRoot (htIter M.stepT (M.runTime tau) (M.clean0, tau)).1 = M.answer tau) ∧
    htFinSumNat M.runTime ≤ 2 ^ s * 2 ^ c ∧
    (∀ tau,
      M.isRootDart (htIter (lmtPhi M.toLMTGraph) (M.tEuler tau) (M.startDart tau)) = true ∧
      ∀ k, k < M.tEuler tau →
        M.isRootDart (htIter (lmtPhi M.toLMTGraph) k (M.startDart tau)) = false) ∧
    htFinSumNat M.tEuler ≤ 2 * (2 ^ s * 2 ^ c) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, _⟩ := concrete_det_cat_machine_kac_and_lmt_graph_of_hits M
  exact ⟨h1, h2, h3, h4, h5, h6, h7, M.tEuler_spec, M.tEuler_sum_le⟩

end ConcreteDetCatMachineCompiler

end PvPCore
